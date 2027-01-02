// Core CTFE state (`Interp`, `IVal`, `IObj`, `StaticObj`, `CallMemo`), object store, type resolution,
// body cache, dependency tracking, traps, engine locking, and pure libm math helpers.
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
import ir::ctfe_vm as vm;
import ir::contracts as ir_ct;
import ir::lower as irl;
import ir::layout as lay;
import lexer::token as tok;
import lexer::token_type as *;
import utils::persist as *;
import utils::errors as diag;

const FE_OUT: u8 = 0;
pub(module) const FE_OK: u8 = 1;
pub(module) const FE_UNKNOWN: u8 = 2;

/// Abstract CTFE value kinds (`IVal.kind`).
pub(package) const IV_NONE: u8 = 0; /// unevaluable (unsupported, trap, or budget)
pub(package) const IV_INT: u8 = 1;
pub(package) const IV_BOOL: u8 = 2;
pub(package) const IV_FLOAT: u8 = 3;
pub(package) const IV_UNIT: u8 = 4;
pub(package) const IV_OBJ: u8 = 5; /// aggregate: 1-based object ID in `i`
pub(package) const IV_STR: u8 = 6; /// string literal: `(start << 32) | end` span in `i`
pub(package) const IV_PTR: u8 = 7; /// abstract pointer: `(obj_id << 32) | slot_off` (`obj_id == 0` is null)
pub(package) const IV_FN: u8 = 8; /// function value: `(module << 32) | fn_node` in `i`
pub(module) const OBJ_ARGS: usize = 8;

pub(module) const FO_NONE: u8 = 0;
pub(module) const FO_WADD: u8 = 1;
pub(module) const FO_WSUB: u8 = 2;
pub(module) const FO_WMUL: u8 = 3;
pub(module) const FO_WNEG: u8 = 4;
pub(module) const FO_WSHL: u8 = 5;
pub(module) const FO_WSHR: u8 = 6;
pub(module) const FO_SADD: u8 = 7;
pub(module) const FO_SSUB: u8 = 8;
pub(module) const FO_SMUL: u8 = 9;
pub(module) const FO_ROTL: u8 = 10;
pub(module) const FO_ROTR: u8 = 11;
pub(module) const FO_CTZ: u8 = 12;
pub(module) const FO_CLZ: u8 = 13;
pub(module) const FO_POPCNT: u8 = 14;
pub(module) const FO_EX_WADD64: u8 = 15;
pub(module) const FO_EX_WSUB64: u8 = 16;
pub(module) const FO_EX_WMUL64: u8 = 17;
pub(module) const FO_EX_WSHL64: u8 = 18;
pub(module) const FO_EX_WSHR64: u8 = 19;
pub(module) const FO_EX_WSAR64: u8 = 20;
pub(module) const FO_EX_MULO_U64: u8 = 21;
pub(module) const FO_EX_MULO_I64: u8 = 22;
pub(module) const FO_EX_CTZ64: u8 = 23;
pub(module) const FO_EX_CLZ64: u8 = 24;
pub(module) const FO_EX_POPCNT64: u8 = 25;
pub(module) const CMP_TOKS: [TokenType; 6] = [
    TokenType::EqualEqual,
    TokenType::BangEqual,
    TokenType::LessThan,
    TokenType::LessThanEqual,
    TokenType::GreaterThan,
    TokenType::GreaterThanEqual,
];

/// CTFE trap kinds; values `>= IT_TRAP_UB_DIV_ZERO` are definite UB traps (`it_trap_is_ub`).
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

/// Outcome codes returned by `prove_run`; `PA_PLAIN` marks a non-contract assertion in `pa_kind`.
pub(package) const PR_OK: u8 = 0;
pub(package) const PR_ASSERT: u8 = 1;
pub(package) const PR_TRAP: u8 = 2;
pub(package) const PR_REFUSED: u8 = 3;
pub(package) const PA_PLAIN: u32 = 0xFFFFFFFF;

pub(package) const I64_MIN: i64 = 0x8000000000000000u64 as i64;
pub(package) const I64_MAX: i64 = 0x7FFFFFFFFFFFFFFFu64 as i64;
pub(package) const F64_MAX: f64 = 1.7976931348623157e308;

/// `ememo` sentinels: fold currently in flight (re-entry signals a cycle) and non-scalar success.
pub(package) const EV_EVALUATING: u8 = 250;
pub(package) const EV_AGG_OK: u8 = 251;

pub(package) const fn it_trap_is_ub(k: u8) bool {
    return k >= IT_TRAP_UB_DIV_ZERO;
}

/// Effect-scanner verdicts for `const fn` eligibility (`FX_NO` guarantees evaluation cannot succeed).
pub(package) const FX_UNKNOWN: u8 = 0;
pub(package) const FX_YES: u8 = 1;
pub(package) const FX_MAYBE: u8 = 2;
pub(package) const FX_NO: u8 = 3;
pub(package) const FX_ONSTACK: u8 = 4;

pub(module) const fn fx_row(m: ModuleId, id: NodeId) usize {
    let mut row = m as usize * 2;
    if Ast::in_body(id) {
        row += 1;
    }
    return row;
}

pub(module) const BODY_KEPT: u64 = 1u64 << 63;
const BODY_PARENT: u64 = 1u64 << 62;
pub(module) const BODY_MASK: u64 = BODY_PARENT - 1;
const PLAIN_NONE: u64 = 0xFFFFFFFFFFFFFFFFu64;

pub(module) const fn plain_key(m: ModuleId, fnode: NodeId) u64 {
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

/// Rejection record explaining why a `const fn` / CTFE call is not pure or foldable at `site`.
pub(package) struct FxNo<'a> {
    pub(package) site: NodeId,
    pub(package) why: str<'a>,
}

pub(package) const IT_MAX_FRAMES: u32 = 48;
pub(module) const IT_ITEM_NEST: usize = 16;
pub(module) const IT_DEFER_DEPTH: u32 = 64;
pub(module) const IT_ITEM_MAX_NEST: u32 = 64;
pub(package) const IT_DEFAULT_STEPS: u32 = 2097152;
pub(module) const IT_PROBE_STEPS: u32 = 65536;
pub(package) const IT_DEFAULT_SLOTS: u64 = 4194304;
const IT_RETAIN_SLOTS: u64 = 262144;
pub(module) const CLONE_MAX_DEPTH: i32 = 32;
pub(module) const RD_VAL: u32 = 0x10000;
const RD_BODY: u32 = 0x20000;

/// Cached failure summary for a memoized `const`/`static` item evaluation, preserving its trap message and frame slice.
pub(package) struct ItemFail {
    pub(package) trap: str<'static>,
    pub(package) kind: u8,
    pub(package) own: bool,
    pub(package) in_constfn: bool,
    pub(package) steps: u32,
    pub(package) fstart: u32, // start offset in `Interp.item_dead_frames`
    pub(package) flen: u32,
}

pub(module) const fn total_key(f: f64, tb: BuiltinType) u64 {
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

/// Tagged CTFE runtime value stored in stack slots, object fields, and call memos.
/// `kind` selects scalar, aggregate `IObj` handle, pointer/reference provenance, or function handle (`i` payload).
pub(package) struct IVal {
    pub(package) kind: u8,
    pub(package) uninit: u8, // non-zero when materialized from `Uninit` without a subsequent write
    pub(package) tm: ModuleId,
    pub(package) ty: TypeId,
    pub(package) i: i64, // integer/bool/handle/packed `(obj << 32 | off)` payload
    pub(package) f: f64, // float payload when `kind == IV_FLOAT`
}

/// One active-frame generic substitution binding: parameter `(pmod, pnode)` maps to type `(am, at)`.
pub(package) struct ISub {
    pub(package) pmod: ModuleId,
    pub(package) pnode: NodeId,
    pub(package) am: ModuleId,
    pub(package) at: TypeId,
}

/// Serialized static-object graph kinds (`SS_*`), slot kinds (`SK_*`), and relocation kinds (`SREL_*`).
/// Deep-clone-on-store ensures each value object has at most one embedding parent while pointer
/// relocations preserve shared and cyclic object graphs.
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
pub(package) const IT_STATIC_MAX_SLOTS: u64 = 1048576;

/// Serialized pointer or function relocation inside a `StaticObj` slot, emitted as a static initializer relocation.
pub(package) struct SRel {
    pub(package) slot: u32,
    pub(package) kind: u8, // `SREL_STATIC`, `SREL_INTERIOR`, or `SREL_FN`
    pub(package) target: u32, // target `StaticObj` index in `Interp.statics`
    pub(package) toff: u32, // interior slot offset within `target`
    pub(package) fm: ModuleId,
    pub(package) fnode: NodeId,
}

/// Compact 16-byte serialized slot inside a `StaticObj` (`kind` selects `SK_*` payload interpretation).
pub(package) struct SSlot {
    pub(package) kind: u8,
    pub(package) tm: ModuleId,
    pub(package) ty: TypeId,
    pub(package) i: i64,
}
static_assert(sizeof(SSlot) == 16, "SSlot is a kind byte, a module, a type and one 8-byte payload");

/// Frozen, deduplicated static-initializer graph node captured from CTFE `IObj` heap/aggregate values for codegen emission.
pub(package) struct StaticObj {
    pub(package) shape: u8, // `SS_*` aggregate/heap/cell shape
    pub(package) nargs: u8,
    pub(package) uactive: i32, // active union field index, or `-1`
    pub(package) dm: ModuleId,
    pub(package) dn: NodeId,
    pub(package) am: [ModuleId; OBJ_ARGS],
    pub(package) at: [TypeId; OBJ_ARGS],
    pub(package) etm: ModuleId,
    pub(package) ety: TypeId,
    pub(package) n: u32,
    pub(package) vm: ModuleId,
    pub(package) vt: TypeId,
    pub(package) parent: u32, // embedding `StaticObj` index, or `S_NO_PARENT`
    pub(package) pslot: u32,
    pub(package) owner: u32,
    pub(package) ord: u32,
    pub(package) im: ModuleId,
    pub(package) inode: NodeId,
    pub(package) groupn: u32,
    pub(package) slots: Vector<SSlot>,
    pub(package) rels: Vector<SRel>,
}

extend Interp {
    /// Remap cached `TypeId`s after a publication checkpoint and clear type-keyed memos so renumbered
    /// provisional IDs cannot collide with stale entries.
    pub(package) fn remap_types(self: &mut Self, p: &loader::Package) {
        for i in 0..self.objs_live {
            let o = self.objs.get_mut().index_mut(i);
            for s in 0..o.slots.len() {
                let v = o.slots.index_mut(s);
                v.ty = p.map_type(v.tm, v.ty);
            }
            for k in 0..o.nargs as usize {
                o.at[k] = p.map_type(o.am[k], o.at[k]);
            }
            o.et = p.map_type(o.em, o.et);
        }
        for i in 0..self.inst_asserts.len() {
            let r = self.inst_asserts.index_mut(i);
            for k in 0..r.np {
                r.ats[k as usize] = p.map_type(r.ams[k as usize], r.ats[k as usize]);
            }
        }
        for i in 0..self.statics.len() {
            let so = self.statics.index_mut(i);
            for k in 0..so.nargs as usize {
                so.at[k] = p.map_type(so.am[k], so.at[k]);
            }
            so.ety = p.map_type(so.etm, so.ety);
            so.vt = p.map_type(so.vm, so.vt);
            for s in 0..so.slots.len() {
                let sl = so.slots.index_mut(s);
                sl.ty = p.map_type(sl.tm, sl.ty);
            }
        }
        for i in 0..self.subst.len() {
            let sb = self.subst.index_mut(i);
            sb.at = p.map_type(sb.am, sb.at);
        }
        for i in 0..self.rets.len() {
            let v = self.rets.index_mut(i);
            v.ty = p.map_type(v.tm, v.ty);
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
        self.lane_memo.clear();
        self.lane_rows.truncate(0);
        self.lane_envs.truncate(0);
        self.lane_pool.truncate(0);
        self.lane_fail.clear();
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

/// Result of capturing a CTFE value into the `Interp.statics` graph (`root` indexes the root `StaticObj`).
pub(package) struct StaticRes {
    pub(package) ok: bool,
    pub(package) root: u32,
}

/// Scalar/length summary of a compile-time `TypeInfo` used to fold pure projections without emitting `.rodata`.
pub(package) struct TiSummary {
    pub(package) name: String,
    pub(package) qname: String,
    pub(package) kind: u64,
    pub(package) elem: u64,
    pub(package) size: u64,
    pub(package) align: u64,
    pub(package) len: u64,
    pub(package) nfields: u64,
    pub(package) nvariants: u64,
    pub(package) nmeta: u64,
    pub(package) nmethods: u64,
    pub(package) nattrs: u64,
}

const fn obj_meta(dst: &mut IObj, src: &IObj) {
    dst.dead = src.dead;
    dst.is_enum = src.is_enum;
    dst.clos = src.clos;
    dst.uactive = src.uactive;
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

/// Allocation watermark saved on frame entry so `drop_mark` reclaims stack-scoped `IObj`s on return.
pub(package) struct BodyMark {
    pub(package) slots: usize,
    pub(package) boxes: usize,
}

/// Mutable CTFE abstract object (struct, enum, union, array, slice buffer, closure env, or heap allocation)
/// stored in `Interp.objs` and recycled via `free_ids`.
pub(package) struct IObj {
    pub(package) slots: Vector<IVal>,
    pub(package) bytes: u64,
    pub(package) esz: u64, // element stride in bytes for pointer arithmetic
    pub(package) uactive: i32, // active union member index, or `-1`
    pub(package) dn: NodeId,
    pub(package) et: TypeId,
    pub(package) at: [TypeId; OBJ_ARGS],
    pub(package) dm: ModuleId,
    pub(package) em: ModuleId,
    pub(package) am: [ModuleId; OBJ_ARGS],
    pub(package) dead: u8, // 1 after free/storage death (guards use-after-free)
    pub(package) is_enum: u8,
    pub(package) heap: u8, // 1 for heap-allocated buffer surviving frame return
    pub(package) clos: u8,
    pub(package) item: u8, // 1 for frozen top-level `const`/`static` item object
    pub(package) frame: u8,
    pub(package) nargs: u8,
    pub(package) lvl: u8, // isolation nesting level
    pub(package) esc: u8,
    pub(package) unchg: u8,
}
static_assert(sizeof(IObj) == (sizeof(Vector<IVal>) + 90 + 7) / 8 * 8, "IObj keeps its members in alignment order");

const OBJ_SLOTS: u64 = (sizeof(IObj) + sizeof(IVal) - 1) as u64 / sizeof(IVal) as u64;
pub(module) const DEAD_FREED: u8 = 1;
const DEAD_RETURNED: u8 = 2;
const MAX_OBJ_ID: usize = 0xFFFFFFFE;

pub(module) const fn none() IVal {
    return IVal { kind: IV_NONE, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 };
}

pub(module) const fn iv_unit() IVal {
    return IVal { kind: IV_UNIT, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 };
}

pub(module) const fn iv_int(tm: ModuleId, ty: TypeId, v: i64) IVal {
    return IVal { kind: IV_INT, tm: tm, ty: ty, i: v, f: 0.0 };
}

pub(module) const fn iv_bool(tm: ModuleId, ty: TypeId, v: bool) IVal {
    let mut i: i64 = 0;
    if v {
        i = 1;
    }
    return IVal { kind: IV_BOOL, tm: tm, ty: ty, i: i, f: 0.0 };
}

pub(module) const fn iv_float(tm: ModuleId, ty: TypeId, v: f64) IVal {
    return IVal { kind: IV_FLOAT, tm: tm, ty: ty, i: 0, f: v };
}

pub(module) const fn iv_ptr(tm: ModuleId, ty: TypeId, obj: u32, off: u32) IVal {
    return IVal { kind: IV_PTR, tm: tm, ty: ty, i: obj as i64 << 32 | off as i64, f: 0.0 };
}

pub(package) const fn pv_obj(v: IVal) u32 {
    return (v.i >> 32) as u32;
}

pub(package) const fn pv_off(v: IVal) u32 {
    return (v.i & 0xFFFFFFFF) as u32;
}

const fn vmix(h: u64, v: u64) u64 {
    let x = (h ^ v).wrapping_mul(0x9E3779B97F4A7C15u64);
    return x ^ x >> 31;
}

pub(module) const fn it_isfinite(x: f64) bool {
    return math::fabs(x) <= F64_MAX;
}

// Signed 64-bit arithmetic result paired with an overflow flag for checked CTFE operations.
pub(module) struct OvfRes {
    pub(package) ovf: bool,
    pub(package) v: i64,
}

pub(module) const fn add_ovf(a: i64, b: i64) OvfRes {
    let (v, o) = a.overflowing_add(b);
    return OvfRes { ovf: o, v: v };
}

pub(module) const fn sub_ovf(a: i64, b: i64) OvfRes {
    let (v, o) = a.overflowing_sub(b);
    return OvfRes { ovf: o, v: v };
}

pub(module) const fn mul_ovf(a: i64, b: i64) OvfRes {
    let (v, o) = a.overflowing_mul(b);
    return OvfRes { ovf: o, v: v };
}

pub(module) const fn bt_signed(b: BuiltinType) bool {
    return b == BuiltinType::BT_I8 || b == BuiltinType::BT_I16 || b == BuiltinType::BT_I32 || b == BuiltinType::BT_I64 || b == BuiltinType::BT_ISIZE;
}

pub(module) const fn bt_bits(b: BuiltinType, pw: i32) i32 {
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

pub(module) const fn wrap_to(b: BuiltinType, v: i64, pw: i32) i64 {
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

pub(module) const fn fits(b: BuiltinType, v: i64, pw: i32) bool {
    return wrap_to(b, v, pw) == v;
}

/// Return the exact signed value of evaluated integer `v` (decoding unsigned `u64`/`usize` bits past `i64::MAX`).
pub(package) const fn iv_exact(v: &IVal) i128 {
    let big = v.i < 0 && (v.ty == Ast::builtin(BuiltinType::BT_U64) || v.ty == Ast::builtin(BuiltinType::BT_USIZE));
    return cval_exact(v.i, pick(big, BuiltinType::BT_U64, BuiltinType::BT_I64));
}

pub(module) const fn bt_unsigned(b: BuiltinType) bool {
    return b == BuiltinType::BT_U8 || b == BuiltinType::BT_U16 || b == BuiltinType::BT_U32 || b == BuiltinType::BT_U64 || b == BuiltinType::BT_USIZE || b == BuiltinType::BT_CHAR;
}

/// Result of a compile-time `f64`/`f32` libm evaluation (`ok == false` when unimplemented or domain-trapped).
pub(package) struct DblRes {
    pub(package) ok: bool,
    pub(package) v: f64,
}

pub(module) const fn libm_exact(name: str) bool {
    return name == "sqrt" || name == "fabs" || name == "floor" || name == "ceil" || name == "trunc" || name == "round" || name == "nearbyint" || name == "fmod" || name == "copysign" || name == "fmin" || name == "fmax" || name == "fma";
}

const LIBM1_NAMES: [str<'static>; 27] = [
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
    "nearbyint",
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
    let k = libm_idx(LIBM1_NAMES[0..27], name);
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
        25 => math::nearbyint(x),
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

// Evaluate single-precision libm directly (`sqrtf`, etc.) rather than narrowing `f64`, which can double-round.
pub(package) const fn libm1f(name: str, x: f32) DblRes {
    let k = libm_idx(LIBM1_NAMES[0..27], name);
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
        25 => math::nearbyintf(x),
        _ => math::fabsf(x),
    };
    return DblRes { ok: true, v: v };
}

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

/// Generic instantiation record whose `static_assert` statements must be verified once concrete type args are bound.
pub(package) struct InstAssert {
    pub(package) f: DefId,
    pub(package) np: u8,
    pub(package) prm: [NodeId; 8],
    pub(package) ams: [ModuleId; 8],
    pub(package) ats: [TypeId; 8],
}

extend InstAssert as PlainPersist {}

/// Deferred compile-time fold diagnostic recorded during CTFE and surfaced on the owning module.
pub(package) struct IFoldErr {
    pub(package) m: ModuleId,
    pub(package) id: NodeId,
    pub(package) span: tok::Span,
    pub(package) kind: u8,
    pub(package) detail: String,
}

/// Flattened scalar leaf (`LF_INT`, `LF_BOOL`, `LF_FLOAT`, or `LF_BYTES`) extracted from a folded `const fn` aggregate.
pub(package) struct Leaf {
    pub(package) kind: u8,
    pub(package) v: i64,
}

pub(package) const LF_INT: u8 = 0;
pub(package) const LF_BOOL: u8 = 1;
pub(package) const LF_FLOAT: u8 = 2;
pub(package) const LF_BYTES: u8 = 3;
pub(package) const LF_UNINIT: u8 = 4;
/// Maximum scalar leaves allowed in a folded `const fn` call value (`eval_leaves`).
pub(package) const FOLD_LEAVES: usize = 256;

/// Cached flattened representation of a folded `const fn` result (`leaves` plus backing byte slice for `LF_BYTES`).
pub(package) struct FoldRow {
    pub(package) leaves: Vector<Leaf>,
    pub(package) bytes: Vector<u8>,
}

/// Cached layout offsets (`ptr`/`len` slot indices) for a prelude slice/string/vector declaration recognized by CTFE.
pub(package) struct DeclView {
    pub(package) p: i32,
    pub(package) l: i32,
    pub(package) fp: i32,
    pub(package) fl: i32,
    pub(package) kind: u8,
}

const MEMO_KEEP_ROWS: usize = 4096;

/// One memoized pure scalar `const fn` call entry indexing its argument slice `[a0 .. a0 + n)` in `CallMemo.args`.
pub(package) struct MemoRow {
    pub(package) a0: u32,
    pub(package) n: u32,
    pub(package) fm: ModuleId,
    pub(package) fnode: NodeId,
    pub(package) v: IVal,
}

/// Per-evaluation scalar call memo cleared on every top-level reset so budget accounting never depends
/// on evaluation order across unrelated constants.
pub(package) struct CallMemo {
    pub(package) ix: Map<u64, u32>,
    pub(package) rows: Vector<MemoRow>,
    pub(package) args: Vector<IVal>,
}

/// Composite `(callee, receiver_type)` hash key for interface-method dispatch resolution in CTFE.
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

    /// Mix `callee` and `recv` into hasher `h` using FNV-1a prime mixing.
    pub fn hash_into<H: Hasher>(self: &Self, h: &mut H) {
        let x = (self.callee ^ self.recv.wrapping_mul(1099511628211u64)).wrapping_mul(1099511628211u64);
        after_one(&*h, le_u64(x));
        h.write_u64(x);
    }
}

extend MKey as Eq {
    /// Return true when both `callee` and `recv` match.
    pub fn eq(self: &Self, other: &Self) bool {
        return self.callee == other.callee && self.recv == other.recv;
    }
}

pub(module) const DT_ITEM: u8 = 0;
pub(module) const DT_FOLD: u8 = 1;
pub(module) const DT_LANES: u8 = 2;

/// Deferred CTFE demand task (`DT_ITEM`, `DT_FOLD`, or `DT_LANES`) queued for post-check evaluation.
pub(package) struct DTask {
    pub(package) kind: u8,
    pub(package) id: u64,
    pub(package) m: ModuleId,
    pub(package) node: NodeId,
}

pub(module) const fn dtask_id(kind: u8, key: u64) u64 {
    return kind as u64 << 62 | key;
}

/// Cache key identifying a lowered CTFE body `(def)` plus its slice `[b0 .. b0 + bn)` of monomorphic type bindings.
pub(package) struct BodyKey {
    pub(package) def: u64,
    pub(package) b0: u32,
    pub(package) bn: u32,
}

/// Memoized SIMD lane-shuffle/mask expression evaluation storing its generic environment `[e0..e0+en)` and lane indices `[v0..v0+vn)`.
pub(package) struct LaneRow {
    pub(package) m: ModuleId,
    pub(package) id: NodeId,
    pub(package) e0: u32,
    pub(package) en: u32,
    pub(package) v0: u32,
    pub(package) vn: u32,
    pub(package) ok: bool,
}

// Isolation frame saved on nested CTFE entry (`iso_enter`/`iso_leave`) to keep budgets, call stacks, and memos disjoint.
pub(module) struct Iso {
    pub(package) steps: u32,
    pub(package) nframes: u32,
    pub(package) fstack: [DefId; 48],
    pub(package) lvl: u8,
    pub(package) live: u64,
    pub(package) a0: usize,
    pub(package) inst_n: u32,
    pub(package) untrapped: bool,
    pub(package) tcf: bool,
    pub(package) memo: CallMemo,
}

// Cached blanket `extend<T> T as Interface` candidate paired with its unbound type parameter index `bp`.
pub(module) struct BlanketExt {
    pub(module) ext: DefId,
    pub(module) iface: DefId,
    pub(module) bp: i32,
}

/// Stateful Core IR compile-time evaluator owning the abstract object store, lowered-callee cache,
/// bytecode cache, and per-package evaluation memos.
pub(package) struct Interp {
    pub(package) pkg: *const loader::Package,
    pub(package) steps: u32,
    pub(package) max_steps: u32,
    pub(package) max_slots: u64,
    pub(package) build_steps: u32,
    pub(package) build_mem: u64,
    pub(package) objs: UnsafeCell<Vector<IObj>>,
    pub(package) objs_live: usize,
    pub(package) live_slots: u64,
    pub(package) free_ids: Vector<u32>,
    pub(package) alog: Vector<u32>,
    pub(package) lvl: u8,
    pub(package) ndepth: u32,
    pub(package) inst_n: u32,
    pub(package) defer_base: i64,
    pub(package) deferred: bool,
    pub(package) defer_task: DTask,
    pub(package) defer_ephem: Vector<u64>,
    pub(package) defer_frozen_keep: usize,
    pub(package) fold_fail: Set<u64>,
    pub(package) lane_fail: Map<u64, u8>,
    pub(package) esc_work: Vector<u32>,
    pub(package) esc_ptrs: Vector<u32>,
    pub(package) slot_cap: u64,
    pub(package) zcell: u32,
    pub(package) failed: bool,
    pub(package) ffi: bool,
    pub(package) pun_ok: bool,
    pub(package) pun_slot: i64,
    pub(package) deref_obj: u32,
    pub(package) trap: str<'static>,
    pub(package) trap_kind: u8,
    pub(package) trap_steps: u32,
    pub(package) trap_depth: u32,
    pub(package) nframes: u32,
    pub(package) fstack: [DefId; 48],
    pub(package) trap_nframes: u8,
    pub(package) trap_stack: [DefId; 48],
    pub(package) lsvc: lay::Svc,
    pub(package) csteps: Vector<ConstStep>,
    pub(package) bodies: Vector<Box<irl::Lowerer>>,
    pub(package) body_keys: Vector<u64>,
    pub(package) body_plain: Vector<u64>,
    pub(package) body_ix: Map<u64, u64>,
    pub(package) body_def: Vector<BodyKey>,
    pub(package) body_binds: Vector<ISub>,
    pub(package) body_slot: Vector<u64>,
    pub(module) spill_raw: Vector<u8>,
    pub(package) keep_view: *mut irl::Keep,
    pub(package) copy_kept: bool,
    pub(package) parent: *const Interp,
    pub(package) st_lookups: u64,
    pub(package) st_kept_hits: u64,
    pub(package) st_fresh: u64,
    pub(package) st_fresh_generic: u64,
    pub(package) st_fresh_miss: u64,
    pub(package) cont_memo: Map<u64, u64>,
    pub(package) method_memo: Map<MKey, u64>,
    pub(package) conf_memo: Map<MKey, u64>,
    pub(package) conf_pool: Vector<DefId>,
    pub(package) ext_ix: Map<u64, u64>,
    pub(package) ext_pool: Vector<DefId>,
    pub(module) ext_ver: u64,
    pub(module) blanket_exts: Vector<BlanketExt>,
    pub(package) libm_ix: Map<u64, u32>,
    pub(package) libm_built: bool,
    pub(package) call_memo: CallMemo,
    pub(package) item_memo: Map<u64, IVal>,
    pub(package) item_active: Vector<u64>,
    pub(package) item_seen: Set<u64>,
    pub(package) item_fail: Map<u64, ItemFail>,
    pub(package) item_fail_frames: Vector<DefId>,
    pub(package) item_objs: Map<u64, IVal>,
    pub(package) item_aggs: Map<u64, IVal>,
    pub(package) item_frozen: Vector<IObj>,
    pub(package) item_dead: Map<u64, ItemFail>,
    pub(package) item_dead_frames: Vector<DefId>,
    pub(package) item_cells: Map<u64, u32>,
    pub(package) rets: Vector<IVal>,
    pub(package) argpool: Vector<Vector<IVal>>,
    pub(package) ufree: Set<u64>,
    pub(package) ufree_built: bool,
    pub(package) subst: Vector<ISub>,
    pub(package) sub_base: usize,
    pub(package) view_memo: Map<u64, DeclView>,
    pub(package) lane_memo: Map<u64, u32>,
    pub(package) fold_memo: Map<u64, i64>,
    pub(package) fold_rows: Vector<FoldRow>,
    pub(package) lane_rows: Vector<LaneRow>,
    pub(package) lane_envs: Vector<irl::LSub>,
    pub(package) lane_pool: Vector<u64>,
    pub(package) statics: Vector<StaticObj>,
    pub(package) all_typed: bool,
    pub(package) record_folds: bool,
    pub(package) record_pause: u32,
    pub(package) trap_in_constfn: bool,
    pub(package) item_unseen: bool,
    pub(module) used_has_probe: bool,
    pub(module) fast_ops: Map<u64, u16>,
    pub(module) bc_progs: Vector<Box<vm::BcProg>>,
    pub(module) bc_idx: Vector<i32>,
    pub(module) bc_tab: vm::OpTab,
    pub(module) pa_bc_body: *const ir::CoreBody,
    pub(module) pa_bc_owner: DefId,
    pub(module) pa_bc_prog: Option<Box<vm::BcProg>>,
    pub(module) edge_item: loader::ItemId,
    pub(module) edge_last: u64,
    pub(module) edge_seen: Set<u64>,
    pub(package) elock_on: bool,
    pub(package) cur_item: loader::ItemId,
    pub(package) cur_fn: DefId,
    pub(package) reach: *mut gitems::Reach,
    pub(package) elock_sem: psy::Semaphore,
    pub(package) elock_state: UnsafeCell<u64>,
    pub(package) elock_owner: usize,
    pub(package) elock_depth: u32,
    pub(package) wl_own: i64,
    pub(package) lint_on: bool,
    pub(package) top_span: tok::Span,
    pub(package) trap_span: tok::Span,
    pub(package) in_run: u32,
    pub(package) ev_depth: u32,
    pub(package) fold_errs: Vector<IFoldErr>,
    pub(package) fold_seen: Set<u64>,
    pub(package) ememo: Map<u64, IVal>,
    pub(package) dbuf: String,
    pub(package) trap_texts: Vector<String>,
    pub(package) sref: Map<u64, i64>,
    pub(package) whole: Set<u64>,
    pub(package) ran0: Set<u64>,
    pub(package) fx: Vector<Vector<u8>>,
    pub(package) fxd: Vector<Vector<u8>>,
    pub(package) fx_no: Map<u64, FxNo<'static>>,
    pub(package) fx_depth: u32,
    pub(package) pending: Vector<u64>,
    pub(package) pending_consts: Vector<u64>,
    pub(package) pending_strict: Vector<bool>,
    pub(package) inst_asserts: Vector<InstAssert>,
    pub(package) inst_asserts_failed: bool,
    pub(package) sa_list: Vector<Vector<NodeId>>,
    pub(package) sa_built: Vector<bool>,
    pub(package) sa_done: Set<u64>,
    pub(package) body_missing: Vector<bool>,
    pub(package) body_miss_n: u64,
    pub(package) dyn_rec: bool,
    pub(package) reads: *mut Vector<u64>,
    pub(package) vals: *mut Vector<u64>,
    pub(package) breads: *mut Vector<u64>,
    pub(module) breads_seen: Set<u64>,
    pub(module) entry_site: u32,
    pub(module) rd_sites: Vector<u32>,
    pub(module) rd_owner: Vector<u64>,
    pub(module) cinit: Map<u64, u64>,
    pub(module) cinit_mods: Set<u32>,
    pub(module) reads_seen: Set<u64>,
    pub(module) reads_last: u64,
    pub(module) reads_ba: Map<u64, bool>,
    pub(module) rd_log: Vector<u64>,
    pub(module) rd_cap: u32,
    pub(module) rdeps: Map<u64, Vector<u64>>,
    pub(package) err_refused: bool,
    pub(package) ticks: u64,
    pub(package) unsup_ticks: u64,
    pub(package) unsup_rv: u8,
    pub(package) unsup_term: u8,
    pub(package) unsup_callee: DefId,
    pub(package) unsup_m: ModuleId,
    pub(package) unsup_span: tok::Span,
    pub(package) line_tabs: Map<ModuleId, Vector<u32>>,
    pub(package) pa_on: bool,
    pub(package) pa_set: bool,
    pub(package) pa_kind: u32,
    pub(package) pa_clause: u32,
    pub(package) pa_owner: DefId,
    pub(package) pa_depth: u32,
    pub(package) pa_span: tok::Span,
    pub(package) pa_top: tok::Span,
    pub(module) pa_refs: Vector<u32>,
    pub(module) pa_args: Vector<IVal>,
}

pub(module) fn field_type_node(a: &Ast, dn: NodeId, ord: u32) NodeId {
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

pub(module) fn gen_index(a: &Ast, dn: NodeId, nargs: u8, p: NodeId) i32 {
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

pub(module) fn ext_all_bound(list: &Vector<ISub>, xa: &Ast, xm: ModuleId, ext: NodeId, pat: TypeId) bool {
    let gens = xa.ext(ext).extend_def.generics;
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

pub(module) const fn ti_tuple_name<'a>(buf: *mut u8, k: u32) str<'a> {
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

fn closure_past_decls(p: &loader::Package, m: ModuleId, n: NodeId) bool {
    if (n & NODE_BODY) != 0 || m as usize >= p.modules.len() || !p.modules.at(m as usize).has_ast {
        return false;
    }
    let a = p.module_ast_const(m);
    return a.past_decls(n) && a.valid(n) && a.at_const(n).kind != NodeKind::NODE_FUNCTION;
}

extend Interp {
    pub(module) fn eval_reset(self: &mut Self, m: ModuleId) {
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

    pub(module) const fn p<'a>(self: &Self) &'a loader::Package {
        return unsafe &*self.pkg;
    }

    pub(module) const fn pw(self: &Self) i32 {
        return (lay::target_for(self.p().arch).ptr * 8) as i32;
    }

    pub(module) fn src_of<'a>(self: &Self, m: ModuleId) str<'a> {
        let s = self.p().source_of(m as usize);
        return unsafe str::from_raw(s.ptr(), s.len());
    }

    pub(module) fn span_is(self: &Self, m: ModuleId, s: tok::Span, lit: str) bool {
        let n = lit.len();
        if (s.end - s.start) as usize != n {
            return false;
        }
        return self.src_of(m).slice(s.start as usize, s.end as usize) == lit;
    }

    @cold
    pub(module) const fn it_trap(self: &mut Self, kind: u8, msg: str<'static>) {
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
    pub(module) const fn trap_none(self: &mut Self, kind: u8, msg: str<'static>) IVal {
        self.it_trap(kind, msg);
        return none();
    }

    pub(module) const fn st_vec(self: &Self, g: &mut StaticObj, op: &IObj) {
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

    pub(module) fn vec_tag(self: &mut Self, id: u32, m: ModuleId, t: TypeId) {
        let mut g = TYPE_NONE;
        let vec = self.ground_i(m, t, m, &mut g, 0) && self.p().module_ast_const(m).type_at(g).kind == TypeKind::TYPE_SIMD;
        self.obj_mut(id).em = pick(vec, m, 0);
        self.obj_mut(id).et = pick(vec, g, TYPE_NONE);
    }

    @cold
    pub(module) fn it_trap_text(self: &mut Self, kind: u8, text: String) {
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
        let t = self.trap_texts[k].as_str();
        self.it_trap(kind, unsafe str::from_raw(t.ptr(), t.len()));
    }

    @cold
    pub(module) const fn dead_trap(self: &mut Self, d: u8) bool {
        if d == DEAD_RETURNED {
            self.it_trap(IT_TRAP_UB_USE_AFTER_FREE, "use after return");
        } else {
            self.it_trap(IT_TRAP_UB_USE_AFTER_FREE, "use after free");
        }
        return false;
    }

    pub(module) const fn bail(self: &mut Self) IVal {
        self.failed = true;
        return none();
    }

    pub(module) const fn fail(self: &mut Self) bool {
        self.failed = true;
        return false;
    }

    pub(module) const fn tick(self: &mut Self) bool {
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

    @always_inline
    pub(module) const fn obj_valid(self: &Self, id: u32) bool {
        return id != 0 && id as usize <= self.objs_live;
    }

    pub(module) const fn obj_ptr(self: &Self, id: u32) *mut IObj {
        if id == 0 || id as usize > self.objs_live {
            return null;
        }
        return unsafe ((*self.objs.get()).as_mut_ptr() + (id - 1) as usize);
    }

    @always_inline
    pub(module) const fn obj_ref(self: &Self, id: u32) &IObj {
        if id == 0 || id as usize > self.objs_live {
            panic("Interp::obj_ref: invalid object id");
        }
        return self.objs.get_ref().at((id - 1) as usize);
    }

    @always_inline
    pub(module) const fn obj_mut(self: &mut Self, id: u32) &mut IObj {
        if id == 0 || id as usize > self.objs_live {
            panic("Interp::obj_mut: invalid object id");
        }
        return self.objs.get_mut().index_mut((id - 1) as usize);
    }

    pub(module) fn obj_decl(self: &mut Self, n: u32, dm: ModuleId, dn: NodeId) u32 {
        let o = self.obj_new(n);
        if o != 0 {
            self.obj_mut(o).dm = dm;
            self.obj_mut(o).dn = dn;
        }
        return o;
    }

    pub(module) fn obj_new(self: &mut Self, len: u64) u32 {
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

    pub(module) fn obj_static(self: &mut Self, len: u64) u32 {
        let id = self.obj_new(len);
        if id != 0 {
            self.obj_mut(id).lvl = 0;
        }
        return id;
    }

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
        for k in 0..self.esc_ptrs.len() {
            let tid = self.esc_ptrs[k];
            if self.obj_valid(tid) && self.obj_ref(tid).lvl > l {
                self.obj_mut(tid).esc = 1;
            }
        }
    }

    pub(module) fn store(self: &mut Self, id: u32, slot: usize, v: IVal) {
        let l = {
            let o = self.obj_mut(id);
            o.slots.set(slot, v);
            o.lvl
        };
        if l < self.lvl && (v.kind == IV_OBJ || v.kind == IV_PTR) {
            self.esc_to(v, l);
        }
    }

    pub(module) fn region_close(self: &mut Self, a0: usize, depth: u8, l0: u8) {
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

    pub(module) fn iso_enter(self: &mut Self) Iso {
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

    pub(module) fn iso_leave(self: &mut Self, mut s: Iso, keep: bool, fold: bool) {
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

    pub(module) fn obj_resize(self: &mut Self, id: u32, len: u64) bool {
        let cur = self.obj_ref(id).slots.len() as u64;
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

    pub(module) fn obj_fill(self: &mut Self, id: u32, from: u64, n: u64, v: IVal, depth: i32) bool {
        let mut ok = true;
        for i in 0..n {
            let c = self.obj_clone(v, depth);
            ok = ok && (v.kind == IV_NONE || c.kind != IV_NONE);
            self.store(id, (from + i) as usize, c);
        }
        return ok;
    }

    pub(module) fn obj_clone(self: &mut Self, v: IVal, depth: i32) IVal {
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

    pub(module) fn obj_freeze(self: &mut Self, v: IVal, depth: i32) IVal {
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

    pub(module) fn obj_thaw(self: &mut Self, v: IVal) IVal {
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

    pub(module) fn store_through(self: &mut Self, pv: IVal, v: IVal) bool {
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

    pub(module) const fn loadp(self: &mut Self, pv: IVal, out: &mut IVal) bool {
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

    pub(module) fn user_free(self: &mut Self, dm: ModuleId, dn: NodeId) bool {
        if !self.ufree_built {
            self.build_ufree();
        }
        return self.ufree.contains(&(dm as u64 << 32 | dn as u64));
    }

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

    pub(module) fn ground_i(self: &Self, m: ModuleId, t: TypeId, dm: ModuleId, out: &mut TypeId, depth: u32) bool {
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

    pub(module) fn rty(self: &Self, m0: ModuleId, t0: TypeId, om: &mut ModuleId, ot: &mut TypeId) bool {
        let mut m = m0;
        let mut t = t0;
        for _ in 0..8 {
            if t == TYPE_NONE {
                return false;
            }
            if t >= 1 && t <= BuiltinType::BT_COUNT as u32 {
                *om = m;
                *ot = t;
                return true;
            }
            let a = self.p().module_ast_const(m);
            if !a.type_valid(t) {
                return false;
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

    pub(module) fn rty_ground(self: &Self, m0: ModuleId, t0: TypeId, om: &mut ModuleId, ot: &mut TypeId) bool {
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

    pub(module) fn rty_arg(self: &Self, m0: ModuleId, t0: TypeId, om: &mut ModuleId, ot: &mut TypeId) bool {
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

    pub(module) fn steps_fail(self: &mut Self, fm: ModuleId, fnode: NodeId) u32 {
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

    pub(module) fn arr_count(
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
                return -1;
            }
        }
        if !l.finish(sum, lay::target_for(self.p().arch).ptr == 4, &mut v) {
            return -1;
        }
        return len_count(v);
    }

    pub(module) const fn bt_of(self: &Self, m: ModuleId, t: TypeId, out: &mut BuiltinType) bool {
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

    pub(module) fn ty_no_const(self: &Self, m: ModuleId, t: TypeId, depth: u32) bool {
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

    pub(module) const fn has_attr(self: &Self, m: ModuleId, owner: NodeId, kind: AttrKind) bool {
        return self.p().module_ast_const(m).attr_of(owner, kind) != null;
    }

    pub(module) fn body_of(self: &mut Self, m: ModuleId, fnode: NodeId, binds: &Vector<ISub>, closure: bool) i64 {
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
            let ki = (unsafe &*self.keep_view).view(m, fnode);
            if ki >= 0 {
                self.st_kept_hits += 1;
                let mut at = BODY_KEPT | ki as u64;
                if self.copy_kept || !(unsafe &*self.keep_view).kept.at(ki as usize).is_unpacked() {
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
            self.it_trap(IT_TRAP_PANIC, lw.user_msg);
            return -1;
        }
        if !ok {
            self.lower_refused(&lw);
            return -1;
        }
        if self.deferred {
            return -1;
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

    fn note_dyn_edge(self: &mut Self, m: ModuleId, item9: NodeId) {
        self.note_item_edge(self.p().item_of(m, item9));
    }

    pub(module) fn note_read(self: &mut Self, m: ModuleId, fnode: NodeId) {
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

    const fn read_owner(self: &Self) u64 {
        if self.rd_owner.len() != 0 {
            return self.rd_owner[self.rd_owner.len() - 1];
        }
        return u64::MAX;
    }

    pub(module) fn note_deps(self: &mut Self, key: u64) {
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

    pub(module) fn rd_enter(self: &mut Self, key: u64, val: bool) usize {
        self.rd_cap += 1;
        self.rd_sites.push(self.site_of(key, val));
        self.rd_owner.push(self.owner_fn(key));
        self.reads_last = u64::MAX;
        return self.rd_log.len();
    }

    pub(module) fn rd_leave(self: &mut Self, key: u64, mk: usize) {
        if (self.rd_sites[self.rd_sites.len() - 1] & RD_VAL) != 0 {
            self.rd_log.truncate(mk);
        } else {
            let mut ds = Vector::<u64>::new();
            for i in mk..self.rd_log.len() {
                ds.push(self.rd_log[i]);
            }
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

    pub(module) fn init_of(self: &mut Self, key: u64) u64 {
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

    pub(module) fn val_note(self: &mut Self, key: u64, v: IVal, ok: bool) {
        if self.vals == null || !ok || self.deferred || key == u64::MAX {
            return;
        }
        let h = self.val_hash(v);
        unsafe (*self.vals).push(key);
        unsafe (*self.vals).push(h);
    }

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

    pub(module) fn note_body_edge(self: &mut Self, m: ModuleId, fnode: NodeId) {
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

    /// Set the active dependency reader under the engine lock (`ITEM_NONE` sees all checked items).
    pub(package) const fn set_reader(self: &mut Self, item: loader::ItemId, r: *mut gitems::Reach) {
        self.cur_item = item;
        self.reads_last = u64::MAX;
        self.reach = r;
        self.lsvc.ev = self;
    }

    pub(module) fn lower_refused(self: &mut Self, lw: &irl::Lowerer) {
        self.err_refused = self.err_refused || lw.failed_on_error_type();
        if lw.need_n != NODE_NONE {
            self.note_missing(lw.need_m);
            let it = gitems::owner_of(self.p(), lw.need_m, lw.need_n);
            if it != loader::ITEM_NONE {
                self.note_item_edge(it);
            }
        }
    }

    pub(module) fn lowerer(self: &Self, m: ModuleId, owner: NodeId) irl::Lowerer {
        let mut lw = irl::Lowerer::new(self.pkg, m, owner);
        lw.read_for(self);
        return lw;
    }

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

    pub(module) fn ext_readable(self: &mut Self, m: ModuleId, ext: NodeId) bool {
        if self.visible_node(m, ext) {
            let _ = self.p().module_ast_const(m);
            return true;
        }
        self.note_missing(m);
        self.note_dyn_edge(m, ext);
        return self.fail();
    }

    fn note_missing(self: &mut Self, m: ModuleId) {
        while self.body_missing.len() <= m as usize {
            self.body_missing.push(false);
        }
        self.body_missing.set(m as usize, true);
        self.body_miss_n += 1;
    }

    pub(module) fn body_avail(self: &mut Self, m: ModuleId, id: NodeId) bool {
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

    pub(module) fn own_kept(self: &mut Self, ki: u64) u64 {
        let kv = unsafe &*self.keep_view;
        let kl: *const irl::KeptBody = kv.kept.at(ki as usize);
        let d = unsafe (*kl).owner;
        let mut lw = irl::Lowerer::new(self.pkg, d.module, d.node);
        if unsafe (*kl).is_unpacked() {
            let mut kc = irl::KeptBody::copy(unsafe (*kl).unpacked_ref(), unsafe &(*kl).closures);
            lw.take_kept_with_spill(&mut kc, null);
        } else {
            let _ = unsafe (*kl).unpack_into(kv.spill_ptr(), &mut self.spill_raw, &mut lw.body);
            if self.spill_raw.capacity() > 262144 {
                self.spill_raw = Vector::<u8>::new();
            }
            lw.closures.extend_copy(unsafe &(*kl).closures);
        }
        self.bodies.push(Box::new(lw));
        return self.bodies.len() as u64 - 1;
    }

    pub(module) fn body_at(self: &Self, bidx: i64) *const ir::CoreBody {
        let sl = self.body_slot[bidx as usize];
        if (sl & BODY_KEPT) != 0 {
            assert(self.keep_view != null);
            return (unsafe &*self.keep_view).kept.at((sl & BODY_MASK) as usize).unpacked_ref();
        }
        if (sl & BODY_PARENT) != 0 {
            return &(unsafe &*self.parent).bodies.at((sl & BODY_MASK) as usize).get().body;
        }
        return &self.bodies.at(sl as usize).get().body;
    }

    /// Open a read-only view of `keep` for callee lookup; `keep` must not reallocate or move entries
    /// until `keep_view_clear` (enforced by `Keep.viewers`).
    pub(package) fn keep_view_set(self: &mut Self, keep: *mut irl::Keep) {
        assert(self.keep_view == null);
        self.eng_enter();
        unsafe (*keep).viewers += 1;
        self.keep_view = keep;
        self.eng_leave();
    }

    pub(package) fn st_absorb(self: &mut Self, other: &Interp) {
        self.eng_enter();
        self.st_lookups += other.st_lookups;
        self.st_kept_hits += other.st_kept_hits;
        self.st_fresh += other.st_fresh;
        self.st_fresh_generic += other.st_fresh_generic;
        self.st_fresh_miss += other.st_fresh_miss;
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

    /// Release the read-only `Keep` view before emission moves kept bodies out.
    pub(package) fn keep_view_clear(self: &mut Self) {
        if self.keep_view == null {
            return;
        }
        self.eng_enter();
        for i in 0..self.body_slot.len() {
            if (self.body_slot[i] & BODY_KEPT) != 0 {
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

    pub(package) const fn body_mark(self: &Self) BodyMark {
        return BodyMark { slots: self.body_slot.len(), boxes: self.bodies.len() };
    }

    /// Evict callee-cache entries added past `mark` whose AST remains live (retaining entries lowered
    /// from arenas that may be released).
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
        if self.spill_raw.capacity() > 65536 {
            self.spill_raw = Vector::<u8>::new();
        }
    }

    pub(package) fn clear_body_cache(self: &mut Self) {
        assert(self.nframes == 0 && self.in_run == 0 && self.ndepth == 0, "clear_body_cache runs between evaluations");
        self.bodies.clear();
        self.body_keys.clear_copy();
        self.body_plain.clear_copy();
        self.body_ix.clear();
        self.body_def.clear_copy();
        self.body_binds.clear_copy();
        self.body_slot.clear_copy();
        self.bc_progs.clear();
        self.bc_idx.clear_copy();
        self.pa_bc_body = null;
        self.pa_bc_prog = None;
        if self.spill_raw.capacity() > 65536 {
            self.spill_raw = Vector::<u8>::new();
        }
    }

    pub(module) fn constfn_fail(self: &mut Self) {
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

    pub(module) const fn note_unsup(self: &mut Self, m: ModuleId, sp: tok::Span, rv: u8, term: u8, callee: DefId) {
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

    @cold
    pub(module) fn unsup_text(self: &mut Self, out: &mut String) {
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

    pub(module) fn field_ordinal(self: &Self, dm: ModuleId, owner: NodeId, sub: NodeId) i64 {
        let a = self.p().module_ast_const(dm);
        let ms = a.ext(owner).aggregate.members;
        if a.at_const(owner).kind == NodeKind::NODE_ENUM {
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

    const fn view_kind(self: &Self, dm: ModuleId, dn: NodeId) u8 {
        for name in ["str", "Slice", "SliceMut", "Vector"] {
            if self.is_prelude_decl(dm, dn, name) {
                return 1;
            }
        }
        return pick(self.is_prelude_decl(dm, dn, "Array"), 2u8, 0u8);
    }

    pub(module) const fn is_prelude_decl(self: &Self, dm: ModuleId, dn: NodeId, name: str) bool {
        return self.p().is_prelude_item(DefId { module: dm, node: dn }, name);
    }

    pub(module) fn decl_view(self: &mut Self, dm: ModuleId, dn: NodeId) DeclView {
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
            dv.fp = self.ti_findf(dm, dn, "ptr");
            dv.fl = self.ti_findf(dm, dn, "len");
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

    pub(module) fn defer_leave(self: &mut Self) {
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

    pub(module) const fn flat_elem(self: &Self, tid: u32, no: i64, obj: &mut u32, slot: &mut u32) u8 {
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

    // Resolve Core IR `PlaceId` `pid` in frame `env` to its mutable `(obj, slot)` backing cell.
    // Lazily materializes `LS_STATIC_REF` cells and string literals, walks deref/field/index/downcast
    // projections with bounds and active-union checks, and traps with `IT_TRAP_UB_OOB` on out-of-bounds indexing.

    pub(module) fn ref_like(self: &Self, m: ModuleId, ty: TypeId) bool {
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if ty == TYPE_NONE || !self.rty(m, ty, &mut rm, &mut rt) {
            return false;
        }
        let yk = self.p().module_ast_const(rm).type_at(rt).kind;
        return yk == TypeKind::TYPE_REFERENCE || yk == TypeKind::TYPE_POINTER;
    }

    pub(module) const fn is_ubyte(self: &Self, m: ModuleId, t: TypeId) bool {
        let y = *self.p().module_ast_const(m).type_at(t);
        return y.kind == TypeKind::TYPE_BUILTIN && (y.builtin() == BuiltinType::BT_U8 || y.builtin() == BuiltinType::BT_CHAR);
    }

    pub(module) fn teq(self: &Self, ma: ModuleId, ta: TypeId, mb: ModuleId, tb: TypeId) bool {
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

    pub(module) fn container_of(self: &mut Self, fm: ModuleId, fnode: NodeId, out: &mut NodeId) i32 {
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

    pub(module) const fn past_contract_site(self: &Self, b: &ir::CoreBody, blk: ir::BlockId, all: bool) ir::BlockId {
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

    @cold
    pub(module) const fn assert_failed(self: &mut Self, b: &ir::CoreBody, blk: u32, sp: tok::Span) {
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

    pub(module) const fn pa_ref(self: &Self, id: u32) bool {
        for i in 0..self.pa_refs.len() {
            if self.pa_refs[i] == id {
                return true;
            }
        }
        return false;
    }

    pub(module) const fn fm_refused(self: &Self) bool {
        return self.pa_on && (self.p().cg & bman::CG_FAST_MATH) != 0;
    }

    /// Execute kept body `b` for `@prove_exhaustive` on `args` within `steps` steps (bits in `refs` wrap
    /// arguments as shared references); returns `PR_*`.

    pub(module) const fn variant_enum(self: &Self, vm: ModuleId, vd: NodeId, pos: &mut i32) NodeId {
        let mut p64: i64 = 0;
        let en = self.p().variant_enum(DefId { module: vm, node: vd }, &mut p64);
        *pos = p64 as i32;
        return en;
    }

    pub(package) const fn trap_get(self: &Self) str {
        return self.trap;
    }

    pub(package) const fn trap_in_item(self: &Self) bool {
        return self.trap_depth != 0;
    }

    pub(package) const fn trap_kind_get(self: &Self) u8 {
        return self.trap_kind;
    }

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
            if !Ast::in_body(fv.node) && a.at_const(fv.node).kind == NodeKind::NODE_FUNCTION {
                let nm = a.at_const(a.ext_name(fv.node)).as_data.name.text;
                out.push_str(self.src_of(fv.module).slice(nm.start as usize, nm.end as usize));
            } else {
                out.push_str("<closure>");
            }
            i += 1;
        }
    }

    pub(module) fn record_fold_err(self: &mut Self, m: ModuleId, id: NodeId) {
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

    pub(module) fn tof(self: &Self, m: ModuleId, a: &Ast, n: NodeId) TypeId {
        if !self.visible_node(m, n) {
            return TYPE_NONE;
        }
        let _ = self.p().module_ast_const(m);
        return a.type_of(n);
    }

    pub(module) fn etok() usize {
        let c = (unsafe sc_runtime::sc_rt_tls_get()) as usize;
        if c == 0 {
            return 1;
        }
        return c;
    }

    /// Acquire the reentrant engine lock so callers can read trap fields coherently with their evaluation.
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

    pub(module) fn eng_enter(self: &mut Self) {
        if !self.elock_on {
            return;
        }
        let tok = Interp::etok();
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

    pub(module) fn eng_leave(self: &mut Self) {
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

    pub(module) const fn ti_findf(self: &Self, dm: ModuleId, dn: NodeId, name: str) i32 {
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
}

pub(module) const fn memo_key(fm: ModuleId, fnode: NodeId, args: &Vector<IVal>) u64 {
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

const fn same_ival(a: IVal, b: IVal) bool {
    return a.kind == b.kind && a.tm == b.tm && a.ty == b.ty && a.i == b.i && f64_bits(a.f) == f64_bits(b.f);
}

extend SSlot {
    pub(package) const fn f(self: &Self) f64 {
        return f64_from_bits(self.i as u64);
    }

    pub(package) const fn child(self: &Self) u32 {
        return self.i as u32;
    }
}

extend CallMemo {
    pub(module) fn find(self: &Self, key: u64, fm: ModuleId, fnode: NodeId, args: &Vector<IVal>, out: &mut IVal) bool {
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

    pub(module) fn put(self: &mut Self, key: u64, fm: ModuleId, fnode: NodeId, args: &Vector<IVal>, v: IVal) {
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

    pub(module) fn new() CallMemo {
        return CallMemo { ix: Map::<u64, u32>::new(), rows: Vector::<MemoRow>::new(), args: Vector::<IVal>::new() };
    }

    fn reset(self: &mut Self) {
        if self.rows.len() > MEMO_KEEP_ROWS {
            let _ = replace(self, CallMemo::new());
        } else if self.rows.len() != 0 {
            self.clear();
        }
    }
}
