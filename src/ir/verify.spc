// Core IR structural verifier: rejects a body when a structural invariant fails. The checks are
// pure reads; the IR tests and the SC_CORE_IR re-verification of inlined bodies run them. A
// symbolic or error type is always permitted in a generic body.
import ast::ast as *;
import ir::core as ir;
import lexer::token_type as tt;
import module::loader as loader;

// The six prelude length-carrying views whose safe access must address through an explicit
// check result. Looked up once per verified body; a null package skips the def-chain rules
// (structural-only verification, used by unit fixtures).
struct SafeViews {
    pub(package) s_str: DefId,
    pub(package) s_slice: DefId,
    pub(package) s_slice_mut: DefId,
    pub(package) s_vector: DefId,
    pub(package) s_string: DefId,
    pub(package) s_array: DefId,
}

const fn hit_def(h: loader::LookupHit) DefId {
    return DefId { module: h.mid, node: h.node };
}

fn safe_views(pk: &loader::Package) SafeViews {
    return SafeViews {
        s_str: hit_def(pk.prelude_lookup("str", true)),
        s_slice: hit_def(pk.prelude_lookup("Slice", true)),
        s_slice_mut: hit_def(pk.prelude_lookup("SliceMut", true)),
        s_vector: hit_def(pk.prelude_lookup("Vector", true)),
        s_string: hit_def(pk.prelude_lookup("String", true)),
        s_array: hit_def(pk.prelude_lookup("Array", true)),
    };
}

const fn same_def(a: DefId, node: NodeId, m: ModuleId) bool
    ensures |r| r == (a.node != NODE_NONE && a.node == node && a.module == m)
{
    return a.node != NODE_NONE && a.node == node && a.module == m;
}

// Peel reference wrappers: safe indexing and slicing operate through autoref.
fn peel_refs(da: &Ast, ty0: TypeId) TypeId {
    let mut ty = ty0;
    let mut guard = 0;
    while guard < 3 && ty != TYPE_NONE {
        let y = *da.type_at(ty);
        if y.kind != TypeKind::TYPE_REFERENCE {
            break;
        }
        ty = y.as_data.elem;
        guard += 1;
    }
    return ty;
}

// Is `ty` (after peeling references) one of the checked views (str/Slice/SliceMut/Vector/String)?
// Mirrors the lowering's checked_view gate; symbolic and unresolved types answer false, so the
// rule fires only where the lowering provably inserted a check.
fn is_checked_view(da: &Ast, sv: &SafeViews, ty0: TypeId) bool {
    let ty = peel_refs(da, ty0);
    if ty == TYPE_NONE {
        return false;
    }
    let y = *da.type_at(ty);
    if y.kind == TypeKind::TYPE_STRUCT {
        return same_def(sv.s_str, y.as_data.decl, y.module);
    }
    if y.kind != TypeKind::TYPE_INSTANCE {
        return false;
    }
    let it = *da.instance(y.as_data.inst);
    return same_def(sv.s_slice, it.decl, it.module) || same_def(sv.s_slice_mut, it.decl, it.module) || same_def(
        sv.s_vector,
        it.decl,
        it.module,
    ) || same_def(sv.s_string, it.decl, it.module);
}

// Is `ty` (after peeling references) a range-validated slicing base: a checked view, a raw
// array, or the prelude Array instance?
fn is_sliceable(da: &Ast, sv: &SafeViews, ty0: TypeId) bool {
    let ty = peel_refs(da, ty0);
    if ty == TYPE_NONE {
        return false;
    }
    if is_checked_view(da, sv, ty) {
        return true;
    }
    let y = *da.type_at(ty);
    if y.kind == TypeKind::TYPE_ARRAY {
        return true;
    }
    if y.kind != TypeKind::TYPE_INSTANCE {
        return false;
    }
    let it = *da.instance(y.as_data.inst);
    return same_def(sv.s_array, it.decl, it.module);
}

// Pure mark classifier for an operand with kind `kind`, projection length `proj_len`, and base
// local's mark `local_mark`: returns `local_mark` only for a whole-local copy or move, else 3 (poisoned).
const fn op_mark_of(kind: u8, proj_len: u32, local_mark: u8) u8
    ensures |r| r == if (kind == ir::OP_COPY || kind == ir::OP_MOVE) && proj_len == 0 {
        local_mark
    } else {
        3u8
    }
{
    if kind != ir::OP_COPY && kind != ir::OP_MOVE {
        return 3;
    }
    if proj_len != 0 {
        return 3;
    }
    return local_mark;
}

// The def-chain mark of operand `opid` when it copies a whole local; 3 (poisoned) otherwise.
const fn op_mark(b: &ir::CoreBody, marks: &Vector<u8>, opid: u32) u8 {
    let o = b.operand(opid);
    if o.kind != ir::OP_COPY && o.kind != ir::OP_MOVE {
        return 3;
    }
    let p = b.place(o.data);
    return op_mark_of(o.kind, p.proj_len, marks[p.base as usize]);
}

// Def-chain mark soundness: constants and projected places are always poisoned (mark 3) and can
// never satisfy a checked element (1), range (2), or vector-group (4) bounds-check requirement.
lemma def_chain_mark_sound(kind: u8, proj_len: u32, local_mark: u8)
    ensures !(kind != ir::OP_COPY && kind != ir::OP_MOVE) || op_mark_of(kind, proj_len, local_mark) == 3
    ensures !(proj_len != 0) || op_mark_of(kind, proj_len, local_mark) == 3
    ensures !(op_mark_of(kind, proj_len, local_mark) == 1 || op_mark_of(kind, proj_len, local_mark) == 2 || op_mark_of(
        kind,
        proj_len,
        local_mark,
    ) == 4) || (kind == ir::OP_COPY || kind == ir::OP_MOVE) && proj_len == 0 && local_mark == op_mark_of(
        kind,
        proj_len,
        local_mark,
    )
{}

// The width in bits of a vector type's lanes, 0 when symbolic.
const fn lane_bits(da: &Ast, y: &Ty) u64 {
    let e = *da.type_at(y.as_data.arr.elem);
    if e.kind == TypeKind::TYPE_BUILTIN {
        return bt_lane_bits(e.builtin());
    }
    return 0;
}

// The lane class of a vector type's lanes: 1 signed integer, 2 unsigned integer, 3 float, 0 symbolic.
const fn lane_class(da: &Ast, y: &Ty) u8 {
    let e = *da.type_at(y.as_data.arr.elem);
    if e.kind != TypeKind::TYPE_BUILTIN {
        return 0;
    }
    let bt = e.builtin();
    if bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64 {
        return 3;
    }
    return pick(
        bt == BuiltinType::BT_U8 || bt == BuiltinType::BT_U16 || bt == BuiltinType::BT_U32 || bt == BuiltinType::BT_U64,
        2u8,
        1u8,
    );
}

// The operand and result types of vector rvalue `r` (RV_SIMD by its code's row, and RV_BINARY,
// RV_UNARY and a numeric RV_CAST over vectors by the scalar operator rules per lane): the violated
// rule, or "". A symbolic lane type passes the lane-class rules (a generic body).
fn vec_types(da: &Ast, b: &ir::CoreBody, r: &ir::Rvalue) str<'static> {
    let res = *da.type_at(r.target);
    if r.kind == ir::RV_BINARY || r.kind == ir::RV_UNARY || r.kind == ir::RV_CAST && r.b == ir::CAST_NUMERIC {
        let a = *da.type_at(b.operand(r.a).ty);
        if a.kind != TypeKind::TYPE_SIMD && res.kind != TypeKind::TYPE_SIMD {
            return "";
        }
        if a.kind != TypeKind::TYPE_SIMD || res.kind != TypeKind::TYPE_SIMD || a.as_data.arr.len != res.as_data.arr.len {
            return "vector-operand-types";
        }
        if r.kind == ir::RV_CAST {
            return "";
        }
        let k = lane_class(da, &a);
        let t = pick(r.kind == ir::RV_UNARY, r.b as u8, r.c) as tt::TokenType;
        let shift = t == tt::TokenType::LeftShift || t == tt::TokenType::RightShift;
        let int_only = shift || t == tt::TokenType::Percent || t == tt::TokenType::Ampersand || t == tt::TokenType::Pipe || t == tt::TokenType::Caret || t == tt::TokenType::Tilde;
        let rhs = if r.kind == ir::RV_BINARY {
            b.operand(r.b).ty
        } else {
            r.target
        };
        if r.target != b.operand(r.a).ty || rhs != r.target && !(shift && rhs == a.as_data.arr.elem) {
            return "vector-operand-types";
        }
        if k != 0 && (int_only && k == 3 || r.kind == ir::RV_UNARY && t == tt::TokenType::Minus && k == 2) {
            return "vector-lane-class";
        }
        return "";
    }
    if r.kind != ir::RV_SIMD {
        return "";
    }
    let op = ir::simd_op(r.c);
    let mut tys: [TypeId; 4] = [TYPE_NONE; 4];
    for k in 0..r.b {
        tys[k as usize] = b.operand(b.oper_arg((r.a + k) as usize)).ty;
    }
    // The vector operand: the stored one, the last of the masked forms, the choice's first, else
    // operand 0 (the result for `iota` and the loads).
    let vt = if op.rule == ir::SR_ANY || op.rule == ir::SR_LOAD {
        r.target
    } else if op.rule == ir::SR_STORE || op.rule == ir::SR_MASKED || op.rule == ir::SR_MLOAD || op.rule == ir::SR_MSTORE {
        tys[(op.arity - 1) as usize]
    } else {
        tys[pick(op.rule == ir::SR_CHOOSE || op.rule == ir::SR_DOT4, 1usize, 0usize)]
    };
    let v = *da.type_at(vt);
    if v.kind != TypeKind::TYPE_SIMD {
        return "simd-vector-operand";
    }
    let k = lane_class(da, &v);
    let el = op.elem;
    if k != 0 && (el == ir::SE_INT && k == 3 || el == ir::SE_FLOAT && k != 3 || el == ir::SE_SIGNED && k == 2 || el == ir::SE_SINT && k != 1) {
        return "simd-lane-class";
    }
    if op.rule >= ir::SR_INDEX {
        return pick(lane_rules(da, b, r, &tys, &v, &res), "", "simd-operand-types");
    }
    let same = r.b < 2 || tys[1] == vt || op.rule == ir::SR_CHOOSE || op.rule == ir::SR_CHANGED || op.rule == ir::SR_LOAD || op.rule == ir::SR_STORE;
    let mask = res.kind == TypeKind::TYPE_MASK && res.as_data.arr.len == v.as_data.arr.len;
    let lanes = res.kind == TypeKind::TYPE_SIMD && res.as_data.arr.len == v.as_data.arr.len;
    // Lane counts and widths, 0 when symbolic (a generic body): a size rule holds unless both are known.
    let rv = res.kind == TypeKind::TYPE_SIMD;
    let vn = da.lanes(&v);
    let rn: u64 = if rv {
        da.lanes(&res)
    } else {
        0
    };
    let vb = lane_bits(da, &v);
    let rb: u64 = if rv {
        lane_bits(da, &res)
    } else {
        0
    };
    let open = vn * vb == 0 || rn * rb == 0;
    let ok = switch op.rule {
        ir::SR_VEC => same && r.target == vt && (r.b < 3 || tys[2] == vt),
        ir::SR_MASK => same && mask,
        ir::SR_CHOOSE => r.target == vt && tys[2] == vt && da.type_at(tys[0]).kind == TypeKind::TYPE_MASK && da.type_at(
            tys[0],
        ).as_data.arr.len == v.as_data.arr.len,
        ir::SR_LANES => same && lanes && (r.c != ir::SIMD_ABS_DIFF || rb == vb && lane_class(da, &res) == 2 || open) && (r.c != ir::SIMD_NARROW_CHECKED && r.c != ir::SIMD_NARROW_SAT || rb < vb && lane_class(
            da,
            &res,
        ) != 3 || open),
        ir::SR_CHANGED => mask && da.type_at(tys[1]).kind == TypeKind::TYPE_SIMD && da.type_at(tys[1]).as_data.arr.len == v.as_data.arr.len,
        ir::SR_HALF | ir::SR_CONCAT | ir::SR_BITCAST => same && res.kind == TypeKind::TYPE_SIMD && (op.rule == ir::SR_BITCAST || res.as_data.arr.elem == v.as_data.arr.elem) && (open || pick(
            op.rule == ir::SR_BITCAST,
            rn * rb == vn * vb,
            pick(op.rule == ir::SR_HALF, rn * 2 == vn, rn == vn * 2),
        )),
        ir::SR_LOAD | ir::SR_STORE => {
            // Operand 0 is a slice (`load`, `store`, then a `usize` start) or a pointer (the raw forms,
            // or a reference passed to their pointer parameter) of the lanes.
            let p = *da.type_at(tys[0]);
            let raw = r.c == ir::SIMD_LOAD_RAW || r.c == ir::SIMD_STORE_RAW;
            let mut pe = TYPE_NONE;
            if raw && (p.kind == TypeKind::TYPE_POINTER || p.kind == TypeKind::TYPE_REFERENCE) {
                pe = p.as_data.elem;
            } else if !raw && p.kind == TypeKind::TYPE_INSTANCE && tys[1] == Ast::builtin(BuiltinType::BT_USIZE) {
                let mut it = TyInstance {};
                if da.targs_of(tys[0], &mut it) && it.n != 0 {
                    pe = it.args[0];
                }
            }
            pe == v.as_data.arr.elem && (op.rule == ir::SR_LOAD || res.kind == TypeKind::TYPE_BUILTIN)
        },
        _ => true,
    };
    if !ok {
        return "simd-operand-types";
    }
    return "";
}

// Whether `t` is the mask of vector type `v`'s lanes.
const fn mask_of(da: &Ast, t: TypeId, v: &Ty) bool {
    return da.type_at(t).kind == TypeKind::TYPE_MASK && da.type_at(t).as_data.arr.len == v.as_data.arr.len;
}

// The operand rules of the rearranging, reducing and masked memory codes (`SR_INDEX` and up): `v`
// is the vector operand (`vec_types`), `res` the result. A symbolic lane count or width passes.
fn lane_rules(da: &Ast, b: &ir::CoreBody, r: &ir::Rvalue, tys: &[TypeId; 4], v: &Ty, res: &Ty) bool {
    let op = ir::simd_op(r.c);
    let vt = tys[(op.arity - 1) as usize];
    let vn = da.lanes(v);
    let t1 = *da.type_at(tys[1]);
    let usz = Ast::builtin(BuiltinType::BT_USIZE);
    let scalar = res.kind == TypeKind::TYPE_BUILTIN;
    switch op.rule {
        ir::SR_INDEX => {
            // Lane i of the index list, below the operands' lanes; IR_NONE only in a shared generic
            // lowering that re-lowers per instance.
            let rn = pick(res.kind == TypeKind::TYPE_SIMD, da.lanes(res), 0u64);
            if res.kind != TypeKind::TYPE_SIMD || res.as_data.arr.elem != v.as_data.arr.elem || r.b == 2 && tys[1] != tys[0] {
                return false;
            }
            if r.item.node == ir::IR_NONE {
                return b.has_lists;
            }
            if r.item.node as usize >= b.simd_aux.len() || b.simd_aux[r.item.node as usize] as u64 != rn && rn != 0 || r.item.node as u64 + 1 + (b.simd_aux[r.item.node as usize] as u64 + 3) / 4 > b.simd_aux.len() as u64 {
                return false;
            }
            for i in 0..b.simd_aux[r.item.node as usize] as u64 {
                if ir::aux_lane(b, r.item.node, i) as u64 >= vn * r.b as u64 && vn != 0 {
                    return false;
                }
            }
            return true;
        },
        ir::SR_RT_INDEX => {
            let two = r.c == ir::SIMD_SWIZZLE2_ZERO || r.c == ir::SIMD_SWIZZLE2_OOB;
            let mask = r.c == ir::SIMD_SWIZZLE_OOB || r.c == ir::SIMD_SWIZZLE2_OOB;
            let it = pick(two, *da.type_at(tys[2]), t1);
            let kind_ok = pick(
                mask,
                res.kind == TypeKind::TYPE_MASK,
                res.kind == TypeKind::TYPE_SIMD && res.as_data.arr.elem == v.as_data.arr.elem,
            );
            return kind_ok && (!two || tys[1] == tys[0]) && it.kind == TypeKind::TYPE_SIMD && lane_class(da, &it) != 1 && lane_class(
                da,
                &it,
            ) != 3 && res.as_data.arr.len == it.as_data.arr.len;
        },
        ir::SR_MASKED => {
            return mask_of(da, tys[0], v) && tys[1] == vt && r.target == vt;
        },
        ir::SR_REDUCE => {
            let want = if r.c == ir::SIMD_REDUCE_ADD_OVF || r.c == ir::SIMD_REDUCE_MUL_OVF {
                Ast::builtin(BuiltinType::BT_BOOL)
            } else if r.c >= ir::SIMD_ARG_MIN && r.c <= ir::SIMD_ARG_MAX_NUM {
                usz
            } else {
                v.as_data.arr.elem
            };
            return r.target == want;
        },
        ir::SR_WIDEN_HALF => {
            let rn = pick(res.kind == TypeKind::TYPE_SIMD, da.lanes(res), 0u64);
            let vb = lane_bits(da, v);
            let rb = pick(res.kind == TypeKind::TYPE_SIMD, lane_bits(da, res), 0u64);
            let k0 = lane_class(da, v);
            let kr = pick(res.kind == TypeKind::TYPE_SIMD, lane_class(da, res), 0u8);
            let open = vn == 0 || rn == 0 || vb == 0 || rb == 0 || k0 == 0 || kr == 0;
            return (op.arity == 1 || tys[1] == tys[0]) && res.kind == TypeKind::TYPE_SIMD && (open || rn * 2 == vn && rb == 2 * vb && k0 == kr && k0 != 3);
        },
        ir::SR_DOT4 => {
            let t0 = *da.type_at(tys[0]);
            let t2 = *da.type_at(tys[2]);
            let rn = pick(res.kind == TypeKind::TYPE_SIMD, da.lanes(res), 0u64);
            let b1 = lane_bits(da, v);
            let b2 = pick(t2.kind == TypeKind::TYPE_SIMD, lane_bits(da, &t2), 0u64);
            let open = vn == 0 || rn == 0 || b1 == 0 || b2 == 0;
            return t0.kind == TypeKind::TYPE_SIMD && t2.kind == TypeKind::TYPE_SIMD && res.kind == TypeKind::TYPE_SIMD && r.target == tys[0] && (open || rn * 4 == vn && b1 == 8 && b2 == 8 && da.lanes(
                &t2,
            ) == vn && lane_class(da, &t2) != 3);
        },
        ir::SR_DOT => {
            // A scalar of the lanes' kind, at least as wide.
            let k = lane_class(da, v);
            let fl = scalar && (res.builtin() == BuiltinType::BT_F32 || res.builtin() == BuiltinType::BT_F64);
            return tys[1] == vt && (!scalar && k == 0 || scalar && (k == 0 || k == 3 == fl && bt_lane_bits(
                res.builtin(),
            ) as u64 >= lane_bits(da, v)));
        },
        _ => {
            // The masked memory forms: the elements' place (a slice, a pointer or an array of pointers),
            // a start or index vector, the mask, then the vector.
            let p = *da.type_at(tys[0]);
            let raw = r.c >= ir::SIMD_GATHER_PTR;
            let gat = r.c == ir::SIMD_GATHER || r.c == ir::SIMD_SCATTER || r.c == ir::SIMD_GATHER_UNCHECKED;
            let mut pe = TYPE_NONE;
            if r.c == ir::SIMD_GATHER_PTR || r.c == ir::SIMD_SCATTER_PTR {
                if p.kind == TypeKind::TYPE_ARRAY && da.type_at(p.as_data.arr.elem).kind == TypeKind::TYPE_POINTER && (vn == 0 || p.as_data.arr.len as u64 == vn) {
                    pe = da.type_at(p.as_data.arr.elem).as_data.elem;
                }
            } else if raw && (p.kind == TypeKind::TYPE_POINTER || p.kind == TypeKind::TYPE_REFERENCE) {
                // A reference passed to the pointer parameter: the same address.
                pe = p.as_data.elem;
            } else if !raw && p.kind == TypeKind::TYPE_INSTANCE {
                let mut it = TyInstance {};
                if da.targs_of(tys[0], &mut it) && it.n != 0 {
                    pe = it.args[0];
                }
            }
            let ix = gat && t1.kind == TypeKind::TYPE_SIMD && t1.as_data.arr.len == v.as_data.arr.len && (lane_class(
                da,
                &t1,
            ) == 0 || lane_bits(da, &t1) >= 32 && lane_class(da, &t1) == 2) || !gat && (raw || tys[1] == usz);
            let m = r.c == ir::SIMD_LOAD_OR || mask_of(da, tys[(op.arity - 2) as usize], v);
            let out = if op.rule == ir::SR_MLOAD {
                r.target == vt
            } else if r.c == ir::SIMD_COMPRESS_STORE {
                r.target == usz
            } else {
                scalar
            };
            return pe == v.as_data.arr.elem && ix && m && out;
        },
    }
}

/// First violated rule as a static string, or "" when the body verifies.
/// Check index ranges on unsealed `CoreTables` (enforced by `CoreArena::seal` for `CoreBody`).
pub(package) const fn verify_tables(t: &ir::CoreTables) str<'static> {
    for i in 0..t.places.len() {
        let p = t.places[i];
        if p.base as usize >= t.locals.len() {
            return "place-base-out-of-range";
        }
        if p.proj_len != 0 && (p.proj_start + p.proj_len) as usize > t.projections.len() {
            return "place-proj-out-of-range";
        }
    }
    for i in 0..t.projections.len() {
        let pj = t.projections[i];
        if pj.kind == ir::PJ_INDEX_OP && pj.data as usize >= t.operands.len() {
            return "proj-index-operand";
        }
    }
    for i in 0..t.operands.len() {
        let o = t.operands[i];
        if o.kind > ir::OP_CONST {
            return "operand-kind";
        }
        if o.kind == ir::OP_COPY || o.kind == ir::OP_MOVE {
            if o.data as usize >= t.places.len() {
                return "operand-place-out-of-range";
            }
        } else if o.data as usize >= t.constants.len() {
            return "operand-const-out-of-range";
        }
    }
    for i in 0..t.rvalues.len() {
        let r = t.rvalues[i];
        if r.kind == ir::RV_USE || r.kind == ir::RV_UNARY || r.kind == ir::RV_CAST || r.kind == ir::RV_DYN {
            if r.a as usize >= t.operands.len() {
                return "rvalue-operand-out-of-range";
            }
        } else if r.kind == ir::RV_BINARY || r.kind == ir::RV_REPEAT {
            if r.a as usize >= t.operands.len() || r.b as usize >= t.operands.len() {
                return "rvalue-operand-out-of-range";
            }
        } else if r.kind == ir::RV_REF || r.kind == ir::RV_ADDR || r.kind == ir::RV_LEN || r.kind == ir::RV_DISCRIMINANT {
            if r.a as usize >= t.places.len() {
                return "rvalue-place-out-of-range";
            }
        } else if r.kind == ir::RV_INTRINSIC && ir::is_check(r.c) {
            let want = ir::check_arity(r.c);
            if r.b != want {
                return "check-operand-count";
            }
            if r.a as usize + want as usize > t.oper_pool.len() {
                return "check-operand-out-of-range";
            }
            for k in 0..want {
                if t.oper_pool[(r.a + k) as usize] as usize >= t.operands.len() {
                    return "check-operand-out-of-range";
                }
            }
        } else if r.kind == ir::RV_AGGREGATE || r.kind == ir::RV_CLOSURE || r.kind == ir::RV_INTRINSIC && !ir::type_payload(
            r.c,
        ) {
            if r.b != 0 && (r.a + r.b) as usize > t.oper_pool.len() {
                return "rvalue-range-out-of-range";
            }
            for k in 0..r.b {
                let oi = t.oper_pool[(r.a + k) as usize];
                if oi != ir::IR_NONE && oi as usize >= t.operands.len() || oi == ir::IR_NONE && r.kind != ir::RV_AGGREGATE {
                    return "rvalue-pool-operand";
                }
            }
        }
    }
    for i in 0..t.statements.len() {
        let s = t.statements[i];
        if s.kind > ir::ST_STORAGE_DEAD {
            return "stmt-kind";
        }
        if s.kind == ir::ST_ASSIGN {
            if s.place as usize >= t.places.len() {
                return "stmt-place-out-of-range";
            }
            if s.rvalue as usize >= t.rvalues.len() {
                return "stmt-rvalue-out-of-range";
            }
        } else if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
            if s.a as usize >= t.locals.len() {
                return "storage-local-out-of-range";
            }
        }
    }
    for i in 0..t.blocks.len() {
        let blk = t.blocks[i];
        if blk.stmt_len != 0 && (blk.stmt_start + blk.stmt_len) as usize > t.statements.len() {
            return "block-stmts-out-of-range";
        }
        let tm = &blk.term;
        if tm.kind == ir::TM_GOTO || tm.kind == ir::TM_DROP || tm.kind == ir::TM_ASSERT {
            if tm.t0 as usize >= t.blocks.len() {
                return "successor-out-of-range";
            }
            if tm.kind == ir::TM_DROP && tm.a as usize >= t.places.len() {
                return "drop-place-out-of-range";
            }
            if tm.kind == ir::TM_ASSERT && tm.a as usize >= t.operands.len() {
                return "assert-operand";
            }
        } else if tm.kind == ir::TM_SWITCH {
            if tm.a as usize >= t.operands.len() {
                return "switch-operand";
            }
            if tm.t0 as usize >= t.blocks.len() {
                return "switch-otherwise";
            }
            if tm.sw_len != 0 && (tm.sw_start + tm.sw_len) as usize > t.switch_pool.len() {
                return "switch-range-out-of-range";
            }
            for k in 0..tm.sw_len {
                let pair = t.switch_pool[(tm.sw_start + k) as usize];
                if (pair & 0xFFFFFFFFu64) as usize >= t.blocks.len() {
                    return "switch-target";
                }
            }
        } else if tm.kind == ir::TM_CALL {
            if tm.t0 as usize >= t.blocks.len() {
                return "call-successor";
            }
            if tm.a != ir::IR_NONE && tm.a as usize >= t.operands.len() {
                return "call-callee-operand";
            }
            if tm.args_len != 0 && (tm.args_start + tm.args_len) as usize > t.oper_pool.len() {
                return "call-args-out-of-range";
            }
            for k in 0..tm.args_len {
                if t.oper_pool[(tm.args_start + k) as usize] as usize >= t.operands.len() {
                    return "call-arg-operand";
                }
            }
            if tm.dests_len != 0 && (tm.dests_start + tm.dests_len) as usize > t.dest_pool.len() {
                return "call-dests-out-of-range";
            }
            for k in 0..tm.dests_len {
                if t.dest_pool[(tm.dests_start + k) as usize] as usize >= t.places.len() {
                    return "call-dest-place";
                }
            }
        }
    }
    return "";
}

pub(package) fn verify(b: &ir::CoreBody, type_bound: usize, pkg: *const loader::Package) str<'static> {
    if b.blocks_len() == 0 {
        return "no-blocks";
    }
    if b.entry as usize >= b.blocks_len() {
        return "entry-out-of-range";
    }
    for i in 0..b.locals_len() {
        if b.local(i as u32).ty as usize >= type_bound {
            return "local-type-out-of-range";
        }
    }
    for i in 0..b.places_len() {
        let p = b.place(i as u32);
        if p.base as usize >= b.locals_len() {
            return "place-base-out-of-range";
        }
        if p.proj_len != 0 && (p.proj_start + p.proj_len) as usize > b.projs_len() {
            return "place-proj-out-of-range";
        }
    }
    for i in 0..b.projs_len() {
        let pj = b.proj(i as u32);
        if pj.kind == ir::PJ_INDEX_OP && pj.data as usize >= b.operands_len() {
            return "proj-index-operand";
        }
        if pj.ty as usize >= type_bound {
            return "proj-type-out-of-range";
        }
    }
    for i in 0..b.operands_len() {
        let o = b.operand(i as u32);
        if o.kind > ir::OP_CONST {
            return "operand-kind";
        }
        if o.kind == ir::OP_COPY || o.kind == ir::OP_MOVE {
            if o.data as usize >= b.places_len() {
                return "operand-place-out-of-range";
            }
        } else if o.data as usize >= b.consts_len() {
            return "operand-const-out-of-range";
        }
        if o.ty as usize >= type_bound {
            return "operand-type-out-of-range";
        }
    }
    for i in 0..b.rvalues_len() {
        let r = b.rvalue(i as u32);
        if r.kind == ir::RV_USE || r.kind == ir::RV_UNARY || r.kind == ir::RV_CAST || r.kind == ir::RV_DYN {
            if r.a as usize >= b.operands_len() {
                return "rvalue-operand-out-of-range";
            }
            if r.kind == ir::RV_CAST && r.b > ir::CAST_UNCHECKED {
                return "cast-kind";
            }
            if r.kind == ir::RV_DYN && r.b as usize >= type_bound {
                return "rvalue-type-out-of-range";
            }
        } else if r.kind == ir::RV_BINARY || r.kind == ir::RV_REPEAT {
            if r.a as usize >= b.operands_len() || r.b as usize >= b.operands_len() {
                return "rvalue-operand-out-of-range";
            }
        } else if r.kind == ir::RV_REF || r.kind == ir::RV_ADDR || r.kind == ir::RV_LEN || r.kind == ir::RV_DISCRIMINANT {
            if r.a as usize >= b.places_len() {
                return "rvalue-place-out-of-range";
            }
        } else if r.kind == ir::RV_INTRINSIC && ir::is_check(r.c) {
            let want = ir::check_arity(r.c);
            if r.b != want {
                return "check-operand-count";
            }
            if r.a as usize + want as usize > b.oper_pool_len() {
                return "check-operand-out-of-range";
            }
            for k in 0..want {
                if b.oper_arg((r.a + k) as usize) as usize >= b.operands_len() {
                    return "check-operand-out-of-range";
                }
            }
        } else if r.kind == ir::RV_INTRINSIC && ir::type_payload(r.c) {
            // `b` carries the measured/described TypeId, not an operand count
            if r.b as usize >= type_bound {
                return "intrinsic-type-out-of-range";
            }
        } else if r.kind == ir::RV_SLICE {
            if r.a as usize >= b.places_len() {
                return "slice-place-out-of-range";
            }
            if r.b != ir::IR_NONE && r.b as usize >= b.operands_len() {
                return "slice-start-out-of-range";
            }
            if r.item.node != ir::IR_NONE && r.item.node as usize >= b.operands_len() {
                return "slice-end-out-of-range";
            }
        } else if r.kind == ir::RV_SIMD {
            if r.c as usize >= ir::SIMD_CODES || r.b != ir::simd_op(r.c).arity as u32 {
                return "simd-code-or-arity";
            }
            for k in 0..r.b {
                if (r.a + k) as usize >= b.oper_pool_len() || b.oper_arg((r.a + k) as usize) as usize >= b.operands_len() {
                    return "rvalue-range-out-of-range";
                }
            }
        } else if r.kind == ir::RV_AGGREGATE || r.kind == ir::RV_CLOSURE || r.kind == ir::RV_INTRINSIC {
            if r.b != 0 && (r.a + r.b) as usize > b.oper_pool_len() {
                return "rvalue-range-out-of-range";
            }
            for k in 0..r.b {
                let oi = b.oper_arg((r.a + k) as usize);
                if oi != ir::IR_NONE && oi as usize >= b.operands_len() || oi == ir::IR_NONE && r.kind != ir::RV_AGGREGATE {
                    return "rvalue-pool-operand";
                }
            }
        } else if r.kind > ir::RV_SIMD {
            return "rvalue-kind";
        }
        if r.target as usize >= type_bound {
            return "rvalue-type-out-of-range";
        }
    }
    for i in 0..b.stmts_len() {
        let s = b.stmt(i as u32);
        if s.kind > ir::ST_STORAGE_DEAD {
            return "stmt-kind";
        }
        if s.kind == ir::ST_ASSIGN {
            if s.place as usize >= b.places_len() {
                return "stmt-place-out-of-range";
            }
            if s.rvalue as usize >= b.rvalues_len() {
                return "stmt-rvalue-out-of-range";
            }
        }
        if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
            if s.a as usize >= b.locals_len() {
                return "storage-local-out-of-range";
            }
        }
    }
    // Blocks: sealed, statement runs in range, successors exist, calls resolved.
    for i in 0..b.blocks_len() {
        let blk = b.block(i as u32);
        if !blk.sealed {
            return "unsealed-block";
        }
        if (blk.stmt_start + blk.stmt_len) as usize > b.stmts_len() {
            return "block-stmts-out-of-range";
        }
        let t = &blk.term;
        if t.intr != ir::CI_NONE && t.kind != ir::TM_CALL {
            return "intrinsic-not-call";
        }
        if t.proved != ir::CP_NONE && t.kind != ir::TM_CALL && !(t.kind == ir::TM_ASSERT && t.proved == ir::CP_ASSUME) && !(t.kind == ir::TM_SWITCH && t.proved == ir::CP_SW_COVERED) {
            return "proved-not-call";
        }
        if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP || t.kind == ir::TM_ASSERT {
            if t.t0 as usize >= b.blocks_len() {
                return "successor-out-of-range";
            }
            if t.kind == ir::TM_DROP && t.a as usize >= b.places_len() {
                return "drop-place-out-of-range";
            }
            if t.kind == ir::TM_ASSERT && t.a as usize >= b.operands_len() {
                return "assert-operand";
            }
        } else if t.kind == ir::TM_SWITCH {
            if t.a as usize >= b.operands_len() {
                return "switch-operand";
            }
            if t.t0 as usize >= b.blocks_len() {
                return "switch-otherwise";
            }
            if t.sw_len != 0 && (t.sw_start + t.sw_len) as usize > b.switch_pool_len() {
                return "switch-range-out-of-range";
            }
            for k in 0..t.sw_len {
                let pair = b.switch_pair((t.sw_start + k) as usize);
                if (pair & 0xFFFFFFFFu64) as usize >= b.blocks_len() {
                    return "switch-target";
                }
            }
        } else if t.kind == ir::TM_CALL {
            if t.t0 as usize >= b.blocks_len() {
                return "call-successor";
            }
            if t.callee.node == NODE_NONE && t.a == ir::IR_NONE {
                return "call-unresolved";
            }
            if t.a != ir::IR_NONE && t.a as usize >= b.operands_len() {
                return "call-callee-operand";
            }
            if t.args_len != 0 && (t.args_start + t.args_len) as usize > b.oper_pool_len() {
                return "call-args-out-of-range";
            }
            for k in 0..t.args_len {
                if b.oper_arg((t.args_start + k) as usize) as usize >= b.operands_len() {
                    return "call-arg-operand";
                }
            }
            if t.dests_len != 0 && (t.dests_start + t.dests_len) as usize > b.dest_pool_len() {
                return "call-dests-out-of-range";
            }
            for k in 0..t.dests_len {
                if b.dest_arg((t.dests_start + k) as usize) as usize >= b.places_len() {
                    return "call-dest-place";
                }
            }
            // A verified intrinsic names a resolved extern with the kind's arity.
            if t.intr != ir::CI_NONE && t.callee.node == NODE_NONE {
                return "intrinsic-unresolved";
            }
            if t.intr != ir::CI_NONE && (t.intr > ir::CI_FENCE || ir::ci_arity(t.intr) != t.args_len) {
                return "intrinsic-arity";
            }
        } else if t.kind != ir::TM_RETURN && t.kind != ir::TM_UNREACHABLE {
            return "terminator-kind";
        }
    }
    // Return-slot layout: locals [0, returns) are LS_RET.
    for i in 0..b.returns {
        if i as usize >= b.locals_len() || b.local(i).storage != ir::LS_RET {
            return "return-slot-layout";
        }
    }
    // Def-chain rules: a safe indexed projection addresses through an element-check
    // result, and a safe RV_SLICE takes its exclusive end from a range-check result. Marks: 0 =
    // untouched, 1 = element-check temp, 2 = range-check temp, 3 = anything else (poisoned), 4 = a vector
    // access's group-check temp.
    if pkg != null {
        let pk = unsafe &*pkg;
        let da = pk.module_ast_const(b.module);
        let sv = safe_views(pk);
        let mut marks = Vector::<u8>::new();
        marks.resize_default(b.locals_len());
        // Only the blocks' live runs are the body: a rewrite that re-copies runs (drop
        // elaboration's flag materialization) leaves dead entries behind in the pool.
        for bi in 0..b.blocks_len() {
            let blk = b.block(bi as u32);
            for si in 0..blk.stmt_len {
                let s = b.stmt(blk.stmt_start + si);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let p0 = b.place(s.place);
                if p0.proj_len != 0 {
                    marks.set(p0.base as usize, 3);
                    continue;
                }
                let r = b.rvalue(s.rvalue);
                let mut m: u8 = 3;
                if r.kind == ir::RV_INTRINSIC && (r.c == ir::IN_BOUNDS_GROUP || r.c == ir::IN_BOUNDS_GROUP_PROVEN) && r.item.node == ir::CHECK_VEC {
                    m = 4;
                } else if r.kind == ir::RV_INTRINSIC && (r.c == ir::IN_BOUNDS || r.c == ir::IN_BOUNDS_PROVEN || r.c == ir::IN_BOUNDS_GROUP || r.c == ir::IN_BOUNDS_GROUP_PROVEN) {
                    m = 1;
                } else if r.kind == ir::RV_INTRINSIC && (r.c == ir::IN_RANGE_BOUNDS || r.c == ir::IN_RANGE_BOUNDS_PROVEN) {
                    m = 2;
                }
                if marks[p0.base as usize] == 0 {
                    marks.set(p0.base as usize, m);
                } else {
                    marks.set(p0.base as usize, 3);
                }
            }
        }
        for i in 0..b.blocks_len() {
            let t = &b.block(i as u32).term;
            if t.kind == ir::TM_CALL {
                for k in 0..t.dests_len {
                    let dp = b.place(b.dest_arg((t.dests_start + k) as usize));
                    marks.set(dp.base as usize, 3);
                }
            }
        }
        let mut fail: str<'static> = "";
        for i in 0..b.places_len() {
            let p = b.place(i as u32);
            let mut cur = b.local(p.base).ty;
            for j in 0..p.proj_len {
                let pj = b.proj(p.proj_start + j);
                let lanes = cur != TYPE_NONE && da.type_at(peel_refs(da, cur)).kind == TypeKind::TYPE_SIMD;
                if pj.kind == ir::PJ_INDEX_OP && (lanes || is_checked_view(da, &sv, cur)) && op_mark(b, &marks, pj.data) != 1 {
                    fail = "index-not-checked";
                }
                cur = pj.ty;
            }
        }
        for i in 0..b.rvalues_len() {
            let r = b.rvalue(i as u32);
            if r.kind == ir::RV_CAST && (r.b == ir::CAST_SIMD_ARRAY || r.b == ir::CAST_MASK_BITS) {
                // A vector and its array, a mask and `u64`: either way round.
                let s0 = *da.type_at(b.operand(r.a).ty);
                let t0 = *da.type_at(r.target);
                let v = pick(s0.is_vec(), s0, t0);
                let o = pick(s0.is_vec(), t0, s0);
                let ok = if r.b == ir::CAST_SIMD_ARRAY {
                    v.kind == TypeKind::TYPE_SIMD && o.kind == TypeKind::TYPE_ARRAY && o.as_data.arr.elem == v.as_data.arr.elem
                } else {
                    v.kind == TypeKind::TYPE_MASK && o.kind == TypeKind::TYPE_BUILTIN && o.builtin() == BuiltinType::BT_U64
                };
                if !ok {
                    fail = "cast-types";
                }
            }
            let vt = vec_types(da, b, &r);
            if vt.len() != 0 {
                fail = vt;
            }
            if r.kind == ir::RV_SIMD && (r.c == ir::SIMD_LOAD || r.c == ir::SIMD_STORE) && op_mark(
                b,
                &marks,
                b.oper_arg((r.a + 1) as usize),
            ) != 4 {
                fail = "vector-access-not-checked";
            }
            if r.kind != ir::RV_SLICE {
                continue;
            }
            if !is_sliceable(da, &sv, b.place(r.a).ty) {
                continue;
            }
            if r.item.node == ir::IR_NONE || op_mark(b, &marks, r.item.node) != 2 {
                fail = "slice-end-not-validated";
            }
        }
        if fail.len() != 0 {
            return fail;
        }
    }
    return "";
}
