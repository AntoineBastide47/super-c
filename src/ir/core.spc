// Core IR: the typed, control-flow, non-SSA executable form every body lowers
// to. One CoreBody per function, method, closure, or constant initializer. Storage is dense
// append-only vectors of u32-indexed records -- no per-node heap allocation, no pointers into other
// stages. Types are the owning module's TypeIds; syntax is referenced only through spans and the
// optional origin NodeId kept for diagnostic compatibility.
import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;

pub(package) type BlockId = u32;
pub(package) type LocalId = u32;
pub(package) type StmtId = u32;
pub(package) type PlaceId = u32;
pub(package) type OperandId = u32;
pub(package) type RvalueId = u32;
pub(package) type ProjId = u32;
pub(package) type ConstId = u32;
pub(package) const IR_NONE: u32 = 0xFFFFFFFF;

/// Local storage classes (LocalDecl.storage).
pub(package) const LS_ARG: u8 = 0;
pub(package) const LS_RET: u8 = 1;
pub(package) const LS_USER: u8 = 2;
pub(package) const LS_TEMP: u8 = 3;
pub(package) const LS_STATIC_REF: u8 = 4; // a reference to an item (global/static); base of item places
/// An inlined callee's declared local (its arg or user binding, decl cleared by the splice):
/// drop elaboration schedules its storage-death drops exactly as the callee's own would have.
pub(package) const LS_INL: u8 = 5;

/// The declaration a user local binds (`LocalDecl.dkind`): what the emitter reads of it after
/// the body syntax is released.
pub(package) const LK_NONE: u8 = 0;
pub(package) const LK_LET: u8 = 1;
pub(package) const LK_FOR: u8 = 3; // `for` / `inline for` binding
pub(package) const LK_PATTERN: u8 = 4;
pub(package) const LK_GHOST: u8 = 5; // a `ghost let` binding: only ghost code writes it

// The `@derive(Copy)` tags of this file restate the derivation for the bootstrap compiler, which checks a
// `Copy` bound against written conformances only.
/// One local slot: argument, return slot, user variable, or compiler temporary.
@derive(Copy)
pub(package) struct LocalDecl {
    pub(package) ty: TypeId,
    pub(package) storage: u8,
    pub(package) is_mutable: bool,
    pub(package) dkind: u8, // an LK_* kind
    pub(package) span: tok::Span,
    pub(package) decl: NodeId, // binding decl node for user locals (diagnostic compatibility); NODE_NONE else
    // The binding's name text as (offset from `span.start`, length); 0/0 for a temporary. Packed
    // so the record stays at 32 bytes (the analyses copy it by value).
    pub(package) name_off: u16,
    pub(package) name_len: u16,
    pub(package) item: DefId, // LS_STATIC_REF: the item this local names; {0, NODE_NONE} else
}

extend LocalDecl {
    /// A mutable nameless local of `storage` class with no binding decl and no item.
    pub(package) const fn anon(ty: TypeId, storage: u8, span: tok::Span) LocalDecl {
        return LocalDecl {
            ty: ty,
            storage: storage,
            is_mutable: true,
            dkind: LK_NONE,
            span: span,
            decl: NODE_NONE,
            name_off: 0,
            name_len: 0,
            item: DefId { module: 0, node: NODE_NONE },
        };
    }

    /// The binding's name text span (empty for a temporary).
    pub(package) const fn name(self: &Self) tok::Span {
        return tok::Span {
            start: self.span.start + self.name_off as u32,
            end: self.span.start + self.name_off as u32 + self.name_len as u32,
        };
    }
}

/// One inline-assembly statement's text (see IN_ASM): the template and, in `CoreBody.asm_spans`
/// from `cons`, the output constraints, the input constraints, then the clobbers.
@derive(Copy)
pub(package) struct AsmRec {
    pub(package) template: tok::Span, // empty = none
    pub(package) cons: u32,
    pub(package) nout: u32,
    pub(package) nin: u32,
    pub(package) nclob: u32,
}

/// Place projections (applied left to right from the base local).
pub(package) const PJ_DEREF: u8 = 0;
pub(package) const PJ_FIELD: u8 = 1; // sub = field decl NodeId (data then IR_NONE or the index); positional: data = index
pub(package) const PJ_INDEX_CONST: u8 = 2; // data = constant index
pub(package) const PJ_UNION_FIELD: u32 = 0xFFFFFFFE; // PJ_FIELD data marker: union member (fields alias)
pub(package) const PJ_INDEX_OP: u8 = 3; // data = OperandId of the dynamic index
pub(package) const PJ_DOWNCAST: u8 = 4; // data = variant index, sub = variant decl NodeId

@derive(Copy)
pub(package) struct Projection {
    pub(package) kind: u8,
    pub(package) data: u32,
    pub(package) sub: u32,
    pub(package) ty: TypeId, // the type AFTER this projection applies
}

/// Do field projections `x` and `y` of one struct name different members? Named members compare by
/// declaration (`data` may or may not carry the index), positional members by index; a named and a
/// positional projection prove nothing. Union members (`PJ_UNION_FIELD`) share storage: test them
/// first, as everything below one union member overlaps everything below another.
pub(package) const fn fields_differ(x: &Projection, y: &Projection) bool {
    if x.sub != NODE_NONE || y.sub != NODE_NONE {
        return x.sub != NODE_NONE && y.sub != NODE_NONE && x.sub != y.sub;
    }
    return x.data != IR_NONE && y.data != IR_NONE && x.data != y.data;
}

/// The `data` of field projection `pj` with a named member's index dropped, so one member has one
/// identity whichever form names it.
pub(package) const fn field_data(pj: &Projection) u32 {
    if pj.sub != NODE_NONE && pj.data != PJ_UNION_FIELD {
        return IR_NONE;
    }
    return pj.data;
}

/// A place: base local plus a projection range (into CoreBody.projections).
@derive(Copy)
pub(package) struct Place {
    pub(package) base: LocalId,
    pub(package) proj_start: u32,
    pub(package) proj_len: u32,
    pub(package) ty: TypeId, // the final projected type
}

/// Operand kinds.
pub(package) const OP_COPY: u8 = 0; // data = PlaceId
pub(package) const OP_MOVE: u8 = 1; // data = PlaceId
pub(package) const OP_CONST: u8 = 2; // data = ConstId

@derive(Copy)
pub(package) struct Operand {
    pub(package) kind: u8,
    pub(package) data: u32,
    pub(package) ty: TypeId,
}

/// Constant kinds.
pub(package) const CK_INT: u8 = 0; // val = bits (sign per ty)
pub(package) const CK_FLOAT: u8 = 1; // raw span keeps the exact literal spelling
pub(package) const CK_BOOL: u8 = 2; // val = 0/1
pub(package) const CK_STR: u8 = 3; // raw span = content
pub(package) const CK_UNIT: u8 = 4; // no value (void/empty)
pub(package) const CK_ITEM: u8 = 5; // item = resolved fn/const DefId; val = bound generic arguments (targ_val)
pub(package) const CK_WIDE: u8 = 6; // val = wide-literal record index in the module Ast
/// A folded `const fn` call's float: val = its IEEE bits (an `f32`'s in the low 32).
pub(package) const CK_FBITS: u8 = 7;
/// A folded `const fn` call's `str`: val = start << 32 | length of its bytes in CoreBody.bytes.
pub(package) const CK_BYTES: u8 = 8;

@derive(Copy)
pub(package) struct Constant {
    pub(package) kind: u8,
    pub(package) ty: TypeId,
    pub(package) val: i64,
    pub(package) raw: tok::Span,
    pub(package) item: DefId,
}
static_assert(sizeof(Constant) == 32, "Constant stays 32 bytes: CK_ITEM keeps its generic arguments in val");

/// A CK_ITEM `val`: `len` bound generic arguments from `start` in CoreBody.targ_pool.
pub(package) const fn targ_val(start: u32, len: u32) i64 {
    return len as i64 << 32 | start as i64;
}

extend Constant {
    /// CK_ITEM: the first bound generic argument in CoreBody.targ_pool.
    pub(package) const fn targ_start(self: &Self) u32 {
        return self.val as u32;
    }

    /// CK_ITEM: the number of bound generic arguments.
    pub(package) const fn targ_len(self: &Self) u32 {
        return (self.val >> 32) as u32;
    }

    /// CK_INT: the exact integer behind the spelling in `src`, the source its span indexes: decimal,
    /// hex, binary, octal, underscores, width suffixes, character literals with escapes, and `null`
    /// (0). A lowered literal's `val` holds the same value. False past u64::MAX or for a malformed
    /// character literal.
    pub(package) const fn int_value(self: &Self, src: str, out: &mut i64) bool {
        let sp = self.raw;
        if sp.end <= sp.start || sp.end as usize > src.len() {
            *out = self.val;
            return true;
        }
        let s = src.slice(sp.start as usize, sp.end as usize);
        let n = s.len();
        let b0 = s.byte_at(0);
        if b0 == 39 {
            // 'c' with escapes -- but ONLY a real character literal (a synthesized constant may
            // carry a diagnostic span that happens to start at a label's quote)
            if n < 3 || s.byte_at(n - 1) != 39 {
                *out = self.val;
                return true;
            }
            let v = tok::char_literal_value(src, sp);
            if v.is_none() {
                return false;
            }
            *out = v.unwrap();
            return true;
        }
        if !(b0 >= 48 && b0 <= 57) {
            // `null` and every other non-numeric spelling lower with the value the record carries
            *out = self.val;
            return true;
        }
        let mut base: u64 = 10;
        let mut i: usize = 0;
        if n > 2 && b0 == 48 {
            let b1 = s.byte_at(1);
            if b1 == 120 || b1 == 88 {
                base = 16;
                i = 2;
            } else if b1 == 98 || b1 == 66 {
                base = 2;
                i = 2;
            } else if b1 == 111 || b1 == 79 {
                base = 8;
                i = 2;
            }
        }
        let mut v: u64 = 0;
        let mut any = false;
        while i < n {
            let ch = s.byte_at(i);
            if ch == 95 {
                i += 1;
                continue;
            }
            let mut d: i64 = -1;
            if base == 16 {
                d = hex_digit(ch);
            } else if ch >= 48 && ch as u64 < 48 + base {
                d = ch - 48;
            }
            if d < 0 {
                break; // suffix
            }
            if v > (0xFFFFFFFFFFFFFFFFu64 - d as u64) / base {
                // Past u64::MAX. The checker reports the literal ("integer literal is too large to fit in a
                // 64-bit integer"), but a constant initializer that holds it still reaches the evaluator.
                return false;
            }
            v = v * base + d as u64;
            any = true;
            i += 1;
        }
        if !any {
            return false;
        }
        // the tail must be a width suffix (identifier characters only): anything else means the
        // span is a synthesized diagnostic span, not this constant's spelling -- trust `val`
        while i < n {
            let ch2 = s.byte_at(i);
            let idc = ch2 == 95 || ch2 >= 48 && ch2 <= 57 || ch2 >= 97 && ch2 <= 122 || ch2 >= 65 && ch2 <= 90;
            if !idc {
                *out = self.val;
                return true;
            }
            i += 1;
        }
        *out = v as i64;
        return true;
    }
}

/// Rvalue kinds.
pub(package) const RV_USE: u8 = 0; // a = OperandId; b = 1 (shared) or 2 (mutable) for an array's slice view, which borrows the array
// Borrowck replay tape events (recorded by the Lowerer at the walk's AST sites; consumed by
// bc_replay): entry = kind << 56 | aux << 32 | node. Synthetic/desugared lowering never records.
pub(package) const TP_SCOPE_PUSH: u8 = 1;
pub(package) const TP_SCOPE_POP: u8 = 2;
pub(package) const TP_NLL: u8 = 3; // node = block, aux = statement index
pub(package) const TP_MARK_PUSH: u8 = 4;
pub(package) const TP_MARK_POP: u8 = 5;
pub(package) const TP_LET: u8 = 6;
pub(package) const TP_LET_TUPLE: u8 = 7;
pub(package) const TP_ASSIGN_PRE: u8 = 8;
pub(package) const TP_ASSIGN_POST: u8 = 9;
pub(package) const TP_RET_VAL: u8 = 10; // node = value expr, aux = index
pub(package) const TP_RET_POST: u8 = 11;
pub(package) const TP_CALL_MARK: u8 = 12;
pub(package) const TP_CALL: u8 = 13; // aux 1 = dyn free receiver
pub(package) const TP_REF: u8 = 14;
pub(package) const TP_CAST_ERASE: u8 = 15; // node = cast expression operand
pub(package) const TP_SLICE: u8 = 16;
pub(package) const TP_CLOSURE: u8 = 17;
pub(package) const TP_FLOW_SAVE: u8 = 19;
pub(package) const TP_FLOW_ELSE: u8 = 20;
pub(package) const TP_FLOW_JOIN: u8 = 21;
pub(package) const TP_LOOP_PUSH: u8 = 22; // aux 1 = for loop
pub(package) const TP_LOOP_POP: u8 = 23;
pub(package) const TP_BODY_START: u8 = 24; // aux 1 = always runs; for-loops also record the binding depth
pub(package) const TP_BODY_END: u8 = 25;
pub(package) const TP_MATCH_PRE: u8 = 26; // aux 1 = value position
pub(package) const TP_ARM: u8 = 27; // node = arm, aux = arm index
pub(package) const TP_ARM_END: u8 = 28;
pub(package) const TP_MATCH_POST: u8 = 29;
/// An argument a FOLDED call consumed: no IR op survives for the analysis, so the replay marks
/// the move directly with the const-move category loud (the one flow check a fold erases).
pub(package) const TP_CONST_MOVE: u8 = 30;

pub(package) const RV_REF: u8 = 1; // &place; a = PlaceId, b = 1 when mutable
pub(package) const RV_ADDR: u8 = 2; // raw address of place; a = PlaceId, b = 1 when *mut
pub(package) const RV_UNARY: u8 = 3; // a = OperandId, b = token op
pub(package) const RV_BINARY: u8 = 4; // a/b = OperandIds, c = token op
pub(package) const RV_CAST: u8 = 5; // a = OperandId, b = CastKind, target = ty
pub(package) const RV_AGGREGATE: u8 = 6; // a = operand range start, b = len, c = AggKind, item = decl/variant
pub(package) const RV_REPEAT: u8 = 7; // a = element OperandId, b = count OperandId
pub(package) const RV_LEN: u8 = 8; // a = PlaceId
pub(package) const RV_DISCRIMINANT: u8 = 9; // a = PlaceId
pub(package) const RV_DYN: u8 = 10; // dynamic-interface construction; a = OperandId, b = alloc TypeId
pub(package) const RV_CLOSURE: u8 = 11; // a = capture operand range start, b = len, item = closure body owner
pub(package) const RV_INTRINSIC: u8 = 12; // a = operand range start, b = len (IN_SIZEOF/IN_ALIGNOF: the measured TypeId), c = IntrinsicKind
/// Structural view slicing `base[lo..hi]`: a = the container PLACE, b = start OperandId (IR_NONE =
/// from 0), item.node = end OperandId (IR_NONE = to the container's length), c bit0 = inclusive.
/// Kept structural so end-openness survives (a materialized Range value cannot express it).
pub(package) const RV_SLICE: u8 = 13;
/// A named vector operation: a = operand range start, b = len, c = SIMD_* code, target = result
/// type, item.node = the start of its index list in `simd_aux` (SIMD_SWIZZLE, SIMD_SHUFFLE) or IR_NONE.
/// Lane-wise operators and casts stay RV_BINARY, RV_UNARY and RV_CAST over vector types.
pub(package) const RV_SIMD: u8 = 14;

/// The live edge of switch block `x` of `b` when it switches on a literal: the index of the case it
/// takes (`sw_len` for the default edge), IR_NONE otherwise. Every pass that walks the control flow
/// skips the dead edges.
pub(package) const fn const_switch_edge(b: &CoreBody, x: u32) u32
    panics if x as int >= b.blocks_n()
{
    let t = b.block(x).term;
    if t.kind != TM_SWITCH {
        return IR_NONE;
    }
    let op = b.operand(t.a);
    if op.kind != OP_CONST {
        return IR_NONE;
    }
    let c = b.constant(op.data);
    if c.kind != CK_INT && c.kind != CK_BOOL {
        return IR_NONE;
    }
    let nsw = b.switch_pool_len();
    if t.sw_len == 0 {
        return 0;
    }
    assert t.sw_start as int + t.sw_len as int <= nsw as int by {};
    for k in 0..t.sw_len {
        if (b.switch_pair(t.sw_start as usize + k as usize) >> 32) as u32 == c.val as u32 {
            return k;
        }
    }
    return t.sw_len;
}

/// True for the rvalue kinds whose operands are the range `a`, `b` long, in `oper_pool`.
pub(package) const fn has_op_range(rv: &Rvalue) bool {
    return rv.kind == RV_AGGREGATE || rv.kind == RV_CLOSURE || rv.kind == RV_SIMD || rv.kind == RV_INTRINSIC && !type_payload(
        rv.c,
    );
}

/// RV_SIMD operation codes (`Rvalue.c`), indexes of SIMD_OPS. Append-only. One code per lane rule:
/// the element kind selects the scalar rule, as for RV_BINARY (`MIN` is IEEE minimumNumber on float
/// lanes, `ABS` clears the sign bit of a float lane).
pub(package) const SIMD_IOTA: u8 = 0;
pub(package) const SIMD_CMP_EQ: u8 = 1;
pub(package) const SIMD_CMP_NE: u8 = 2;
pub(package) const SIMD_CMP_LT: u8 = 3;
pub(package) const SIMD_CMP_LE: u8 = 4;
pub(package) const SIMD_CMP_GT: u8 = 5;
pub(package) const SIMD_CMP_GE: u8 = 6;
pub(package) const SIMD_CHOOSE: u8 = 7;
pub(package) const SIMD_WRAP_ADD: u8 = 8;
pub(package) const SIMD_WRAP_SUB: u8 = 9;
pub(package) const SIMD_WRAP_MUL: u8 = 10;
pub(package) const SIMD_WRAP_NEG: u8 = 11;
pub(package) const SIMD_WRAP_SHL: u8 = 12;
pub(package) const SIMD_WRAP_SHR: u8 = 13;
pub(package) const SIMD_OVF_ADD: u8 = 14;
pub(package) const SIMD_OVF_SUB: u8 = 15;
pub(package) const SIMD_OVF_MUL: u8 = 16;
pub(package) const SIMD_SAT_ADD: u8 = 17;
pub(package) const SIMD_SAT_SUB: u8 = 18;
pub(package) const SIMD_MIN: u8 = 19;
pub(package) const SIMD_MAX: u8 = 20;
pub(package) const SIMD_ABS: u8 = 21;
pub(package) const SIMD_WRAP_ABS: u8 = 22;
pub(package) const SIMD_ABS_DIFF: u8 = 23;
pub(package) const SIMD_CLZ: u8 = 24;
pub(package) const SIMD_CTZ: u8 = 25;
pub(package) const SIMD_POPCNT: u8 = 26;
pub(package) const SIMD_ROTL: u8 = 27;
pub(package) const SIMD_ROTR: u8 = 28;
pub(package) const SIMD_BITREV: u8 = 29;
pub(package) const SIMD_BSWAP: u8 = 30;
pub(package) const SIMD_COPYSIGN: u8 = 31;
pub(package) const SIMD_MINIMUM: u8 = 32;
pub(package) const SIMD_MAXIMUM: u8 = 33;
pub(package) const SIMD_SQRT: u8 = 34;
pub(package) const SIMD_CEIL: u8 = 35;
pub(package) const SIMD_FLOOR: u8 = 36;
pub(package) const SIMD_TRUNC: u8 = 37;
pub(package) const SIMD_ROUND_EVEN: u8 = 38;
pub(package) const SIMD_FMA: u8 = 39;
pub(package) const SIMD_IS_NAN: u8 = 40;
pub(package) const SIMD_IS_INF: u8 = 41;
pub(package) const SIMD_IS_FINITE: u8 = 42;
pub(package) const SIMD_IS_NORMAL: u8 = 43;
pub(package) const SIMD_IS_SUBNORMAL: u8 = 44;
pub(package) const SIMD_IS_SIGN_NEG: u8 = 45;
pub(package) const SIMD_CAST_CHANGED: u8 = 46; // (source, cast result): the lanes whose value changed or were NaN
pub(package) const SIMD_NARROW_CHECKED: u8 = 47;
pub(package) const SIMD_NARROW_SAT: u8 = 48;
pub(package) const SIMD_BITCAST: u8 = 49;
pub(package) const SIMD_LOW_HALF: u8 = 50;
pub(package) const SIMD_HIGH_HALF: u8 = 51;
pub(package) const SIMD_CONCAT: u8 = 52;
pub(package) const SIMD_LOAD: u8 = 53; // (slice, checked start): reads N elements
pub(package) const SIMD_STORE: u8 = 54; // (slice, checked start, vector): writes N elements
pub(package) const SIMD_LOAD_RAW: u8 = 55; // (pointer): reads sizeof(T) * N bytes
pub(package) const SIMD_STORE_RAW: u8 = 56; // (pointer, vector): writes sizeof(T) * N bytes
pub(package) const SIMD_SWIZZLE: u8 = 57; // (v) and an index list: lane i is v[idx[i]]
pub(package) const SIMD_SHUFFLE: u8 = 58; // (a, b) and an index list: lane i is (a ++ b)[idx[i]]
pub(package) const SIMD_SWIZZLE_ZERO: u8 = 59; // (v, idx): lane i is v[idx[i]], or 0 past the lanes
pub(package) const SIMD_SWIZZLE_OOB: u8 = 60; // (v, idx): the lanes whose index is past the lanes
pub(package) const SIMD_COMPRESS: u8 = 61; // (m, v, fill)
pub(package) const SIMD_EXPAND: u8 = 62; // (m, packed, fill)
pub(package) const SIMD_REDUCE_ADD: u8 = 63;
pub(package) const SIMD_REDUCE_MUL: u8 = 64;
pub(package) const SIMD_REDUCE_ADD_ORD: u8 = 65;
pub(package) const SIMD_REDUCE_MUL_ORD: u8 = 66;
pub(package) const SIMD_REDUCE_ADD_TREE: u8 = 67;
pub(package) const SIMD_REDUCE_MUL_TREE: u8 = 68;
pub(package) const SIMD_REDUCE_ADD_OVF: u8 = 69; // whether the exact sum does not fit the lane type
pub(package) const SIMD_REDUCE_MUL_OVF: u8 = 70;
pub(package) const SIMD_REDUCE_MIN: u8 = 71;
pub(package) const SIMD_REDUCE_MAX: u8 = 72;
pub(package) const SIMD_REDUCE_MIN_NUM: u8 = 73;
pub(package) const SIMD_REDUCE_MAX_NUM: u8 = 74;
pub(package) const SIMD_REDUCE_MINIMUM: u8 = 75;
pub(package) const SIMD_REDUCE_MAXIMUM: u8 = 76;
pub(package) const SIMD_REDUCE_AND: u8 = 77;
pub(package) const SIMD_REDUCE_OR: u8 = 78;
pub(package) const SIMD_REDUCE_XOR: u8 = 79;
pub(package) const SIMD_ARG_MIN: u8 = 80; // the lowest lane holding the extreme value
pub(package) const SIMD_ARG_MAX: u8 = 81;
pub(package) const SIMD_ARG_MIN_NUM: u8 = 82; // the same over the non-NaN lanes; N when every lane is NaN
pub(package) const SIMD_ARG_MAX_NUM: u8 = 83;
pub(package) const SIMD_DOT: u8 = 84; // (a, b): the products in the result type, summed as REDUCE_ADD(_ORD)
pub(package) const SIMD_LOAD_OR: u8 = 85; // (slice, start, fallback)
pub(package) const SIMD_LOAD_MASKED: u8 = 86; // (slice, start, m, fallback)
pub(package) const SIMD_STORE_MASKED: u8 = 87; // (slice, start, m, v)
pub(package) const SIMD_GATHER: u8 = 88; // (slice, idx, m, fallback)
pub(package) const SIMD_SCATTER: u8 = 89; // (slice, idx, m, v)
pub(package) const SIMD_COMPRESS_STORE: u8 = 90; // (slice, start, m, v): the active lane count
pub(package) const SIMD_GATHER_UNCHECKED: u8 = 91; // (slice, idx, m, fallback): `GATHER` with no index check
pub(package) const SIMD_GATHER_PTR: u8 = 92; // ([*const T; N], m, fallback)
pub(package) const SIMD_SCATTER_PTR: u8 = 93; // ([*mut T; N], m, v)
pub(package) const SIMD_LOAD_MASKED_PTR: u8 = 94; // (pointer, m, fallback)
pub(package) const SIMD_STORE_MASKED_PTR: u8 = 95; // (pointer, m, v)
pub(package) const SIMD_SWIZZLE2_ZERO: u8 = 96; // (a, b, idx): lane i is (a ++ b)[idx[i]], or 0 past 2 * N
pub(package) const SIMD_SWIZZLE2_OOB: u8 = 97; // (a, b, idx): the lanes whose index is at least 2 * N
pub(package) const SIMD_WIDEN_ADD_LO: u8 = 98; // (a, b): low half widening sum into Simd<W, N / 2>
pub(package) const SIMD_WIDEN_ADD_HI: u8 = 99; // (a, b): high half widening sum into Simd<W, N / 2>
pub(package) const SIMD_WIDEN_MUL_LO: u8 = 100; // (a, b): low half widening product into Simd<W, N / 2>
pub(package) const SIMD_WIDEN_MUL_HI: u8 = 101; // (a, b): high half widening product into Simd<W, N / 2>
pub(package) const SIMD_PAIRWISE_ADD_WIDEN: u8 = 102; // (a): (a[2i] as W) + (a[2i + 1] as W) into Simd<W, N / 2>
pub(package) const SIMD_PAIRWISE_DOT: u8 = 103; // (a, b): (a[2i]*b[2i] + a[2i+1]*b[2i+1]) mod 2^W into Simd<W, N / 2>
pub(package) const SIMD_DOT4_ADD: u8 = 104; // (acc, a, b): acc[i] + sum_{k=0..4} a[4i+k]*b[4i+k] mod 2^32 into Simd<i32, N / 4>
pub(package) const SIMD_APPROX_MIN: u8 = 105; // (a, b): fast lane-wise float minimum (NaN/+-0 engine-defined)
pub(package) const SIMD_APPROX_MAX: u8 = 106; // (a, b): fast lane-wise float maximum (NaN/+-0 engine-defined)
pub(package) const SIMD_APPROX_MADD: u8 = 107; // (a, b, c): fused or unfused a * b + c
pub(package) const SIMD_APPROX_MSUB: u8 = 108; // (a, b, c): fused or unfused a * b - c
pub(package) const SIMD_APPROX_RCP: u8 = 109; // (a): fast reciprocal estimate (~1/a)
pub(package) const SIMD_APPROX_RCP_NR: u8 = 110; // (a): reciprocal estimate + 1 Newton-Raphson step
pub(package) const SIMD_APPROX_RSQRT: u8 = 111; // (a): fast reciprocal square root estimate (~1/sqrt(a))
pub(package) const SIMD_APPROX_RSQRT_NR: u8 = 112; // (a): reciprocal square root estimate + 1 Newton-Raphson step
pub(package) const SIMD_APPROX_TRUNC: u8 = 113; // (a): trap-free float-to-int truncation (OOB/NaN target-defined)
pub(package) const SIMD_APPROX_REDUCE_MIN: u8 = 114; // (a): fast horizontal float minimum
pub(package) const SIMD_APPROX_REDUCE_MAX: u8 = 115; // (a): fast horizontal float maximum
pub(package) const SIMD_APPROX_REDUCE_ADD: u8 = 116; // (a): unordered horizontal float sum
pub(package) const SIMD_APPROX_REDUCE_MUL: u8 = 117; // (a): unordered horizontal float product
pub(package) const SIMD_APPROX_SWIZZLE: u8 = 118; // (v, idx): raw dynamic byte/lane lookup (OOB target-defined)

/// SimdOp.rule: how the operands and the result relate (V is operand 0's vector type, N its lanes).
pub(package) const SR_VEC: u8 = 0; // every operand and the result are V
pub(package) const SR_MASK: u8 = 1; // every operand is V; the result is Mask<N>
pub(package) const SR_CHOOSE: u8 = 2; // (Mask<N>, V, V) -> V; V is operand 1's type
pub(package) const SR_LANES: u8 = 3; // (V) or (V, V) -> a vector of N other lanes
pub(package) const SR_CHANGED: u8 = 4; // (V, W), W of N lanes -> Mask<N>
pub(package) const SR_BITCAST: u8 = 5; // V -> a vector of the same size
pub(package) const SR_HALF: u8 = 6; // V -> N / 2 lanes of V's element
pub(package) const SR_CONCAT: u8 = 7; // (V, V) -> 2 * N lanes of V's element
pub(package) const SR_ANY: u8 = 8; // no operand; the result is any vector
pub(package) const SR_LOAD: u8 = 9; // a slice or pointer of T [, usize start] -> Simd<T, N>
pub(package) const SR_STORE: u8 = 10; // a slice or pointer of T [, usize start], Simd<T, N> -> unit
pub(package) const SR_INDEX: u8 = 11; // (V) or (V, V) and an index list of M -> M lanes of V's element
pub(package) const SR_RT_INDEX: u8 = 12; // (V, M lanes of an unsigned integer) -> M lanes of V's element, or Mask<M>
pub(package) const SR_MASKED: u8 = 13; // (Mask<N>, V, V) -> V
pub(package) const SR_REDUCE: u8 = 14; // (V) -> the element (bool for an overflow test, usize for a lane index)
pub(package) const SR_DOT: u8 = 15; // (V, V) -> a scalar of the same kind, at least as wide as the element
pub(package) const SR_MLOAD: u8 = 16; // the elements' place, [start or index vector,] [Mask<N>,] V -> V
pub(package) const SR_MSTORE: u8 = 17; // the elements' place, start or index vector, Mask<N>, V -> unit (usize)
pub(package) const SR_WIDEN_HALF: u8 = 18; // (V) or (V, V) -> Simd<W, N / 2>, W same signedness and twice the width
pub(package) const SR_DOT4: u8 = 19; // (Simd<i32, N / 4>, Simd<A, N>, Simd<B, N>) -> Simd<i32, N / 4>, A/B 8-bit ints

/// SimdOp.elem: the lane types the operation accepts (operand 0's lanes, or the result's for SR_ANY).
pub(package) const SE_ANY: u8 = 0;
pub(package) const SE_INT: u8 = 1;
pub(package) const SE_FLOAT: u8 = 2;
pub(package) const SE_SIGNED: u8 = 3; // a signed integer or a float
pub(package) const SE_SINT: u8 = 4; // a signed integer

/// SimdOp.effect: the memory the operation touches through operand 0: none, the lanes' elements, or
/// (masked and gather forms) one element per active lane at a lane-dependent address.
pub(package) const SM_NONE: u8 = 0;
pub(package) const SM_READ: u8 = 1;
pub(package) const SM_WRITE: u8 = 2;
pub(package) const SM_READ_LANES: u8 = 3;
pub(package) const SM_WRITE_LANES: u8 = 4;

/// One RV_SIMD operation: its intrinsic name (`@intrinsic("simd.<name>")`), operand count, type
/// rule, lane types, and memory effect through operand 0.
pub(package) struct SimdOp {
    pub(package) name: str<'static>,
    pub(package) arity: u8,
    pub(package) rule: u8,
    pub(package) elem: u8,
    pub(package) effect: u8,
}

const fn sop(name: str<'static>, arity: u8, rule: u8, elem: u8) SimdOp {
    return SimdOp { name: name, arity: arity, rule: rule, elem: elem, effect: SM_NONE };
}

const fn mop(name: str<'static>, arity: u8, rule: u8, effect: u8) SimdOp {
    return SimdOp { name: name, arity: arity, rule: rule, elem: SE_ANY, effect: effect };
}

/// The number of original RV_SIMD codes before OP_CMP_LANES (fixed for bootstrap compatibility).
pub(package) const SIMD_BASE_CODES: usize = 96;

/// The number of RV_SIMD codes.
pub(package) const SIMD_CODES: usize = 119;

pub(package) const SIMD_OPS: [SimdOp; SIMD_CODES] = [
    sop("iota", 0, SR_ANY, SE_ANY),
    sop("eq", 2, SR_MASK, SE_ANY),
    sop("ne", 2, SR_MASK, SE_ANY),
    sop("lt", 2, SR_MASK, SE_ANY),
    sop("le", 2, SR_MASK, SE_ANY),
    sop("gt", 2, SR_MASK, SE_ANY),
    sop("ge", 2, SR_MASK, SE_ANY),
    sop("choose", 3, SR_CHOOSE, SE_ANY),
    sop("wrapping_add", 2, SR_VEC, SE_INT),
    sop("wrapping_sub", 2, SR_VEC, SE_INT),
    sop("wrapping_mul", 2, SR_VEC, SE_INT),
    sop("wrapping_neg", 1, SR_VEC, SE_INT),
    sop("wrapping_shl", 2, SR_VEC, SE_INT),
    sop("wrapping_shr", 2, SR_VEC, SE_INT),
    sop("overflow_add", 2, SR_MASK, SE_INT),
    sop("overflow_sub", 2, SR_MASK, SE_INT),
    sop("overflow_mul", 2, SR_MASK, SE_INT),
    sop("saturating_add", 2, SR_VEC, SE_INT),
    sop("saturating_sub", 2, SR_VEC, SE_INT),
    sop("min", 2, SR_VEC, SE_ANY),
    sop("max", 2, SR_VEC, SE_ANY),
    sop("abs", 1, SR_VEC, SE_SIGNED),
    sop("wrapping_abs", 1, SR_VEC, SE_SINT),
    sop("abs_diff", 2, SR_LANES, SE_INT),
    sop("leading_zeros", 1, SR_VEC, SE_INT),
    sop("trailing_zeros", 1, SR_VEC, SE_INT),
    sop("count_ones", 1, SR_VEC, SE_INT),
    sop("rotate_left", 2, SR_VEC, SE_INT),
    sop("rotate_right", 2, SR_VEC, SE_INT),
    sop("reverse_bits", 1, SR_VEC, SE_INT),
    sop("swap_bytes", 1, SR_VEC, SE_INT),
    sop("copysign", 2, SR_VEC, SE_FLOAT),
    sop("minimum", 2, SR_VEC, SE_FLOAT),
    sop("maximum", 2, SR_VEC, SE_FLOAT),
    sop("sqrt", 1, SR_VEC, SE_FLOAT),
    sop("ceil", 1, SR_VEC, SE_FLOAT),
    sop("floor", 1, SR_VEC, SE_FLOAT),
    sop("trunc", 1, SR_VEC, SE_FLOAT),
    sop("round_even", 1, SR_VEC, SE_FLOAT),
    sop("fma", 3, SR_VEC, SE_FLOAT),
    sop("is_nan", 1, SR_MASK, SE_FLOAT),
    sop("is_infinite", 1, SR_MASK, SE_FLOAT),
    sop("is_finite", 1, SR_MASK, SE_FLOAT),
    sop("is_normal", 1, SR_MASK, SE_FLOAT),
    sop("is_subnormal", 1, SR_MASK, SE_FLOAT),
    sop("is_sign_negative", 1, SR_MASK, SE_FLOAT),
    sop("cast_changed", 2, SR_CHANGED, SE_ANY),
    sop("narrow", 1, SR_LANES, SE_INT),
    sop("narrow_saturating", 1, SR_LANES, SE_INT),
    sop("bitcast", 1, SR_BITCAST, SE_ANY),
    sop("low_half", 1, SR_HALF, SE_ANY),
    sop("high_half", 1, SR_HALF, SE_ANY),
    sop("concat", 2, SR_CONCAT, SE_ANY),
    SimdOp { name: "load", arity: 2, rule: SR_LOAD, elem: SE_ANY, effect: SM_READ },
    SimdOp { name: "store", arity: 3, rule: SR_STORE, elem: SE_ANY, effect: SM_WRITE },
    SimdOp { name: "load_raw", arity: 1, rule: SR_LOAD, elem: SE_ANY, effect: SM_READ },
    SimdOp { name: "store_raw", arity: 2, rule: SR_STORE, elem: SE_ANY, effect: SM_WRITE },
    sop("swizzle", 1, SR_INDEX, SE_ANY),
    sop("shuffle", 2, SR_INDEX, SE_ANY),
    sop("swizzle_or_zero", 2, SR_RT_INDEX, SE_ANY),
    sop("swizzle_oob", 2, SR_RT_INDEX, SE_ANY),
    sop("compress", 3, SR_MASKED, SE_ANY),
    sop("expand", 3, SR_MASKED, SE_ANY),
    sop("reduce_add", 1, SR_REDUCE, SE_INT),
    sop("reduce_mul", 1, SR_REDUCE, SE_INT),
    sop("reduce_add_ordered", 1, SR_REDUCE, SE_FLOAT),
    sop("reduce_mul_ordered", 1, SR_REDUCE, SE_FLOAT),
    sop("reduce_add_tree", 1, SR_REDUCE, SE_FLOAT),
    sop("reduce_mul_tree", 1, SR_REDUCE, SE_FLOAT),
    sop("reduce_add_overflows", 1, SR_REDUCE, SE_INT),
    sop("reduce_mul_overflows", 1, SR_REDUCE, SE_INT),
    sop("reduce_min", 1, SR_REDUCE, SE_INT),
    sop("reduce_max", 1, SR_REDUCE, SE_INT),
    sop("reduce_min_num", 1, SR_REDUCE, SE_FLOAT),
    sop("reduce_max_num", 1, SR_REDUCE, SE_FLOAT),
    sop("reduce_minimum", 1, SR_REDUCE, SE_FLOAT),
    sop("reduce_maximum", 1, SR_REDUCE, SE_FLOAT),
    sop("reduce_and", 1, SR_REDUCE, SE_INT),
    sop("reduce_or", 1, SR_REDUCE, SE_INT),
    sop("reduce_xor", 1, SR_REDUCE, SE_INT),
    sop("arg_min", 1, SR_REDUCE, SE_INT),
    sop("arg_max", 1, SR_REDUCE, SE_INT),
    sop("arg_min_num", 1, SR_REDUCE, SE_FLOAT),
    sop("arg_max_num", 1, SR_REDUCE, SE_FLOAT),
    sop("dot", 2, SR_DOT, SE_ANY),
    mop("load_or", 3, SR_MLOAD, SM_READ_LANES),
    mop("load_masked", 4, SR_MLOAD, SM_READ_LANES),
    mop("store_masked", 4, SR_MSTORE, SM_WRITE_LANES),
    mop("gather", 4, SR_MLOAD, SM_READ_LANES),
    mop("scatter", 4, SR_MSTORE, SM_WRITE_LANES),
    mop("compress_store", 4, SR_MSTORE, SM_WRITE_LANES),
    mop("gather_unchecked", 4, SR_MLOAD, SM_READ_LANES),
    mop("gather_ptr", 3, SR_MLOAD, SM_READ_LANES),
    mop("scatter_ptr", 3, SR_MSTORE, SM_WRITE_LANES),
    mop("load_masked_ptr", 3, SR_MLOAD, SM_READ_LANES),
    mop("store_masked_ptr", 3, SR_MSTORE, SM_WRITE_LANES),
    sop("swizzle2_or_zero", 3, SR_RT_INDEX, SE_ANY),
    sop("swizzle2_oob", 3, SR_RT_INDEX, SE_ANY),
    sop("widen_add_lo", 2, SR_WIDEN_HALF, SE_INT),
    sop("widen_add_hi", 2, SR_WIDEN_HALF, SE_INT),
    sop("widen_mul_lo", 2, SR_WIDEN_HALF, SE_INT),
    sop("widen_mul_hi", 2, SR_WIDEN_HALF, SE_INT),
    sop("pairwise_add_widen", 1, SR_WIDEN_HALF, SE_INT),
    sop("pairwise_dot", 2, SR_WIDEN_HALF, SE_INT),
    sop("dot4_add", 3, SR_DOT4, SE_INT),
    sop("approx_min", 2, SR_VEC, SE_FLOAT),
    sop("approx_max", 2, SR_VEC, SE_FLOAT),
    sop("approx_mul_add", 3, SR_VEC, SE_FLOAT),
    sop("approx_mul_sub", 3, SR_VEC, SE_FLOAT),
    sop("approx_rcp", 1, SR_VEC, SE_FLOAT),
    sop("approx_rcp_nr", 1, SR_VEC, SE_FLOAT),
    sop("approx_rsqrt", 1, SR_VEC, SE_FLOAT),
    sop("approx_rsqrt_nr", 1, SR_VEC, SE_FLOAT),
    sop("approx_trunc", 1, SR_LANES, SE_FLOAT),
    sop("approx_reduce_min", 1, SR_REDUCE, SE_FLOAT),
    sop("approx_reduce_max", 1, SR_REDUCE, SE_FLOAT),
    sop("approx_reduce_add", 1, SR_REDUCE, SE_FLOAT),
    sop("approx_reduce_mul", 1, SR_REDUCE, SE_FLOAT),
    sop("approx_swizzle", 2, SR_RT_INDEX, SE_ANY),
];

/// The SIMD_OPS row of code `c`.
pub(package) const fn simd_op(c: u8) SimdOp {
    let t: []SimdOp = SIMD_OPS;
    return t[c as usize];
}

/// Lane `i` of the index list at `simd_aux[start..]`: its length, then its lanes four to a word.
pub(package) const fn aux_lane(b: &CoreBody, start: u32, i: u64) u32 {
    return b.simd_aux[(start as u64 + 1 + i / 4) as usize] >> (i % 4 * 8) as u32 & 0xFF;
}

/// Whether code `c` writes through operand 0 (`SM_WRITE`, `SM_WRITE_LANES`).
pub(package) const fn simd_writes(c: u8) bool {
    let e = simd_op(c).effect;
    return e == SM_WRITE || e == SM_WRITE_LANES;
}

/// What `@intrinsic("simd.<name>")` lowers to (`simd_intrinsic`).
pub(package) const SI_BINARY: u32 = 1; // RV_BINARY, c = the operator token
pub(package) const SI_UNARY: u32 = 2; // RV_UNARY, b = the operator token
pub(package) const SI_CAST: u32 = 3; // RV_CAST, c = the cast kind
pub(package) const SI_SIMD: u32 = 4; // RV_SIMD, c = the code
pub(package) const SI_HINT: u32 = 5; // RV_INTRINSIC, c = IN_LIKELY, IN_UNLIKELY, IN_RETURN_ADDRESS, IN_VOLATILE_LOAD, IN_VOLATILE_STORE or IN_DECLASSIFY

/// The lowering of `@intrinsic("<name>")`: SI_* << 8 | c, or 0 for an unknown name.
pub(package) const fn simd_intrinsic(name: str) u32 {
    if name == "float.to_int_unchecked" {
        return SI_CAST << 8 | CAST_UNCHECKED as u32;
    }
    if name == "hint.likely" || name == "hint.unlikely" {
        return SI_HINT << 8 | pick(name == "hint.likely", IN_LIKELY, IN_UNLIKELY) as u32;
    }
    if name == "frame.return_address" {
        return SI_HINT << 8 | IN_RETURN_ADDRESS as u32;
    }
    if name == "mem.volatile_load" || name == "mem.volatile_store" {
        return SI_HINT << 8 | pick(name == "mem.volatile_load", IN_VOLATILE_LOAD, IN_VOLATILE_STORE) as u32;
    }
    if name == "mem.prefetch_read" || name == "mem.prefetch_write" {
        return SI_HINT << 8 | pick(name == "mem.prefetch_read", IN_PREFETCH_READ, IN_PREFETCH_WRITE) as u32;
    }
    if name == "mem.nontemporal_load" || name == "mem.nontemporal_store" {
        return SI_HINT << 8 | pick(name == "mem.nontemporal_load", IN_NT_LOAD, IN_NT_STORE) as u32;
    }
    if name == "simd.load_nt" || name == "simd.store_nt" {
        return SI_HINT << 8 | pick(name == "simd.load_nt", IN_SIMD_LOAD_NT, IN_SIMD_STORE_NT) as u32;
    }
    if name == "simd.load_interleaved_raw" || name == "simd.store_interleaved_raw" {
        return SI_HINT << 8 | pick(
            name == "simd.load_interleaved_raw",
            IN_SIMD_LOAD_INTERLEAVED,
            IN_SIMD_STORE_INTERLEAVED,
        ) as u32;
    }
    if name == "simd.native_lanes" {
        return SI_HINT << 8 | IN_SIMD_NATIVE_LANES as u32;
    }
    if name == "mem.sfence" {
        return SI_HINT << 8 | IN_SFENCE as u32;
    }
    if name == "secret.declassify" {
        return SI_HINT << 8 | IN_DECLASSIFY as u32;
    }
    if name == "reflect.type_id" {
        return SI_HINT << 8 | IN_TYPE_ID as u32;
    }
    if !name.starts_with("simd.") {
        return 0;
    }
    let n = name.slice(5, name.len());
    let ops: []str = ["add", "sub", "mul", "div", "rem", "and", "or", "xor", "shl", "shr"];
    let toks: []tt::TokenType = [
        tt::TokenType::Plus,
        tt::TokenType::Minus,
        tt::TokenType::Star,
        tt::TokenType::Slash,
        tt::TokenType::Percent,
        tt::TokenType::Ampersand,
        tt::TokenType::Pipe,
        tt::TokenType::Caret,
        tt::TokenType::LeftShift,
        tt::TokenType::RightShift,
    ];
    for i in 0..ops.len() {
        if n == ops[i] {
            return SI_BINARY << 8 | toks[i] as u32;
        }
    }
    if n == "neg" || n == "not" {
        return SI_UNARY << 8 | pick(n == "neg", tt::TokenType::Minus, tt::TokenType::Tilde) as u32;
    }
    if n == "cast" {
        return SI_CAST << 8 | CAST_NUMERIC as u32;
    }
    let t: []SimdOp = SIMD_OPS;
    for c in 0..t.len() {
        if n == t[c].name {
            return SI_SIMD << 8 | c as u32;
        }
    }
    return 0;
}

/// The portable vector operations a `@simd_impl` entry implements, `std::simd::Op` in the same
/// order (a variant's discriminant is its index): the operators of `simd_intrinsic` (`add` to `shr`,
/// `neg`, `not`), the numeric cast, the RV_SIMD codes from OP_SIMD, then the forms only the
/// lowering planner uses: the comparisons and `choose` over lane masks (a lane of all ones when
/// true), the conversions between a lane mask and `Mask<N>`, the lane-mask `any` and `all`, and the
/// shifts by one scalar count already checked to be below the lane width.
pub(package) const OP_ADD: u32 = 0;
pub(package) const OP_SUB: u32 = 1;
pub(package) const OP_MUL: u32 = 2;
pub(package) const OP_DIV: u32 = 3;
pub(package) const OP_REM: u32 = 4;
pub(package) const OP_AND: u32 = 5;
pub(package) const OP_OR: u32 = 6;
pub(package) const OP_XOR: u32 = 7;
pub(package) const OP_SHL: u32 = 8;
pub(package) const OP_SHR: u32 = 9;
pub(package) const OP_NEG: u32 = 10;
pub(package) const OP_NOT: u32 = 11;
pub(package) const OP_CAST: u32 = 12;
pub(package) const OP_SIMD: u32 = 13;
pub(package) const OP_CMP_LANES: u32 = OP_SIMD + SIMD_BASE_CODES as u32; // eq, ne, lt, le, gt, ge
pub(package) const OP_CHOOSE_LANES: u32 = OP_CMP_LANES + 6;
pub(package) const OP_LANES_TO_MASK: u32 = OP_CHOOSE_LANES + 1;
pub(package) const OP_MASK_TO_LANES: u32 = OP_CHOOSE_LANES + 2;
pub(package) const OP_ANY_LANES: u32 = OP_CHOOSE_LANES + 3;
pub(package) const OP_ALL_LANES: u32 = OP_CHOOSE_LANES + 4;
pub(package) const OP_SHL_SCALAR: u32 = OP_CHOOSE_LANES + 5;
pub(package) const OP_SHR_SCALAR: u32 = OP_CHOOSE_LANES + 6;
pub(package) const OP_EXT_SIMD: u32 = OP_CHOOSE_LANES + 7; // extended RV_SIMD codes (SIMD_BASE_CODES..)
pub(package) const OP_COUNT: u32 = OP_EXT_SIMD + (SIMD_CODES - SIMD_BASE_CODES) as u32;

/// The `OP_*` / `std::simd::Op` discriminant of RV_SIMD code `c`.
pub(package) const fn simd_op_code(c: u8) u32 {
    if c as usize < SIMD_BASE_CODES {
        return OP_SIMD + c as u32;
    }
    return OP_EXT_SIMD + (c as usize - SIMD_BASE_CODES) as u32;
}

/// The RV_SIMD code (`0..SIMD_CODES`) of `OP_*` code `op`, or -1 when `op` is not an RV_SIMD op.
pub(package) const fn op_simd_code(op: u32) i32 {
    if op >= OP_SIMD && op < OP_CMP_LANES {
        return (op - OP_SIMD) as i32;
    }
    if op >= OP_EXT_SIMD && op < OP_COUNT {
        return (SIMD_BASE_CODES as u32 + (op - OP_EXT_SIMD)) as i32;
    }
    return -1;
}

const OP_NAMES: [str<'static>; 13] = [
    "add",
    "sub",
    "mul",
    "div",
    "rem",
    "and",
    "or",
    "xor",
    "shl",
    "shr",
    "neg",
    "not",
    "cast",
];
const OP_PLAN_NAMES: [str<'static>; 13] = [
    "cmp_eq_lanes",
    "cmp_ne_lanes",
    "cmp_lt_lanes",
    "cmp_le_lanes",
    "cmp_gt_lanes",
    "cmp_ge_lanes",
    "choose_lanes",
    "lanes_to_mask",
    "mask_to_lanes",
    "any_lanes",
    "all_lanes",
    "shl_scalar",
    "shr_scalar",
];

/// The name of operation `op` (below OP_COUNT): an operator's, a vector operation's, a planner form's.
pub(package) const fn op_name(op: u32) str<'static> {
    let ops: []str<'static> = OP_NAMES;
    let pl: []str<'static> = OP_PLAN_NAMES;
    if op < OP_SIMD {
        return ops[op as usize];
    }
    let sc = op_simd_code(op);
    if sc >= 0 {
        return simd_op(sc as u8).name;
    }
    return pl[(op - OP_CMP_LANES) as usize];
}

/// The `std::simd::Op` variant of operation `op`: its name in CamelCase, a comparison prefixed `Cmp`.
pub(package) const fn op_variant(op: u32) String {
    let mut out = String::new();
    let n = op_name(op);
    if op >= OP_SIMD + SIMD_CMP_EQ as u32 && op <= OP_SIMD + SIMD_CMP_GE as u32 {
        out.push_str("Cmp");
    }
    let mut up = true;
    for i in 0..n.len() {
        let c = n.byte_at(i);
        if c == b'_' {
            up = true;
        } else {
            out.push_byte(pick(up && c >= b'a' && c <= b'z', c - 32, c));
            up = false;
        }
    }
    return out;
}

/// The run-time and compile-time trap message of a failing lane of rvalue kind `rk`: RV_BINARY with
/// operator token `op`, RV_UNARY (`-`), or RV_SIMD with code `op`; `second` for the second failure
/// kind of `/` and `%` (MIN / -1 after a zero divisor). The trap reads `lane <i>: <message>`.
pub(package) const fn lane_trap_msg(rk: u8, op: u8, second: bool) str<'static> {
    if rk != RV_BINARY {
        return pick(
            rk == RV_SIMD && op == SIMD_NARROW_CHECKED,
            "attempt to narrow a lane that does not fit",
            "attempt to negate with overflow",
        );
    }
    let t = op as tt::TokenType;
    return switch t {
        Plus => "attempt to add with overflow",
        Minus => "attempt to subtract with overflow",
        Star => "attempt to multiply with overflow",
        Slash => pick(second, "attempt to divide with overflow", "attempt to divide by zero"),
        Percent => pick(
            second,
            "attempt to calculate the remainder with overflow",
            "attempt to calculate the remainder with a divisor of zero",
        ),
        LeftShift => "attempt to shift left with overflow",
        RightShift => "attempt to shift right with overflow",
        _ => "attempt to negate with overflow",
    };
}

/// Cast kinds (RV_CAST.b).
pub(package) const CAST_NUMERIC: u8 = 0;
pub(package) const CAST_COERCE_FROM: u8 = 1; // library `from` conversion; item = selected method
pub(package) const CAST_SIMD_ARRAY: u8 = 2; // `[T; N]` to `Simd<T, N>` or back: the same lanes (std only)
pub(package) const CAST_MASK_BITS: u8 = 3; // `Mask<N>` to `u64` or back: lane `i` is bit `i` (std only)
pub(package) const CAST_UNCHECKED: u8 = 4; // float to integer by truncation, no saturation: the value is not NaN and fits (std's `to_int_unchecked`)

/// Aggregate kinds (RV_AGGREGATE.c).
pub(package) const AGG_STRUCT: u8 = 0;
pub(package) const AGG_TUPLE: u8 = 1;
pub(package) const AGG_ARRAY: u8 = 2;
pub(package) const AGG_VARIANT: u8 = 3; // item = variant decl; c2 = discriminant index

/// Compiler intrinsics that stay explicit operations (RV_INTRINSIC.c). Append-only.
pub(package) const IN_SIZEOF: u8 = 0;
pub(package) const IN_ALIGNOF: u8 = 1;
pub(package) const IN_VA_START: u8 = 2;
pub(package) const IN_VA_ARG: u8 = 3;
pub(package) const IN_VA_END: u8 = 4;
pub(package) const IN_TYPE_INFO: u8 = 5;
pub(package) const IN_ZEROED: u8 = 6;
pub(package) const IN_REFLECT: u8 = 7; // angle-3 compatibility: reflection binder/projection forms
// Inline assembly: `item.node` indexes the body's `asms` record (template, constraints and
// clobbers as source spans); operands are the outputs' places (as copies) then the input values,
// in source order.
pub(package) const IN_ASM: u8 = 10;
pub(package) const IN_SAFEPOINT: u8 = 11; // loop-body preemption marker; printed only for runtime-using programs
pub(package) const IN_DANGLING: u8 = 12; // non-null aligned no-storage pointer (`dangling::<T>()`; ZST buffers)
pub(package) const IN_DYN_TID: u8 = 13; // dyn_cast type test: operand = the fat value, target = the queried &T
pub(package) const IN_DYN_DATA: u8 = 14; // dyn_cast payload: operand = the fat value, target = the result &T
/// Safe-access checks (bounds-check normalization).
/// IN_BOUNDS(index, len): panics when index >= len, else returns the unchanged index. The
/// PROVEN twin has identical language semantics but a BCE proof that the panic edge is
/// unreachable: the C emitter prints only the index; the interpreter still checks.
pub(package) const IN_BOUNDS: u8 = 15;
/// The `item.node` of an IN_BOUNDS on a vector lane index: its trap names the index and the lane count.
pub(package) const CHECK_LANES: NodeId = 1;
pub(package) const IN_BOUNDS_PROVEN: u8 = 16;
/// IN_RANGE_BOUNDS(start, end, len): panics unless start <= end <= len, else returns the
/// validated exclusive end. Inclusive ranges are decomposed at lowering (IN_BOUNDS(end, len)
/// proves end < len BEFORE end + 1 is computed), so no inclusive flag exists in the IR.
pub(package) const IN_RANGE_BOUNDS: u8 = 17;
pub(package) const IN_RANGE_BOUNDS_PROVEN: u8 = 18;
/// IN_BOUNDS_GROUP(index, len, width): panics unless index <= len && width <= len - index (the
/// overflow-safe spelling of `index + width <= len`), else returns the unchanged index. Two
/// producers: BCE range-check coalescing (one group check at the FIRST access site covers the
/// accesses index .. index + width - 1, whose own element checks become IN_BOUNDS_PROVEN), and
/// the lowering of a vector load or store (SIMD_LOAD, SIMD_STORE), whose check is `CHECK_VEC`.
pub(package) const IN_BOUNDS_GROUP: u8 = 19;
/// The `item.node` of the IN_BOUNDS_GROUP before a vector load or store: its trap names the start,
/// the lane count and the length.
pub(package) const CHECK_VEC: NodeId = 2;
/// Combined preemption + cancellation safepoint (i32 result): the emitted hot path is the same
/// tick decrement as IN_SAFEPOINT; the cold half additionally asks the runtime's cancel hook
/// whether an unmasked request is pending, ACCEPTS it, and reports 1 -- the following switch then
/// enters the frame's cancellation ladder. Emitted instead of IN_SAFEPOINT when the body can carry
/// a cancellation edge.
pub(package) const IN_SAFEPOINT_C: u8 = 20;
/// Strip-mined counted loop: IN_CHUNK(i, end) with `i < end` returns the exclusive end `lim` of the
/// chunk that starts at `i`, `i < lim <= end`. A safepoint right before it counted the chunk's first
/// iteration; the chunk's other `lim - i - 1` iterations fit the tick budget left and are charged
/// to it here, so the chunk's backedges run without a tick. Where no tick prints, `lim` is `end`.
pub(package) const IN_CHUNK: u8 = 21;
/// IN_LIKELY(cond): returns the bool `cond` unchanged; the C emitter tells the C compiler that it
/// is usually true (the success test of `?`, whose failure path returns early, and `likely`).
pub(package) const IN_LIKELY: u8 = 22;
/// IN_BOUNDS_GROUP with a BCE proof that the panic edge is unreachable (a vector access's group
/// check in a strided loop): the C emitter prints only the index; the interpreter still checks.
pub(package) const IN_BOUNDS_GROUP_PROVEN: u8 = 23;
/// IN_UNLIKELY(cond): IN_LIKELY's twin for a condition that is usually false (`unlikely`).
pub(package) const IN_UNLIKELY: u8 = 24;
/// IN_RETURN_ADDRESS(): the code address the running function returns to (`*const void`), null where
/// the target has no frame walk (wasm). No compile-time value. Only a `@noinline` function names its
/// own caller with it (`std::rt::base`'s allocation sites).
pub(package) const IN_RETURN_ADDRESS: u8 = 25;
/// IN_VOLATILE_LOAD(p): the value `p` points to, read once (`*(volatile T *)p`); target = T.
/// IN_VOLATILE_STORE(p, v): writes `v` where `p` points, once; target = void. Neither is pure: no
/// pass drops one, merges two, or moves one across another, and C keeps each access. The evaluator
/// runs them as an ordinary load and store.
pub(package) const IN_VOLATILE_LOAD: u8 = 26;
pub(package) const IN_VOLATILE_STORE: u8 = 27;
/// IN_GROUP_FITS(index, len, width): the bool `index <= len && width <= len - index`, the
/// overflow-safe spelling of `index + width <= len`. It never panics: BCE widens the first of a run
/// of panic guards `root + k < len` to it, and its true edge proves every member guard.
pub(package) const IN_GROUP_FITS: u8 = 28;
/// IN_TYPE_NAME: `type_info::<T>().qualified_name` read alone, T in `b`: a `str` constant spelling T,
/// with the trailing generic arguments that equal their parameter's default dropped (`Vector<i32>`).
pub(package) const IN_TYPE_NAME: u8 = 29;
/// IN_DECLASSIFY(x): `x` unchanged (`std::crypto::secret`'s `declassify`): the constant-time check
/// (`lir::ct`) no longer counts the value as secret.
pub(package) const IN_DECLASSIFY: u8 = 30;
/// IN_PREFETCH_READ(p) / IN_PREFETCH_WRITE(p): software cache prefetch hints on address `p`.
pub(package) const IN_PREFETCH_READ: u8 = 31;
pub(package) const IN_PREFETCH_WRITE: u8 = 32;
/// IN_NT_LOAD(p) / IN_NT_STORE(p, v): non-temporal (streaming) cache-bypassing load and store.
pub(package) const IN_NT_LOAD: u8 = 33;
pub(package) const IN_NT_STORE: u8 = 34;
/// IN_SFENCE(): store fence ordering prior non-temporal stores.
pub(package) const IN_SFENCE: u8 = 35;
/// IN_SIMD_LOAD_NT(p) / IN_SIMD_STORE_NT(p, v): non-temporal SIMD load/store via element pointer `p`.
pub(package) const IN_SIMD_LOAD_NT: u8 = 36;
pub(package) const IN_SIMD_STORE_NT: u8 = 37;
/// IN_TYPE_ID: `Reflect::type_id::<T>()`: deterministic canonical u64 hash of type `T` (`b`).
pub(package) const IN_TYPE_ID: u8 = 38;
/// IN_CUSTOM_ATTR: `Reflect::attr::<T, A>()` / `f.attr::<A>()` / `Reflect::fn_attr::<A>(fn)`:
/// returns `Option<A>` (`target`) for decl `item` and attribute type `b`.
pub(package) const IN_CUSTOM_ATTR: u8 = 39;
/// IN_CUSTOM_ATTRS: `Reflect::attrs::<T, A>()` / `f.attrs::<A>()` / `Reflect::fn_attrs::<A>(fn)`:
/// returns `Slice<'static, A>` (`target`) for decl `item` and attribute type `b`.
pub(package) const IN_CUSTOM_ATTRS: u8 = 40;
/// IN_ANNOTATED: `Reflect::annotated::<A>()`: returns `Slice<'static, AnnotatedItem<A>>` (`target`)
/// across all loaded modules for attribute type `b`.
pub(package) const IN_ANNOTATED: u8 = 41;
/// IN_ANNOTATED_FNS: `Reflect::annotated_fns::<A, F>()`: returns `Slice<'static, AnnotatedFn<A, F>>`
/// (`target`) across all loaded modules for attribute type `b`.
pub(package) const IN_ANNOTATED_FNS: u8 = 42;
/// IN_SIMD_LOAD_INTERLEAVED(p) / IN_SIMD_STORE_INTERLEAVED(p, v): interleaved K-way SIMD load/store
/// (`[Simd<T, N>; K]`, K in 2..=4) via element pointer `p`.
pub(package) const IN_SIMD_LOAD_INTERLEAVED: u8 = 43;
pub(package) const IN_SIMD_STORE_INTERLEAVED: u8 = 44;
/// IN_SIMD_NATIVE_LANES: `simd::native_lanes::<T>()`: native lane count of element type `T` (`b`)
/// under the enclosing function's effective `CpuFeatureSet` and `Package.simd_width`.
pub(package) const IN_SIMD_NATIVE_LANES: u8 = 45;

/// True for the intrinsics whose `b` is a type, not an operand count: the measuring, describing and
/// naming intrinsics, `dangling`, and custom-attribute queries.
pub(package) const fn type_payload(c: u8) bool {
    return c == IN_SIZEOF || c == IN_ALIGNOF || c == IN_TYPE_INFO || c == IN_DANGLING || c == IN_TYPE_NAME || c == IN_TYPE_ID || c == IN_SIMD_NATIVE_LANES || c == IN_CUSTOM_ATTR || c == IN_CUSTOM_ATTRS || c == IN_ANNOTATED || c == IN_ANNOTATED_FNS;
}

/// The `item.module` of a check the prover proved (`prove::check_kept`), made its PROVEN twin before
/// instances and emission copy the body: BCE's re-verification (`SC_CORE_IR`) cannot re-prove it.
pub(package) const CHECK_PROVER: ModuleId = 0xFFFF;

/// Call-site proof facts stamped onto `Terminator.proved` by the prover (`driver/emit.spc`).
pub(package) const CP_NONE: u8 = 0;
/// Prover proved this std container index/range/slice/byte_at/set call is in bounds on every path:
/// LIR lowering and C emission lower it directly to unchecked access (zero bounds-check branch).
pub(package) const CP_BOUNDS: u8 = 1;
/// Prover proved this contracted call's `requires` and `!panics if` hold unconditionally on every
/// path: inlining may treat its panic edges and internal bounds checks as unreachable/proven.
pub(package) const CP_NO_PANIC: u8 = 2;
/// Prover proved this `TM_SWITCH`'s default arm is unreachable: LIR lowering emits a pure
/// `O_UNREACHABLE` default block so `switches.spc` / codegen omit range checks.
pub(package) const CP_SW_COVERED: u8 = 3;
/// Proved pure boolean assertion/contract/invariant kept for LIR `O_ASSUME` emission (no runtime
/// panic check; C emission and CTFE treat it as a no-op jump).
pub(package) const CP_ASSUME: u8 = 4;

/// High-bit tags in the lower 32 bits of a prover fact (`kept << 32 | payload`): bit 31 clear is an
/// rvalue index (when bits 30..28 are 0) or one of the tagged channels below; bit 31 set is a
/// `TM_CALL` block index (`payload & FACT_CALL_MASK`), bit 30 distinguishing `CP_NO_PANIC` from
/// `CP_BOUNDS`.
pub(package) const FACT_CALL_BOUNDS: u32 = 0x80000000;
pub(package) const FACT_CALL_NOPANIC: u32 = 0xC0000000;
pub(package) const FACT_CALL_MASK: u32 = 0x3FFFFFFF;
pub(package) const FACT_TAG_MASK: u32 = 0xF0000000;
pub(package) const FACT_VAL_MASK: u32 = 0x0FFFFFFF;
/// Dead switch edge (`blk << 8 | arm`, `arm == FACT_DFLT_ARM` for default `t0`, `FACT_ASSERT_ARM`
/// for a proved runtime `TM_ASSERT`).
pub(package) const FACT_SW_DEAD: u32 = 0x10000000;
pub(package) const FACT_ASSERT_ARM: u32 = 0xFE;
pub(package) const FACT_DFLT_ARM: u32 = 0xFF;
/// Proved non-wrapping unsigned arithmetic (`RV_BINARY`/`RV_UNARY` rvalue index).
pub(package) const FACT_ARITH_NUW: u32 = 0x20000000;
/// Proved non-wrapping signed arithmetic (`RV_BINARY`/`RV_UNARY` rvalue index).
pub(package) const FACT_ARITH_NSW: u32 = 0x30000000;
/// Proved exact division (`a % b == 0`, `RV_BINARY` rvalue index).
pub(package) const FACT_DIV_EXACT: u32 = 0x40000000;
/// Body-level proved flags (`BF_*` in low bits).
pub(package) const FACT_BODY_FLAGS: u32 = 0x50000000;
pub(package) const BF_TOTAL: u8 = 1; // proved panic-free and finite-terminating
/// Proved IEEE-754 float facts on a parameter local (`(ff << 24) | local`) or rvalue (`(ff << 24) | rv`).
pub(package) const FACT_FLOAT_LOCAL: u32 = 0x60000000;
pub(package) const FACT_FLOAT_RV: u32 = 0x70000000;
pub(package) const FF_NONNAN: u32 = 1;
pub(package) const FF_FINITE: u32 = 2;
pub(package) const FF_NONNEG: u32 = 4;
pub(package) const FF_NONEG0: u32 = 8;

/// Prover-discharged flags on `Rvalue.pflags`.
pub(package) const RVF_NUW: u8 = 1;
pub(package) const RVF_NSW: u8 = 2;
pub(package) const RVF_EXACT: u8 = 4;
pub(package) const RVF_F_NONNAN: u8 = 8;
pub(package) const RVF_F_FINITE: u8 = 16;
pub(package) const RVF_F_NONNEG: u8 = 32;
pub(package) const RVF_F_NONEG0: u8 = 64;

/// Core-IR return-summary seed flags (`CoreBody.ret_flags`, matching `lir::ir::RET_*`).
pub(package) const CRET_NONNULL: u16 = 1;
pub(package) const CRET_BOOL: u16 = 2;
pub(package) const CRET_RANGE: u16 = 4;
pub(package) const CRET_F_NONNAN: u16 = 32;
pub(package) const CRET_F_FINITE: u16 = 64;
pub(package) const CRET_F_NONNEG: u16 = 128;
pub(package) const CRET_F_NONEG0: u16 = 256;

/// Struct invariant field fact kinds (`FieldFact.kind`).
pub(package) const FFK_FIELD_CMP_FIELD: u8 = 1; // param.f1 <op> param.f2
pub(package) const FFK_FIELD_CMP_CONST: u8 = 2; // param.f1 <op> val
pub(package) const FFK_FIELD_REM_ZERO: u8 = 3; // param.f1 % val == 0
pub(package) const FFK_FIELD_NONNULL: u8 = 4; // param.f1 != null
pub(package) const FFK_FIELD_LE_DIV_TPARAM: u8 = 5; // param.f1 <= val / sizeof(T_param[f2]) when sizeof != 0

/// A pure relational/range/nonnull/divisibility fact extracted from a parameter's proved struct
/// `invariant` method for LIR lowering (`Body.field_ranges`/`field_rels` or `O_ASSUME`).
/// `sub1`/`sub2` hold a second-level nested field index (`self.f1.sub1`), or `IR_NONE` for direct fields.
@derive(Copy)
pub(package) struct FieldFact {
    pub(package) param: u32, // CoreBody parameter local index
    pub(package) f1: u32, // first struct field index
    pub(package) sub1: u32, // nested field index under `f1` (IR_NONE: direct field)
    pub(package) f2: u32, // second struct field index (FFK_FIELD_CMP_FIELD)
    pub(package) sub2: u32, // nested field index under `f2` (IR_NONE: direct field)
    pub(package) op: u8, // tt::TokenType comparison operator
    pub(package) kind: u8, // FFK_*
    pub(package) val: u64, // constant (FFK_FIELD_CMP_CONST / FFK_FIELD_REM_ZERO)
}

/// Proved std container bounds-checked call shapes (`ir::inline::std_bounds_kind`), shared by
/// `ir/inline.spc`, `lir/lower.spc`, and `emit/cemit.spc`.
pub(package) const SBK_NONE: u8 = 0;
pub(package) const SBK_ELEM_PTR: u8 = 1; // Vector::{index,index_mut,at}, Slice/SliceMut::{index,at,get,index_mut}, str::index
pub(package) const SBK_ARR_ELEM_PTR: u8 = 2; // Array::{index,index_mut,at}
pub(package) const SBK_STR_BYTE_AT: u8 = 3; // str::byte_at
pub(package) const SBK_STR_SLICE: u8 = 4; // str::slice
pub(package) const SBK_RANGE_SLICE: u8 = 5; // Vector/Slice/SliceMut/str::index_range[_mut]
pub(package) const SBK_ARR_RANGE_SLICE: u8 = 6; // Array::index_range[_mut]
pub(package) const SBK_ELEM_SET: u8 = 7; // Vector::set
pub(package) const SBK_SLICE_SET: u8 = 8; // SliceMut::set (self by value)
pub(package) const SBK_ARR_SET: u8 = 9; // Array::set

/// The PROVEN twin of check intrinsic `c` (`c` itself for a proven one).
pub(package) const fn proven_twin(c: u8) u8 {
    return if c == IN_BOUNDS {
        IN_BOUNDS_PROVEN
    } else if c == IN_RANGE_BOUNDS {
        IN_RANGE_BOUNDS_PROVEN
    } else if c == IN_BOUNDS_GROUP {
        IN_BOUNDS_GROUP_PROVEN
    } else {
        c
    };
}

/// True for the six safe-access check intrinsics.
pub(package) const fn is_check(c: u8) bool {
    return c == IN_BOUNDS || c == IN_BOUNDS_PROVEN || c == IN_BOUNDS_GROUP || c == IN_BOUNDS_GROUP_PROVEN || c == IN_RANGE_BOUNDS || c == IN_RANGE_BOUNDS_PROVEN;
}

/// Operand count of a check intrinsic: element checks take (index, len); range and group checks
/// take (start, end, len) / (index, len, width).
pub(package) const fn check_arity(c: u8) u32 {
    if c == IN_BOUNDS || c == IN_BOUNDS_PROVEN {
        return 2;
    }
    return 3;
}

// Field order packs to 24 bytes (kind/c share the item's tail padding); bodies hold one record
// per expression, so the two byte flags sit last.
@derive(Copy)
pub(package) struct Rvalue {
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) target: TypeId, // result type
    pub(package) item: DefId, // selected method/decl when the kind carries one
    pub(package) kind: u8,
    pub(package) c: u8,
    pub(package) pflags: u8, // RVF_* prover-discharged arithmetic/float flags (uses trailing pad)
}

/// Whether rvalue `r` is a comparison of a type parameter's values (an RV_BINARY whose item the lowering
/// set): the type's `Eq` and `Ord`, which for `f32` and `f64` compare the total order of the encodings.
pub(package) const fn generic_cmp(r: &Rvalue) bool {
    return r.kind == RV_BINARY && r.item.node != NODE_NONE;
}

/// An Rvalue that selects no item.
pub(package) const fn rv(kind: u8, a: u32, b: u32, c: u8, target: TypeId) Rvalue {
    return Rvalue {
        a: a,
        b: b,
        target: target,
        item: DefId { module: 0, node: NODE_NONE },
        kind: kind,
        c: c,
        pflags: 0,
    };
}

/// Statement kinds.
pub(package) const ST_ASSIGN: u8 = 0; // place = rvalue
pub(package) const ST_STORAGE_LIVE: u8 = 1; // a = LocalId
pub(package) const ST_STORAGE_DEAD: u8 = 2; // a = LocalId

@derive(Copy)
pub(package) struct Statement {
    pub(package) kind: u8,
    pub(package) place: PlaceId,
    pub(package) rvalue: RvalueId,
    pub(package) a: u32,
    pub(package) span: tok::Span,
}

/// Terminator kinds.
pub(package) const TM_GOTO: u8 = 0; // t0 = successor
pub(package) const TM_SWITCH: u8 = 1; // a = discriminant OperandId; values/targets in switch pool; t0 = otherwise
pub(package) const TM_CALL: u8 = 2; // callee item or fn-value operand; args in operand range; t0 = normal
pub(package) const TM_RETURN: u8 = 3; // args_len = RET_CANCEL marks a cancellation return (zero-valued, unread)

/// TM_RETURN.args_len value marking a cancellation-edge return: the frame's cleanup already ran and
/// the caller (itself unwinding) never reads the value, so the backend spells a zero literal.
pub(package) const RET_CANCEL: u32 = 1;
pub(package) const TM_DROP: u8 = 4; // place; t0 = successor
pub(package) const TM_ASSERT: u8 = 5; // a = condition OperandId; t0 = success
pub(package) const TM_UNREACHABLE: u8 = 6;
/// `Terminator.sw_len` marker on `TM_ASSERT` (with `args_len == 0`) for an explicit `calc` step;
/// disjoint from runtime `assert_eq`/`assert_ne`/`assert_no_alloc` flavors (`0..5`, `args_len == 4`).
pub(package) const ASSERT_CALC_STEP: u32 = 16;

/// Verified intrinsic calls (Terminator.intr): a TM_CALL of the extern C memory or atomic routine the
/// kind names, with the routine's arity and a pointer or reference first argument (CI_FENCE takes
/// none). Analyses read the exact effect from the kind; the call itself stays an ordinary call.
/// Append-only.
pub(package) const CI_NONE: u8 = 0;
pub(package) const CI_MEMCPY: u8 = 1;
pub(package) const CI_MEMMOVE: u8 = 2;
pub(package) const CI_MEMSET: u8 = 3;
pub(package) const CI_ATOMIC_LOAD: u8 = 4; // `__sc_atomic_load_<T>(p, order)`
pub(package) const CI_ATOMIC_STORE: u8 = 5; // `__sc_atomic_store_<T>(p, v, order)`
pub(package) const CI_ATOMIC_RMW: u8 = 6; // `__sc_atomic_{swap,add,sub,and,or,xor}_<T>(p, v, order)`
pub(package) const CI_ATOMIC_CAS: u8 = 7; // `__sc_atomic_cas_<T>(p, expected, desired, weak, success, failure)`
pub(package) const CI_FENCE: u8 = 8; // `__sc_atomic_fence(order)`

/// The intrinsic kind an extern function named `name` is, or CI_NONE.
pub(package) const fn ci_of_name(name: str) u8 {
    if name == "memcpy" {
        return CI_MEMCPY;
    }
    if name == "memmove" {
        return CI_MEMMOVE;
    }
    if name == "memset" {
        return CI_MEMSET;
    }
    if !name.starts_with("__sc_atomic_") {
        return CI_NONE;
    }
    let op = name.slice(12, name.len());
    if op == "fence" {
        return CI_FENCE;
    }
    if op.starts_with("load_") {
        return CI_ATOMIC_LOAD;
    }
    if op.starts_with("store_") {
        return CI_ATOMIC_STORE;
    }
    if op.starts_with("cas_") {
        return CI_ATOMIC_CAS;
    }
    if op.starts_with("swap_") || op.starts_with("add_") || op.starts_with("sub_") || op.starts_with("and_") || op.starts_with(
        "or_",
    ) || op.starts_with("xor_") {
        return CI_ATOMIC_RMW;
    }
    return CI_NONE;
}

/// The argument count of intrinsic kind `k` (0 for CI_NONE).
pub(package) const fn ci_arity(k: u8) u32 {
    if k == CI_MEMCPY || k == CI_MEMMOVE || k == CI_MEMSET || k == CI_ATOMIC_STORE || k == CI_ATOMIC_RMW {
        return 3;
    }
    if k == CI_ATOMIC_LOAD {
        return 2;
    }
    if k == CI_ATOMIC_CAS {
        return 6;
    }
    if k == CI_FENCE {
        return 1;
    }
    return 0;
}

/// The printed name of intrinsic kind `k`.
pub(package) const fn ci_name(k: u8) str<'static> {
    if k == CI_MEMCPY {
        return "memcpy";
    }
    if k == CI_MEMMOVE {
        return "memmove";
    }
    if k == CI_MEMSET {
        return "memset";
    }
    if k == CI_ATOMIC_LOAD {
        return "atomic_load";
    }
    if k == CI_ATOMIC_STORE {
        return "atomic_store";
    }
    if k == CI_ATOMIC_RMW {
        return "atomic_rmw";
    }
    if k == CI_ATOMIC_CAS {
        return "atomic_cas";
    }
    if k == CI_FENCE {
        return "fence";
    }
    return "none";
}

// Field order leaves no interior padding: 68 bytes, the three byte fields in the tail.
@derive(Copy)
pub(package) struct Terminator {
    pub(package) a: u32, // per kind (see above)
    pub(package) args_start: u32, // TM_CALL: argument operand range
    pub(package) args_len: u32,
    pub(package) dests_start: u32, // TM_CALL: destination place range (multi-return)
    pub(package) dests_len: u32,
    pub(package) sw_start: u32, // TM_SWITCH: (value, target) pair range in switch pool
    pub(package) sw_len: u32,
    pub(package) t0: BlockId, // primary successor (goto/normal/success/otherwise)
    pub(package) targs_start: u32, // TM_CALL: the checker's bound generic arguments (CoreBody.targ_pool)
    pub(package) targs_len: u32,
    pub(package) callee: DefId, // TM_CALL resolved target; node == NODE_NONE for fn-value calls (a = operand)
    // TM_CALL of a generic interface's method through a bound: `dyn I<args>` naming the conformance
    // each instance dispatches to (`BoundCall`); TYPE_NONE otherwise.
    pub(package) iface: TypeId,
    // TM_CALL of an interface's associated function through a type parameter (`T::count()`,
    // `Self::make()` in a default body): the implementor, the parameter itself; TYPE_NONE otherwise.
    pub(package) recv: TypeId,
    pub(package) span: tok::Span,
    pub(package) kind: u8,
    pub(package) is_variadic: bool,
    pub(package) intr: u8, // TM_CALL: a CI_* verified intrinsic kind, CI_NONE otherwise
    pub(package) proved: u8, // TM_CALL: a CP_* prover fact stamped before inlining/emission
}
static_assert(sizeof(Terminator) == 68, "Terminator stays 68 bytes: intr and proved sit in the tail padding");

/// A terminator of `kind` with no operands and no successor.
pub(package) const fn term0(kind: u8, sp: tok::Span) Terminator
    ensures |r| r.kind == kind
{
    return Terminator {
        kind: kind,
        a: IR_NONE,
        args_start: 0,
        args_len: 0,
        dests_start: 0,
        dests_len: 0,
        sw_start: 0,
        sw_len: 0,
        t0: IR_NONE,
        callee: DefId { module: 0, node: NODE_NONE },
        iface: TYPE_NONE,
        recv: TYPE_NONE,
        targs_start: 0,
        targs_len: 0,
        is_variadic: false,
        intr: CI_NONE,
        proved: CP_NONE,
        span: sp,
    };
}

/// A goto to `to`.
pub(package) const fn goto_term(to: BlockId, sp: tok::Span) Terminator {
    let mut t = term0(TM_GOTO, sp);
    t.t0 = to;
    return t;
}

/// One basic block: a statement range plus exactly one terminator.
@derive(Copy)
pub(package) struct BasicBlock {
    pub(package) stmt_start: u32,
    pub(package) stmt_len: u32,
    pub(package) term: Terminator,
    pub(package) sealed: bool, // terminator present (the verifier rejects unsealed blocks)
}
static_assert(sizeof(BasicBlock) == 80, "BasicBlock stays 80 bytes");

/// A contract check the lowering placed: block `pred` jumps to `chain`, whose blocks evaluate one
/// clause and end in the `TM_ASSERT` of block `check`, which continues at `cont`. The chain's blocks
/// are [`chain`, `cont`), and nothing else enters them, so skipping the check is one jump: `pred` to
/// `cont` (`skip_contracts`).
pub(package) struct ContractSite {
    pub(package) pred: BlockId,
    pub(package) chain: BlockId,
    pub(package) check: BlockId,
    pub(package) cont: BlockId,
    pub(package) clause: u32, // the index in the owner module's `Ast::contracts`
    pub(package) kind: u32, // the clause's `CT_*`
    pub(package) value: OperandId, // a `decreases` measure's operand; IR_NONE for a condition
}

/// A `for` loop over a range written in place whose binding the body cannot assign: at `head`, the
/// binding `ind` holds the start (on entry) or a value at most the end, place `end_pl` or constant
/// `end_k` (IR_NONE both: an open range), since each step runs only below the end. The prover reads it
/// as the loop's own invariant; nothing else does.
pub(package) struct RangeLoop {
    pub(package) head: BlockId,
    pub(package) ind: LocalId,
    pub(package) end_pl: PlaceId,
    pub(package) end_k: ConstId,
}

/// A quantifier (`forall i in lo..hi { E }`, `exists ..`): a loop over the range that `-fcontract-checks`
/// runs, from `entry` (entered only from the block before it) to `exit`; its blocks are [entry, exit).
/// `E`'s value is computed from `body` to `check`, whose switch reads it; `var` is the binding, `lo`
/// and `hi` the bounds' operands (read before `entry`), `result` the place of the `bool`. The prover
/// never walks the loop: it reads the quantifier from this record.
pub(package) struct QuantSite {
    pub(package) entry: BlockId,
    pub(package) body: BlockId,
    pub(package) check: BlockId,
    pub(package) exit: BlockId,
    pub(package) var: LocalId,
    pub(package) lo: OperandId,
    pub(package) hi: OperandId,
    pub(package) result: PlaceId,
    pub(package) flags: u32, // QF_*
}
pub(package) const QF_EXISTS: u32 = 1;
pub(package) const QF_INCLUSIVE: u32 = 2;
/// Sentinel local id in `CoreBody.entry_ranges` for a proved `ensures` range on return local 0.
pub(package) const RET_RANGE_LOCAL: u32 = 0x7FFFFFFF;
/// Sentinel local id in `CoreBody.entry_rels` / `entry_field_rels` for return local 0 (`ensures`).
pub(package) const REL_RET_LOCAL: u32 = 0xFFFFFF;
/// Relational operator codes packed into `CoreBody.entry_rels` (`p1 << 36 | p2 << 12 | sg << 8 | op`).
pub(package) const REL_EQ: u64 = 0;
pub(package) const REL_NE: u64 = 1;
pub(package) const REL_LT: u64 = 2;
pub(package) const REL_LE: u64 = 3;
/// Bit layout of `CoreBody.entry_field_rels`:
/// `(is_f1 << 62) | (id1 << 38) | (is_f2 << 37) | (id2 << 13) | (sg << 8) | REL_*`.
pub(package) const FREL_L_FIELD: u64 = 1u64 << 62;
pub(package) const FREL_L_SHIFT: u64 = 38;
pub(package) const FREL_R_FIELD: u64 = 1u64 << 37;
pub(package) const FREL_R_SHIFT: u64 = 13;
pub(package) const FREL_ID_MASK: u64 = 0xFFFFFF;
/// Tag bits in the low 32 bits of a prover fact (`kept_idx << 32 | payload`).

/// Mark in `bits` (one per block of `b`) the blocks of contract site `s` using `stack` as scratch:
/// those its chain reaches before its continuation. The drop elaboration appends the blocks of a
/// chain's drops at the body's end, so they need not lie in `[s.chain, s.cont)`. Each block enters
/// once.
pub(package) fn site_mark_with(b: &CoreBody, s: ContractSite, bits: &mut Vector<u64>, stack: &mut Vector<u32>) {
    let mut x = s.chain;
    while x != s.cont && x as usize < b.blocks_len() && !in_blocks(bits, x) {
        bits.set(x as usize / 64, bits[x as usize / 64] | 1u64 << (x % 64) as u64);
        let t = b.block(x).term;
        if t.kind == TM_SWITCH {
            stack.clear_copy();
            for k in t.sw_start..t.sw_start + t.sw_len {
                stack.push(b.switch_pair(k as usize) as u32);
            }
            if t.t0 != IR_NONE {
                stack.push(t.t0);
            }
            while let Some(y) = stack.pop() {
                if y == s.cont || y as usize >= b.blocks_len() || in_blocks(bits, y) {
                    continue;
                }
                bits.set(y as usize / 64, bits[y as usize / 64] | 1u64 << (y % 64) as u64);
                let yt = b.block(y).term;
                if yt.kind == TM_SWITCH {
                    for k in yt.sw_start..yt.sw_start + yt.sw_len {
                        stack.push(b.switch_pair(k as usize) as u32);
                    }
                }
                if yt.kind != TM_RETURN && yt.kind != TM_UNREACHABLE && yt.t0 != IR_NONE {
                    stack.push(yt.t0);
                }
            }
            return;
        }
        if t.kind == TM_RETURN || t.kind == TM_UNREACHABLE || t.t0 == IR_NONE {
            return;
        }
        x = t.t0;
    }
}

/// Mark in `bits` (one per block of `b`) the blocks of contract site `s`: those its chain reaches
/// before its continuation. Walks straight-line chains without allocating; uses a stack on switches.
pub(package) fn site_mark(b: &CoreBody, s: ContractSite, bits: &mut Vector<u64>) {
    let mut stack = Vector::<u32>::new();
    site_mark_with(b, s, bits, &mut stack);
}

/// Whether block `blk` is in set `bits` (`ghost_blocks`).
pub(package) const fn in_blocks(bits: &Vector<u64>, blk: u32) bool {
    return (blk / 64) as usize < bits.len() && (bits[(blk / 64) as usize] >> (blk % 64) as u64 & 1u64) != 0;
}

/// Whether a contract site of kind `k` is ghost code in a body: no build runs it.
pub(package) const fn is_ghost_site(k: u32) bool {
    return k == CT_ASSERT || k == CT_GHOST || k == CT_OLD || k == CT_STATIC || k == CT_CALC || is_calc_step(k);
}

/// One lowered body. All ranges index the body-local pools below; nothing points at another body.
pub(package) struct CoreBody {
    pub(package) owner: DefId, // the function/const decl this body lowers
    pub(package) module: ModuleId,
    pub(package) args: u32,
    pub(package) returns: u32,
    pub(package) is_generic: bool, // generic bodies may carry symbolic types (verifier rule 15)
    /// The body contains an UNEXPANDED reflection binder (`inline for .. in fields(..)` whose
    /// owner stayed symbolic): instances must RE-LOWER with the demand env, never share this body.
    pub(package) has_reflect: bool,
    /// A vector index list names a generic parameter (`SIMD_SWIZZLE`/`SIMD_SHUFFLE` with no
    /// `simd_aux` record): instances re-lower with the demand env as for `has_reflect`, and the
    /// inliner re-lowers the callee under each call's bindings.
    pub(package) has_lists: bool,
    /// The body holds a float's unchecked conversion (CAST_UNCHECKED), whose precondition the prover
    /// proves as a call's `requires`.
    pub(package) has_unchecked: bool,
    /// The body contains an unfolded `sizeof(T) <op> <const>` branch: instances re-lower with the
    /// demand env so the untaken side (a ZST container path or its material twin) never emits.
    pub(package) has_zst_cond: bool,
    // Some `let x: T;` declared a local without a value: only then can a use-before-init exist,
    // so bodies without it (and without moves) skip the move/init dataflow outright.
    pub(package) has_uninit_decl: bool,
    /// Drop elaboration ran on this body (`ir::drops`): every scheduled drop is a `TM_DROP`
    /// terminator and the guarded ones read their flag temps. The borrow pass elaborates every
    /// body it keeps; emission elaborates only the bodies it lowers itself.
    pub(package) elaborated: bool,
    /// The pre-elaboration size passed the inliner's callee limits (`ir::inline`): the vet reads
    /// this bit so an elaborated callee is judged by the shape the limits were tuned for.
    pub(package) inline_size_ok: bool,
    /// The owner is a std decl that runs user code only through bound dispatch
    /// (`Package::co_inst_on`): an instance prints its preemption ticks only when a binding names
    /// a type whose methods can be user code.
    pub(package) inst_ticks: bool,
    /// The blocks and the chunks the counted-loop lowering added (`chunk_open`: one block per
    /// counted loop; `chunk_close`: two blocks, two statements and two locals per chunk): the
    /// inliner's size gate leaves them out.
    pub(package) count_blocks: u32,
    pub(package) chunks: u32,
    /// The blocks, statements and locals the contract checks added (`contracts`): the inliner's size
    /// gate leaves them out, so a build that skips the checks inlines as it would without them.
    pub(package) contract_blocks: u32,
    pub(package) contract_stmts: u32,
    pub(package) contract_locals: u32,
    a: CoreArena,
    pub(package) targ_pool: Vector<TypeId>, // generic-argument ranges for calls and item constants
    // Bit per operand: this OP_MOVE is a USER consumption (let/return/argument/aggregate/assign
    // positions the walk's move rules check) -- pattern binds, downcasts, and spills stay unmarked.
    pub(package) user_moves: Vector<u64>,
    pub(package) asms: Vector<AsmRec>,
    pub(package) asm_spans: Vector<tok::Span>,
    /// The bytes of the CK_BYTES constants.
    pub(package) bytes: Vector<u8>,
    /// RV_SIMD index lists (`item.node` is the start): the length, then the lane indexes four `u8` per
    /// word, low byte first.
    pub(package) simd_aux: Vector<u32>,
    /// The calls the inliner replaced whose callee instance holds a per-instantiation
    /// `static_assert`: the emitter still demands each instance, so the assert still runs.
    pub(package) demands: Vector<Terminator>,
    /// The blocks whose `TM_GOTO` replaced a call of the body's function to itself (`ir::tailcall`):
    /// the unbounded-recursion check reads each one as that call (`ir::recursion`).
    pub(package) tail_jumps: Vector<BlockId>,
    /// The contract checks, in lowering order.
    pub(package) contracts: Vector<ContractSite>,
    /// The counted range loops, in lowering order.
    pub(package) ranges: Vector<RangeLoop>,
    /// The quantifiers, in lowering order (an inner one after its outer one).
    pub(package) quants: Vector<QuantSite>,
    /// The ranges of integer parameters each proved `requires` of a skipped check states
    /// (`skip_contracts`): three words each, `local << 1 | signed`, then the least and the greatest
    /// value in the parameter's width (signed ones sign-extended). The LIR's entry ranges.
    pub(package) entry_ranges: Vector<u64>,
    /// Pairwise integer parameter relations proved by skipped `requires` / `ensures`
    /// (`p1 << 36 | p2 << 12 | sg << 8 | REL_*`; `REL_RET_LOCAL` names return local 0).
    pub(package) entry_rels: Vector<u64>,
    /// Proved non-null pointer bits from skipped `requires p != null` / `ensures |r| r != null`:
    /// bit 0 = return local 0, bit `1 + (p - returns)` = parameter local `p` (`p - returns < 63`).
    pub(package) entry_nonnull: u64,
    /// Proved entry integer ranges on parameter struct/slice fields (`requires s.len > 0`, etc.):
    /// three words each, `place_id << 1 | signed`, `lo`, `hi`.
    pub(package) entry_field_ranges: Vector<u64>,
    /// Proved entry/return integer relations involving at least one parameter struct/slice field:
    /// `(is_f1 << 62) | (id1 << 38) | (is_f2 << 37) | (id2 << 13) | (sg << 8) | REL_*`.
    pub(package) entry_field_rels: Vector<u64>,
    /// Prover-discharged body flags (`BF_*`, e.g. `BF_TOTAL`).
    pub(package) body_flags: u8,
    /// Proved `ensures` return-value summary flags (`CRET_*`).
    pub(package) ret_flags: u16,
    /// Proved `ensures` parameter-relative return fact (`0` or `(lir_cond + 1) << 16 | param_idx`).
    pub(package) ret_rel: u32,
    /// Proved `ensures` signed return range `[ret_lo, ret_hi]` when `CRET_RANGE` is set.
    pub(package) ret_lo: i64,
    pub(package) ret_hi: i64,
    /// Proved IEEE-754 float flags per parameter local: `(ff << 24) | local`.
    pub(package) float_params: Vector<u32>,
    /// Parameter bitmask (first 64 params) proved non-aliasing via `owns` in `requires`.
    pub(package) noalias_params: u64,
    /// Pure field facts extracted from parameter struct invariants for entry `O_ASSUME` lowering.
    pub(package) field_facts: Vector<FieldFact>,
    pub(package) entry: BlockId,
}

// An exact-capacity copy of `v` (a kept body never grows).
fn exact<T: Copy>(v: &Vector<T>) Vector<T>
    panics if v.view().len() > Vector::<T, Global>::max_len()
    ensures |r| r.view() == v.view()
{
    let mut out = Vector::<T>::with_capacity(v.len());
    out.extend_copy(v);
    return out;
}

const fn remap_locals_vec(v: &mut Vector<LocalDecl>, map: &Vector<TypeId>)
    panics if true
    ensures v.view().len() == old(v.view().len())
{
    for i in 0..v.len()
        invariant v.view().len() == old(v.view().len())
    {
        let mut l = v[i];
        l.ty = pub_map1(map, l.ty);
        v.set(i, l);
    }
}

const fn remap_places_vec(v: &mut Vector<Place>, map: &Vector<TypeId>, nl: usize, nj: usize)
    panics if true
    requires forall q in 0..v.view().len() { place_ok(v.view()[q], nl as int, nj as int) }
    ensures v.view().len() == old(v.view().len())
    ensures forall q in 0..v.view().len() { place_ok(v.view()[q], nl as int, nj as int) }
{
    for i in 0..v.len()
        invariant v.view().len() == old(v.view().len())
        invariant forall q in 0..v.view().len() { place_ok(v.view()[q], nl as int, nj as int) }
    {
        let mut pl = v[i];
        pl.ty = pub_map1(map, pl.ty);
        v.set(i, pl);
    }
}

const fn remap_projs_vec(v: &mut Vector<Projection>, map: &Vector<TypeId>, no: usize)
    panics if true
    requires forall q in 0..v.view().len() { proj_ok(v.view()[q], no as int) }
    ensures v.view().len() == old(v.view().len())
    ensures forall q in 0..v.view().len() { proj_ok(v.view()[q], no as int) }
{
    for i in 0..v.len()
        invariant v.view().len() == old(v.view().len())
        invariant forall q in 0..v.view().len() { proj_ok(v.view()[q], no as int) }
    {
        let mut pj = v[i];
        pj.ty = pub_map1(map, pj.ty);
        v.set(i, pj);
    }
}

const fn remap_opers_vec(v: &mut Vector<Operand>, map: &Vector<TypeId>, nc: usize, np: usize)
    panics if true
    requires forall q in 0..v.view().len() { oper_ok(v.view()[q], nc as int, np as int) }
    ensures v.view().len() == old(v.view().len())
    ensures forall q in 0..v.view().len() { oper_ok(v.view()[q], nc as int, np as int) }
{
    for i in 0..v.len()
        invariant v.view().len() == old(v.view().len())
        invariant forall q in 0..v.view().len() { oper_ok(v.view()[q], nc as int, np as int) }
    {
        let mut o = v[i];
        o.ty = pub_map1(map, o.ty);
        v.set(i, o);
    }
}

const fn remap_consts_vec(v: &mut Vector<Constant>, map: &Vector<TypeId>)
    panics if true
    ensures v.view().len() == old(v.view().len())
{
    for i in 0..v.len()
        invariant v.view().len() == old(v.view().len())
    {
        let mut c = v[i];
        c.ty = pub_map1(map, c.ty);
        v.set(i, c);
    }
}

const fn remap_blocks_vec(
    v: &mut Vector<BasicBlock>,
    map: &Vector<TypeId>,
    ns: usize,
    nb: usize,
    np: usize,
    no: usize,
    nsw: usize,
    nop: usize,
    ndp: usize,
)
    panics if true
    requires forall q in 0..v.view().len() { blk_stmts_ok(v.view()[q], ns as int, nb as int) }
    requires forall q in 0..v.view().len() {
        blk_term_ok(v.view()[q], np as int, no as int, nsw as int, nop as int, ndp as int)
    }
    ensures v.view().len() == old(v.view().len())
    ensures forall q in 0..v.view().len() { blk_stmts_ok(v.view()[q], ns as int, nb as int) }
    ensures forall q in 0..v.view().len() {
        blk_term_ok(v.view()[q], np as int, no as int, nsw as int, nop as int, ndp as int)
    }
{
    for i in 0..v.len()
        invariant v.view().len() == old(v.view().len())
        invariant forall q in 0..v.view().len() {
            blk_stmts_ok(v.view()[q], ns as int, nb as int) && blk_term_ok(
                v.view()[q],
                np as int,
                no as int,
                nsw as int,
                nop as int,
                ndp as int,
            )
        }
    {
        let mut bk = v[i];
        bk.term.iface = pub_map1(map, bk.term.iface);
        bk.term.recv = pub_map1(map, bk.term.recv);
        v.set(i, bk);
    }
}

const fn remap_rvals_vec(v: &mut Vector<Rvalue>, map: &Vector<TypeId>, no: usize, np: usize, nop: usize)
    panics if true
    requires forall q in 0..v.view().len() { rval_op_ok(v.view()[q], no as int, np as int) }
    requires forall q in 0..v.view().len() { rval_ext_ok(v.view()[q], no as int, np as int, nop as int) }
    ensures v.view().len() == old(v.view().len())
    ensures forall q in 0..v.view().len() { rval_op_ok(v.view()[q], no as int, np as int) }
    ensures forall q in 0..v.view().len() { rval_ext_ok(v.view()[q], no as int, np as int, nop as int) }
{
    for i in 0..v.len()
        invariant v.view().len() == old(v.view().len())
        invariant forall q in 0..v.view().len() {
            rval_op_ok(v.view()[q], no as int, np as int) && rval_ext_ok(v.view()[q], no as int, np as int, nop as int)
        }
    {
        let mut r = v[i];
        r.target = pub_map1(map, r.target);
        if r.kind == RV_DYN || r.kind == RV_INTRINSIC && type_payload(r.c) {
            r.b = pub_map1(map, r.b);
        }
        v.set(i, r);
    }
}

extend CoreBody {
    pub(package) spec fn locals_n(self: &Self) int {
        return self.a.locals_n();
    }

    pub(package) spec fn blocks_n(self: &Self) int {
        return self.a.blocks_n();
    }

    pub(package) spec fn stmts_n(self: &Self) int {
        return self.a.stmts_n();
    }

    pub(package) spec fn places_n(self: &Self) int {
        return self.a.places_n();
    }

    pub(package) spec fn projs_n(self: &Self) int {
        return self.a.projs_n();
    }

    pub(package) spec fn operands_n(self: &Self) int {
        return self.a.operands_n();
    }

    pub(package) spec fn rvalues_n(self: &Self) int {
        return self.a.rvalues_n();
    }

    pub(package) spec fn consts_n(self: &Self) int {
        return self.a.consts_n();
    }

    pub(package) spec fn oper_pool_n(self: &Self) int {
        return self.a.oper_pool_n();
    }

    pub(package) spec fn dest_pool_n(self: &Self) int {
        return self.a.dest_pool_n();
    }

    pub(package) spec fn switch_pool_n(self: &Self) int {
        return self.a.switch_pool_n();
    }

    @always_inline
    pub(package) const fn locals_len(self: &Self) usize
        ensures |r| r as int == self.locals_n()
    {
        return self.a.t.locals.len();
    }

    @always_inline
    pub(package) const fn blocks_len(self: &Self) usize
        ensures |r| r as int == self.blocks_n()
    {
        return self.a.t.blocks.len();
    }

    @always_inline
    pub(package) const fn stmts_len(self: &Self) usize
        ensures |r| r as int == self.stmts_n()
    {
        return self.a.t.statements.len();
    }

    @always_inline
    pub(package) const fn places_len(self: &Self) usize
        ensures |r| r as int == self.places_n()
    {
        return self.a.t.places.len();
    }

    @always_inline
    pub(package) const fn projs_len(self: &Self) usize
        ensures |r| r as int == self.projs_n()
    {
        return self.a.t.projections.len();
    }

    @always_inline
    pub(package) const fn operands_len(self: &Self) usize
        ensures |r| r as int == self.operands_n()
    {
        return self.a.t.operands.len();
    }

    @always_inline
    pub(package) const fn rvalues_len(self: &Self) usize
        ensures |r| r as int == self.rvalues_n()
    {
        return self.a.t.rvalues.len();
    }

    @always_inline
    pub(package) const fn consts_len(self: &Self) usize
        ensures |r| r as int == self.consts_n()
    {
        return self.a.t.constants.len();
    }

    @always_inline
    pub(package) const fn oper_pool_len(self: &Self) usize
        ensures |r| r as int == self.oper_pool_n()
    {
        return self.a.t.oper_pool.len();
    }

    @always_inline
    pub(package) const fn dest_pool_len(self: &Self) usize
        ensures |r| r as int == self.dest_pool_n()
    {
        return self.a.t.dest_pool.len();
    }

    @always_inline
    pub(package) const fn switch_pool_len(self: &Self) usize
        ensures |r| r as int == self.switch_pool_n()
    {
        return self.a.t.switch_pool.len();
    }

    @always_inline
    pub(package) const fn place(self: &Self, p: PlaceId) Place
        panics if p as int >= self.places_n()
        ensures |r| r.base as int < self.locals_n() && (r.proj_len == 0 || r.proj_start as int + r.proj_len as int <= self.projs_n())
    {
        return self.a.t.places[p as usize];
    }

    @always_inline
    pub(package) const fn proj(self: &Self, j: ProjId) Projection
        panics if j as int >= self.projs_n()
        ensures |r| r.kind != PJ_INDEX_OP || r.data as int < self.operands_n()
    {
        return self.a.t.projections[j as usize];
    }

    @always_inline
    pub(package) const fn operand(self: &Self, o: OperandId) Operand
        panics if o as int >= self.operands_n()
        ensures |r| r.kind == OP_CONST && r.data as int < self.consts_n() || r.kind != OP_CONST && r.data as int < self.places_n()
    {
        return self.a.t.operands[o as usize];
    }

    @always_inline
    pub(package) const fn oper_arg(self: &Self, j: usize) OperandId
        panics if j as int >= self.oper_pool_n()
        ensures |r| r == IR_NONE || r as int < self.operands_n()
    {
        return self.a.t.oper_pool[j];
    }

    @always_inline
    pub(package) const fn dest_arg(self: &Self, j: usize) PlaceId
        panics if j as int >= self.dest_pool_n()
        ensures |r| r == IR_NONE || r as int < self.places_n()
    {
        return self.a.t.dest_pool[j];
    }

    @always_inline
    pub(package) const fn switch_pair(self: &Self, j: usize) u64
        panics if j as int >= self.switch_pool_n()
        ensures |r| (r & 0xFFFFFFFFu64) as int < self.blocks_n()
    {
        return self.a.t.switch_pool[j];
    }

    @always_inline
    pub(package) const fn stmt_ref(self: &Self, s: StmtId) &Statement
        panics if s as int >= self.stmts_n()
    {
        return self.a.t.statements.at(s as usize);
    }

    @always_inline
    pub(package) const fn rvalue_ref(self: &Self, r: RvalueId) &Rvalue
        panics if r as int >= self.rvalues_n()
    {
        return self.a.t.rvalues.at(r as usize);
    }

    @always_inline
    pub(package) const fn block_ref(self: &Self, k: BlockId) &BasicBlock
        panics if k as int >= self.blocks_n()
    {
        return self.a.t.blocks.at(k as usize);
    }

    @always_inline
    pub(package) const fn stmt(self: &Self, s: StmtId) Statement
        panics if s as int >= self.stmts_n()
        ensures |r| (r.kind != ST_ASSIGN || r.place as int < self.places_n() && r.rvalue as int < self.rvalues_n()) && (r.kind != ST_STORAGE_LIVE && r.kind != ST_STORAGE_DEAD || r.a as int < self.locals_n())
    {
        return self.a.t.statements[s as usize];
    }

    @always_inline
    pub(package) const fn local(self: &Self, l: LocalId) LocalDecl
        panics if l as int >= self.locals_n()
    {
        return self.a.t.locals[l as usize];
    }

    @always_inline
    pub(package) const fn constant(self: &Self, c: ConstId) Constant
        panics if c as int >= self.consts_n()
    {
        return self.a.t.constants[c as usize];
    }

    @always_inline
    pub(package) const fn rvalue(self: &Self, r: RvalueId) Rvalue
        panics if r as int >= self.rvalues_n()
        ensures |x| (x.kind != RV_USE && x.kind != RV_UNARY && x.kind != RV_CAST || x.a as int < self.operands_n()) && (x.kind != RV_BINARY && x.kind != RV_REPEAT || x.a as int < self.operands_n() && x.b as int < self.operands_n()) && (x.kind != RV_REF && x.kind != RV_ADDR && x.kind != RV_LEN && x.kind != RV_DISCRIMINANT || x.a as int < self.places_n())
        ensures |x| (x.kind != RV_SLICE || x.a as int < self.places_n() && (x.b == IR_NONE || x.b as int < self.operands_n()) && (x.item.node == IR_NONE || x.item.node as int < self.operands_n())) && (x.kind != RV_AGGREGATE && x.kind != RV_CLOSURE && x.kind != RV_SIMD && (x.kind != RV_INTRINSIC || type_payload(
            x.c,
        )) || x.b == 0 || x.a as int + x.b as int <= self.oper_pool_n())
    {
        let x = self.a.t.rvalues[r as usize];
        assert rval_op_ok(x, self.a.t.operands.view().len(), self.a.t.places.view().len()) by {};

        assert rval_ext_ok(
            x,
            self.a.t.operands.view().len(),
            self.a.t.places.view().len(),
            self.a.t.oper_pool.view().len(),
        ) by {};
        return x;
    }

    @always_inline
    pub(package) const fn block(self: &Self, k: BlockId) BasicBlock
        panics if k as int >= self.blocks_n()
        ensures |bk| (bk.stmt_len == 0 || bk.stmt_start as int + bk.stmt_len as int <= self.stmts_n()) && (bk.term.kind != TM_GOTO && bk.term.kind != TM_DROP && bk.term.kind != TM_ASSERT && bk.term.kind != TM_SWITCH && bk.term.kind != TM_CALL || bk.term.t0 as int < self.blocks_n())
        ensures |bk| (bk.term.kind != TM_DROP || bk.term.a as int < self.places_n()) && (bk.term.kind != TM_ASSERT && bk.term.kind != TM_SWITCH || bk.term.a as int < self.operands_n()) && (bk.term.kind != TM_SWITCH || bk.term.sw_len == 0 || bk.term.sw_start as int + bk.term.sw_len as int <= self.switch_pool_n()) && (bk.term.kind != TM_CALL || (bk.term.a == IR_NONE || bk.term.a as int < self.operands_n()) && (bk.term.args_len == 0 || bk.term.args_start as int + bk.term.args_len as int <= self.oper_pool_n()) && (bk.term.dests_len == 0 || bk.term.dests_start as int + bk.term.dests_len as int <= self.dest_pool_n()))
    {
        let bk = self.a.t.blocks[k as usize];
        assert blk_stmts_ok(bk, self.a.t.statements.view().len(), self.a.t.blocks.view().len()) by {};

        assert blk_term_ok(
            bk,
            self.a.t.places.view().len(),
            self.a.t.operands.view().len(),
            self.a.t.switch_pool.view().len(),
            self.a.t.oper_pool.view().len(),
            self.a.t.dest_pool.view().len(),
        ) by {};
        return bk;
    }

    pub(package) const fn unseal(self: &mut Self) CoreTables {
        return self.a.unseal();
    }

    pub(package) fn reserve_pools(
        self: &mut Self,
        locals: usize,
        blocks: usize,
        statements: usize,
        places: usize,
        projections: usize,
        operands: usize,
        rvalues: usize,
        constants: usize,
        oper_pool: usize,
        dest_pool: usize,
        switch_pool: usize,
    ) {
        self.a.reserve_pools(
            locals,
            blocks,
            statements,
            places,
            projections,
            operands,
            rvalues,
            constants,
            oper_pool,
            dest_pool,
            switch_pool,
        );
    }

    pub(package) const fn seal(self: &mut Self, t: CoreTables)
        panics if true
    {
        self.a = CoreArena::seal(t);
    }

    pub(package) fn seal_from(self: &mut Self, t: &mut CoreTables)
        panics if true
    {
        self.a = CoreArena::seal(replace(t, CoreTables::empty()));
    }

    pub(package) const fn set_term_proved(self: &mut Self, bi: BlockId, p: u8)
        panics if bi as int >= self.blocks_n()
        ensures self.blocks_n() == old(self.blocks_n()) && self.rvalues_n() == old(self.rvalues_n())
    {
        let mut bk = self.a.t.blocks[bi as usize];
        bk.term.proved = p;
        self.a.t.blocks.set(bi as usize, bk);
    }

    pub(package) const fn set_rv_pflag(self: &mut Self, ri: RvalueId, pf: u8)
        panics if ri as int >= self.rvalues_n()
        ensures self.blocks_n() == old(self.blocks_n()) && self.rvalues_n() == old(self.rvalues_n())
    {
        let mut r = self.a.t.rvalues[ri as usize];
        r.pflags |= pf;
        self.a.t.rvalues.set(ri as usize, r);
    }

    pub(package) const fn set_rv_check_proved(self: &mut Self, ri: RvalueId, nc: u8, m: ModuleId)
        panics if true
        ensures self.blocks_n() == old(self.blocks_n()) && self.rvalues_n() == old(self.rvalues_n())
    {
        if ri as usize >= self.a.t.rvalues.len() {
            panic("CoreBody::set_rv_check_proved: out of range");
        }
        let mut r = self.a.t.rvalues[ri as usize];
        if r.kind == RV_INTRINSIC && is_check(r.c) {
            if type_payload(nc) {
                panic("CoreBody::set_rv_check_proved: bad check code");
            }
            assert rval_op_ok(r, self.a.t.operands.view().len(), self.a.t.places.view().len()) by {};

            assert rval_ext_ok(
                r,
                self.a.t.operands.view().len(),
                self.a.t.places.view().len(),
                self.a.t.oper_pool.view().len(),
            ) by {};
            r.c = nc;
            r.item.module = m;
            assert rval_op_ok(r, self.a.t.operands.view().len(), self.a.t.places.view().len()) by {};

            assert rval_ext_ok(
                r,
                self.a.t.operands.view().len(),
                self.a.t.places.view().len(),
                self.a.t.oper_pool.view().len(),
            ) by {};
            self.a.t.rvalues.set(ri as usize, r);
        } else if r.kind == RV_BINARY {
            assert rval_op_ok(r, self.a.t.operands.view().len(), self.a.t.places.view().len()) by {};

            assert rval_ext_ok(
                r,
                self.a.t.operands.view().len(),
                self.a.t.places.view().len(),
                self.a.t.oper_pool.view().len(),
            ) by {};
            r.item.module = m;
            assert rval_op_ok(r, self.a.t.operands.view().len(), self.a.t.places.view().len()) by {};

            assert rval_ext_ok(
                r,
                self.a.t.operands.view().len(),
                self.a.t.places.view().len(),
                self.a.t.oper_pool.view().len(),
            ) by {};
            self.a.t.rvalues.set(ri as usize, r);
        }
    }

    pub(package) const fn set_term(self: &mut Self, bi: BlockId, tm: Terminator)
        panics if true
        ensures self.blocks_n() == old(self.blocks_n())
    {
        if bi as usize >= self.a.t.blocks.len() {
            panic("CoreBody::set_term: block out of range");
        }
        let nb = self.a.t.blocks.len();
        let np = self.a.t.places.len();
        let no = self.a.t.operands.len();
        let nsw = self.a.t.switch_pool.len();
        let nop = self.a.t.oper_pool.len();
        let ndp = self.a.t.dest_pool.len();
        if (tm.kind == TM_GOTO || tm.kind == TM_DROP || tm.kind == TM_ASSERT || tm.kind == TM_SWITCH || tm.kind == TM_CALL) && tm.t0 as usize >= nb {
            panic("CoreBody::set_term: bad target");
        }
        if tm.kind == TM_DROP && tm.a as usize >= np {
            panic("CoreBody::set_term: bad drop place");
        }
        if (tm.kind == TM_ASSERT || tm.kind == TM_SWITCH) && tm.a as usize >= no {
            panic("CoreBody::set_term: bad operand");
        }
        if tm.kind == TM_SWITCH && tm.sw_len != 0 && (tm.sw_start as usize > nsw || tm.sw_len as usize > nsw - tm.sw_start as usize) {
            panic("CoreBody::set_term: bad switch range");
        }
        if tm.kind == TM_CALL {
            if tm.a != IR_NONE && tm.a as usize >= no {
                panic("CoreBody::set_term: bad call operand");
            }
            if tm.args_len != 0 && (tm.args_start as usize > nop || tm.args_len as usize > nop - tm.args_start as usize) {
                panic("CoreBody::set_term: bad call args");
            }
            if tm.dests_len != 0 && (tm.dests_start as usize > ndp || tm.dests_len as usize > ndp - tm.dests_start as usize) {
                panic("CoreBody::set_term: bad call dests");
            }
        }
        let mut bk = self.a.t.blocks[bi as usize];
        assert blk_stmts_ok(bk, self.a.t.statements.view().len(), self.a.t.blocks.view().len()) by {};
        bk.term = tm;
        assert blk_stmts_ok(bk, self.a.t.statements.view().len(), self.a.t.blocks.view().len()) by {};

        assert blk_term_ok(
            bk,
            self.a.t.places.view().len(),
            self.a.t.operands.view().len(),
            self.a.t.switch_pool.view().len(),
            self.a.t.oper_pool.view().len(),
            self.a.t.dest_pool.view().len(),
        ) by {};
        self.a.t.blocks.set(bi as usize, bk);
    }

    pub(package) const fn set_block_unreachable(self: &mut Self, bi: BlockId, sp: tok::Span)
        panics if bi as int >= self.blocks_n()
        ensures self.blocks_n() == old(self.blocks_n())
    {
        let bk = BasicBlock { stmt_start: 0, stmt_len: 0, term: term0(TM_UNREACHABLE, sp), sealed: true };
        assert blk_stmts_ok(bk, self.a.t.statements.view().len(), self.a.t.blocks.view().len()) by {};

        assert blk_term_ok(
            bk,
            self.a.t.places.view().len(),
            self.a.t.operands.view().len(),
            self.a.t.switch_pool.view().len(),
            self.a.t.oper_pool.view().len(),
            self.a.t.dest_pool.view().len(),
        ) by {};
        self.a.t.blocks.set(bi as usize, bk);
    }

    pub(package) const fn set_switch_target(self: &mut Self, j: usize, target: BlockId)
        panics if true
        ensures self.blocks_n() == old(self.blocks_n()) && self.switch_pool_n() == old(self.switch_pool_n())
    {
        if j >= self.a.t.switch_pool.len() {
            panic("CoreBody::set_switch_target: out of range");
        }
        let e = self.a.t.switch_pool[j];
        self.set_switch_pair(j, e >> 32 << 32 | target as u64);
    }

    pub(package) const fn set_switch_pair(self: &mut Self, j: usize, pair: u64)
        panics if true
        ensures self.blocks_n() == old(self.blocks_n()) && self.switch_pool_n() == old(self.switch_pool_n())
    {
        if j >= self.a.t.switch_pool.len() || (pair & 0xFFFFFFFFu64) as usize >= self.a.t.blocks.len() {
            panic("CoreBody::set_switch_pair: out of range");
        }
        self.a.t.switch_pool.set(j, pair);
    }

    pub(package) const fn set_rv_c(self: &mut Self, ri: RvalueId, nc: u8)
        panics if true
        ensures self.rvalues_n() == old(self.rvalues_n())
    {
        if ri as usize >= self.a.t.rvalues.len() {
            panic("CoreBody::set_rv_c: out of range");
        }
        let mut r = self.a.t.rvalues[ri as usize];
        assert rval_op_ok(r, self.a.t.operands.view().len(), self.a.t.places.view().len()) by {};

        assert rval_ext_ok(
            r,
            self.a.t.operands.view().len(),
            self.a.t.places.view().len(),
            self.a.t.oper_pool.view().len(),
        ) by {};
        if r.kind == RV_INTRINSIC && !type_payload(nc) && r.b != 0 && (r.a as usize > self.a.t.oper_pool.len() || r.b as usize > self.a.t.oper_pool.len() - r.a as usize) {
            panic("CoreBody::set_rv_c: bad range");
        }
        r.c = nc;
        assert rval_op_ok(r, self.a.t.operands.view().len(), self.a.t.places.view().len()) by {};

        assert rval_ext_ok(
            r,
            self.a.t.operands.view().len(),
            self.a.t.places.view().len(),
            self.a.t.oper_pool.view().len(),
        ) by {};
        self.a.t.rvalues.set(ri as usize, r);
    }

    pub(package) const fn set_rv(self: &mut Self, ri: RvalueId, rv0: Rvalue)
        panics if true
        ensures self.rvalues_n() == old(self.rvalues_n())
    {
        if ri as usize >= self.a.t.rvalues.len() {
            panic("CoreBody::set_rv: out of range");
        }
        let no = self.a.t.operands.len();
        let np = self.a.t.places.len();
        let nop = self.a.t.oper_pool.len();
        if (rv0.kind == RV_USE || rv0.kind == RV_UNARY || rv0.kind == RV_CAST) && rv0.a as usize >= no {
            panic("CoreBody::set_rv: bad unary");
        }
        if (rv0.kind == RV_BINARY || rv0.kind == RV_REPEAT) && (rv0.a as usize >= no || rv0.b as usize >= no) {
            panic("CoreBody::set_rv: bad binary");
        }
        if (rv0.kind == RV_REF || rv0.kind == RV_ADDR || rv0.kind == RV_LEN || rv0.kind == RV_DISCRIMINANT) && rv0.a as usize >= np {
            panic("CoreBody::set_rv: bad place");
        }
        if rv0.kind == RV_SLICE && (rv0.a as usize >= np || rv0.b != IR_NONE && rv0.b as usize >= no || rv0.item.node != IR_NONE && rv0.item.node as usize >= no) {
            panic("CoreBody::set_rv: bad slice");
        }
        if (rv0.kind == RV_AGGREGATE || rv0.kind == RV_CLOSURE || rv0.kind == RV_SIMD || rv0.kind == RV_INTRINSIC && !type_payload(
            rv0.c,
        )) && rv0.b != 0 && (rv0.a as usize > nop || rv0.b as usize > nop - rv0.a as usize) {
            panic("CoreBody::set_rv: bad range");
        }
        assert rval_op_ok(rv0, self.a.t.operands.view().len(), self.a.t.places.view().len()) by {};

        assert rval_ext_ok(
            rv0,
            self.a.t.operands.view().len(),
            self.a.t.places.view().len(),
            self.a.t.oper_pool.view().len(),
        ) by {};
        self.a.t.rvalues.set(ri as usize, rv0);
    }

    pub(package) fn push_place(self: &mut Self, pl: Place) PlaceId
        panics if true
        ensures |r| r as int < self.places_n()
    {
        let nl = self.a.t.locals.len();
        let nj = self.a.t.projections.len();
        let id = self.a.t.places.len();
        if id >= 0xFFFFFFFFusize || pl.base as usize >= nl || pl.proj_len != 0 && (pl.proj_start as usize > nj || pl.proj_len as usize > nj - pl.proj_start as usize) {
            panic("CoreBody::push_place: bad place");
        }
        let mut t = self.a.unseal();
        t.places.push(pl);
        self.a = CoreArena::seal(t);
        return id as PlaceId;
    }

    pub(package) fn replace_operand_const(self: &mut Self, oi: OperandId, c: Constant)
        panics if true
        ensures self.operands_n() == old(self.operands_n()) && self.blocks_n() == old(self.blocks_n())
    {
        if oi as usize >= self.a.t.operands.len() {
            panic("CoreBody::replace_operand_const: out of range");
        }
        let mut t = self.a.unseal();
        let cid = t.constants.len();
        if cid >= 0xFFFFFFFFusize {
            panic("CoreBody::replace_operand_const: const overflow");
        }
        t.constants.push(c);
        let mut o = t.operands[oi as usize];
        o.kind = OP_CONST;
        o.data = cid as u32;
        t.operands.set(oi as usize, o);
        self.a = CoreArena::seal(t);
    }

    pub(package) const fn set_term_a(self: &mut Self, bi: BlockId, oi: OperandId)
        panics if true
        ensures self.blocks_n() == old(self.blocks_n())
    {
        if bi as usize >= self.a.t.blocks.len() {
            panic("CoreBody::set_term_a: out of range");
        }
        let mut tm = self.a.t.blocks[bi as usize].term;
        if tm.kind == TM_DROP {
            panic("CoreBody::set_term_a: drop expects place");
        }
        tm.a = oi;
        self.set_term(bi, tm);
    }

    pub(package) fn push_group_ops(self: &mut Self, iop: u32, lop: u32, w: i64, ut: TypeId) u32
        panics if true
    {
        let mut t = self.a.unseal();
        t.constants.push(
            Constant {
                kind: CK_INT,
                ty: ut,
                val: w,
                raw: tok::Span::empty(),
                item: DefId { module: 0, node: NODE_NONE },
            },
        );
        t.operands.push(Operand { kind: OP_CONST, data: t.constants.len() as u32 - 1, ty: ut });
        let wop = t.operands.len() as u32 - 1;
        let start = t.oper_pool.len() as u32;
        t.oper_pool.push(iop);
        t.oper_pool.push(lop);
        t.oper_pool.push(wop);
        self.a = CoreArena::seal(t);
        return start;
    }

    pub(package) fn push_empty_block(self: &mut Self, tm: Terminator) BlockId
        panics if true
        ensures |r| r as int < self.blocks_n()
    {
        let mut t = self.a.unseal();
        let id = t.blocks.len();
        if id >= 0xFFFFFFFFusize {
            panic("CoreBody::push_empty_block: overflow");
        }
        t.blocks.push(BasicBlock { stmt_start: 0, stmt_len: 0, term: tm, sealed: true });
        self.a = CoreArena::seal(t);
        return id as BlockId;
    }

    /// True when a projection of place `pl` is a deref: the place reaches through a reference.
    pub(package) const fn place_has_deref(self: &Self, pl: PlaceId) bool
        panics if pl as int >= self.places_n()
    {
        return self.deref_past(pl, 0);
    }

    /// True when a projection of place `pl` past its first `n` is a deref: a place `n` projections
    /// long on its path holds a reference the place reaches through.
    pub(package) const fn deref_past(self: &Self, pl: PlaceId, n: u32) bool
        panics if pl as int >= self.places_n()
    {
        let p = self.place(pl);
        let nj = self.projs_len();
        if p.proj_len == 0 {
            return false;
        }
        assert p.proj_start as int + p.proj_len as int <= nj as int by {};
        for i in n..p.proj_len {
            if self.a.t.projections[p.proj_start as usize + i as usize].kind == PJ_DEREF {
                return true;
            }
        }
        return false;
    }

    /// Rewrite every type this body holds through a publication map (`Package::map_type` for the
    /// body's module): locals, places, projections, operands, constants, generic arguments, rvalue
    /// result types and the type payloads of dyn construction and the measuring intrinsics.
    pub(package) fn remap_types(self: &mut Self, map: &Vector<TypeId>)
        panics if true
    {
        self.a.remap_types(map);
        for i in 0..self.targ_pool.len() {
            self.targ_pool[i] = pub_map1(map, self.targ_pool[i]);
        }
        for i in 0..self.demands.len() {
            let tm = self.demands.index_mut(i);
            tm.iface = pub_map1(map, tm.iface);
            tm.recv = pub_map1(map, tm.recv);
        }
    }

    pub(package) const fn new(owner: DefId, module: ModuleId) CoreBody {
        return CoreBody { owner: owner, module: module, a: CoreArena::empty() };
    }

    /// Re-seed for a fresh body, keeping every pool's heap capacity so the next lowering refills
    /// instead of reallocating. Callers that reuse one Lowerer across bodies rely on this.
    pub(package) fn clear(self: &mut Self, owner: DefId, module: ModuleId) {
        self.owner = owner;
        self.module = module;
        self.args = 0;
        self.returns = 0;
        self.is_generic = false;
        self.has_reflect = false;
        self.has_lists = false;
        self.has_unchecked = false;
        self.has_zst_cond = false;
        self.inst_ticks = false;
        self.count_blocks = 0;
        self.chunks = 0;
        self.contract_blocks = 0;
        self.contract_stmts = 0;
        self.contract_locals = 0;
        self.has_uninit_decl = false;
        self.elaborated = false;
        self.inline_size_ok = false;
        let mut t = self.a.unseal();
        t.clear();
        self.a = CoreArena::seal_empty(t);
        self.targ_pool.truncate(0);
        self.user_moves.truncate(0);
        self.asms.truncate(0);
        self.asm_spans.truncate(0);
        self.bytes.truncate(0);
        self.simd_aux.truncate(0);
        self.demands.truncate(0);
        self.tail_jumps.truncate(0);
        self.contracts.truncate(0);
        self.ranges.truncate(0);
        self.quants.truncate(0);
        self.entry_ranges.truncate(0);
        self.entry_rels.truncate(0);
        self.entry_nonnull = 0;
        self.entry_field_ranges.truncate(0);
        self.entry_field_rels.truncate(0);
        self.body_flags = 0;
        self.ret_flags = 0;
        self.ret_rel = 0;
        self.ret_lo = 0;
        self.ret_hi = 0;
        self.float_params.truncate(0);
        self.noalias_params = 0;
        self.field_facts.truncate(0);
        self.entry = 0;
    }

    /// The bytes the body's pools hold (capacity, slack included).
    pub(package) const fn retained_bytes(self: &Self) u64 {
        let mut n = self.a.retained_bytes();
        n += (self.targ_pool.capacity() + self.simd_aux.capacity() + self.tail_jumps.capacity() + self.float_params.capacity()) * 4 + self.contracts.capacity() * sizeof(ContractSite) + self.ranges.capacity() * sizeof(RangeLoop) + self.quants.capacity() * sizeof(QuantSite) + (self.entry_ranges.capacity() + self.entry_rels.capacity() + self.entry_field_ranges.capacity() + self.entry_field_rels.capacity()) * 8 + self.field_facts.capacity() * sizeof(FieldFact);
        n += self.user_moves.capacity() * 8;
        n += self.asms.capacity() * sizeof(AsmRec) + self.asm_spans.capacity() * sizeof(tok::Span);
        n += self.demands.capacity() * sizeof(Terminator) + self.bytes.capacity();
        return n as u64;
    }

    /// An exact-size deep copy: every pool reserves its final length, so a kept body carries no
    /// growth slack and costs one allocation per non-empty pool. The copy leaves out the borrow
    /// pass inputs `has_uninit_decl` and `user_moves`: every reader of them runs before the copy.
    pub(package) fn compact_from(src: &CoreBody) CoreBody
        panics if true
    {
        let mut out = CoreBody::new(src.owner, src.module);
        out.args = src.args;
        out.returns = src.returns;
        out.is_generic = src.is_generic;
        out.has_reflect = src.has_reflect;
        out.has_lists = src.has_lists;
        out.has_unchecked = src.has_unchecked;
        out.has_zst_cond = src.has_zst_cond;
        out.inst_ticks = src.inst_ticks;
        out.count_blocks = src.count_blocks;
        out.chunks = src.chunks;
        out.contract_blocks = src.contract_blocks;
        out.contract_stmts = src.contract_stmts;
        out.contract_locals = src.contract_locals;
        out.elaborated = src.elaborated;
        out.inline_size_ok = src.inline_size_ok;
        out.entry = src.entry;
        out.a = CoreArena::compact_from(&src.a);
        out.targ_pool = exact(&src.targ_pool);
        out.asms = exact(&src.asms);
        out.asm_spans = exact(&src.asm_spans);
        out.bytes = exact(&src.bytes);
        out.simd_aux = exact(&src.simd_aux);
        out.demands = exact(&src.demands);
        out.tail_jumps = exact(&src.tail_jumps);
        out.contracts = exact(&src.contracts);
        out.ranges = exact(&src.ranges);
        out.quants = exact(&src.quants);
        out.entry_ranges = exact(&src.entry_ranges);
        out.entry_rels = exact(&src.entry_rels);
        out.entry_nonnull = src.entry_nonnull;
        out.entry_field_ranges = exact(&src.entry_field_ranges);
        out.entry_field_rels = exact(&src.entry_field_rels);
        out.body_flags = src.body_flags;
        out.ret_flags = src.ret_flags;
        out.ret_rel = src.ret_rel;
        out.ret_lo = src.ret_lo;
        out.ret_hi = src.ret_hi;
        out.float_params = exact(&src.float_params);
        out.noalias_params = src.noalias_params;
        out.field_facts = exact(&src.field_facts);
        return out;
    }

    /// Does the body hold a preemption safepoint (plain or combined)?
    pub(package) const fn has_safepoint(self: &Self) bool {
        for si in 0..self.stmts_len() {
            let s = self.stmt(si as u32);
            if s.kind == ST_ASSIGN {
                let rv = self.rvalue(s.rvalue);
                if rv.kind == RV_INTRINSIC && (rv.c as u32 == IN_SAFEPOINT as u32 || rv.c as u32 == IN_SAFEPOINT_C as u32) {
                    return true;
                }
            }
        }
        return false;
    }
}

// The value of hex digit `c`, or -1.
pub(package) const fn hex_digit(c: u8) i64 {
    if c >= 48 && c <= 57 {
        return c - 48;
    }
    if c >= 97 && c <= 102 {
        return c - 87;
    }
    if c >= 65 && c <= 70 {
        return c - 55;
    }
    return -1;
}

// ---- verified CoreBody arena --------------------------------------------------------------------

pub(package) struct CoreTables {
    pub(package) locals: Vector<LocalDecl>,
    pub(package) blocks: Vector<BasicBlock>,
    pub(package) statements: Vector<Statement>,
    pub(package) places: Vector<Place>,
    pub(package) projections: Vector<Projection>,
    pub(package) operands: Vector<Operand>,
    pub(package) rvalues: Vector<Rvalue>,
    pub(package) constants: Vector<Constant>,
    pub(package) oper_pool: Vector<OperandId>,
    pub(package) dest_pool: Vector<PlaceId>,
    pub(package) switch_pool: Vector<u64>,
}

extend CoreTables {
    pub(package) const fn place_has_deref(self: &Self, pl: PlaceId) bool {
        let p = self.places[pl as usize];
        for i in 0..p.proj_len {
            if self.projections[p.proj_start as usize + i as usize].kind == PJ_DEREF {
                return true;
            }
        }
        return false;
    }
    pub(package) const fn empty() CoreTables
        ensures |r| r.locals.view().len() == 0 && r.blocks.view().len() == 0 && r.statements.view().len() == 0
        ensures |r| r.places.view().len() == 0 && r.projections.view().len() == 0 && r.operands.view().len() == 0
        ensures |r| r.rvalues.view().len() == 0 && r.constants.view().len() == 0 && r.oper_pool.view().len() == 0
        ensures |r| r.dest_pool.view().len() == 0 && r.switch_pool.view().len() == 0
    {
        return CoreTables {
            locals: Vector::<LocalDecl>::new(),
            blocks: Vector::<BasicBlock>::new(),
            statements: Vector::<Statement>::new(),
            places: Vector::<Place>::new(),
            projections: Vector::<Projection>::new(),
            operands: Vector::<Operand>::new(),
            rvalues: Vector::<Rvalue>::new(),
            constants: Vector::<Constant>::new(),
            oper_pool: Vector::<OperandId>::new(),
            dest_pool: Vector::<PlaceId>::new(),
            switch_pool: Vector::<u64>::new(),
        };
    }

    pub(package) fn clear(self: &mut Self)
        ensures self.locals.view().len() == 0 && self.blocks.view().len() == 0 && self.statements.view().len() == 0
        ensures self.places.view().len() == 0 && self.projections.view().len() == 0 && self.operands.view().len() == 0
        ensures self.rvalues.view().len() == 0 && self.constants.view().len() == 0 && self.oper_pool.view().len() == 0
        ensures self.dest_pool.view().len() == 0 && self.switch_pool.view().len() == 0
    {
        self.locals.truncate(0);
        self.blocks.truncate(0);
        self.statements.truncate(0);
        self.places.truncate(0);
        self.projections.truncate(0);
        self.operands.truncate(0);
        self.rvalues.truncate(0);
        self.constants.truncate(0);
        self.oper_pool.truncate(0);
        self.dest_pool.truncate(0);
        self.switch_pool.truncate(0);
    }

    pub(package) fn push_assign(self: &mut Self, place: PlaceId, rv: Rvalue, sp: tok::Span) {
        self.rvalues.push(rv);
        self.statements.push(
            Statement { kind: ST_ASSIGN, place: place, rvalue: self.rvalues.len() as u32 - 1, a: 0, span: sp },
        );
    }

    pub(package) fn assign_local(self: &mut Self, l: LocalId, rv: Rvalue, sp: tok::Span) {
        self.places.push(Place { base: l, proj_start: 0, proj_len: 0, ty: self.locals.at(l as usize).ty });
        self.push_assign(self.places.len() as u32 - 1, rv, sp);
    }

    pub(package) fn assign_local_use(self: &mut Self, l: LocalId, op: OperandId, sp: tok::Span) {
        self.assign_local(l, rv(RV_USE, op, 0, 0, self.locals.at(l as usize).ty), sp);
    }

    pub(package) fn add_local(self: &mut Self, d: LocalDecl) LocalId {
        self.locals.push(d);
        return self.locals.len() as LocalId - 1;
    }

    pub(package) fn add_block(self: &mut Self) BlockId {
        self.blocks.push(
            BasicBlock {
                stmt_start: 0,
                stmt_len: 0,
                term: term0(TM_UNREACHABLE, tok::Span { start: 0, end: 0 }),
                sealed: false,
            },
        );
        return self.blocks.len() as BlockId - 1;
    }
}

spec fn place_ok(pl: Place, nl: int, nj: int) bool {
    return pl.base as int < nl && (pl.proj_len == 0 || pl.proj_start as int + pl.proj_len as int <= nj);
}

spec fn proj_ok(pj: Projection, no: int) bool {
    return pj.kind != PJ_INDEX_OP || pj.data as int < no;
}

spec fn oper_ok(op: Operand, nc: int, np: int) bool {
    return op.kind == OP_CONST && op.data as int < nc || op.kind != OP_CONST && op.data as int < np;
}

spec fn stmt_ok(st: Statement, np: int, nr: int, nl: int) bool {
    return (st.kind != ST_ASSIGN || st.place as int < np && st.rvalue as int < nr) && (st.kind != ST_STORAGE_LIVE && st.kind != ST_STORAGE_DEAD || st.a as int < nl);
}

spec fn rval_op_ok(r: Rvalue, no: int, np: int) bool {
    return (r.kind != RV_USE && r.kind != RV_UNARY && r.kind != RV_CAST || r.a as int < no) && (r.kind != RV_BINARY && r.kind != RV_REPEAT || r.a as int < no && r.b as int < no) && (r.kind != RV_REF && r.kind != RV_ADDR && r.kind != RV_LEN && r.kind != RV_DISCRIMINANT || r.a as int < np);
}

spec fn rval_ext_ok(r: Rvalue, no: int, np: int, nop: int) bool {
    return (r.kind != RV_SLICE || r.a as int < np && (r.b == IR_NONE || r.b as int < no) && (r.item.node == IR_NONE || r.item.node as int < no)) && (r.kind != RV_AGGREGATE && r.kind != RV_CLOSURE && r.kind != RV_SIMD && (r.kind != RV_INTRINSIC || type_payload(
        r.c,
    )) || r.b == 0 || r.a as int + r.b as int <= nop);
}

spec fn blk_stmts_ok(bk: BasicBlock, ns: int, nb: int) bool {
    return (bk.stmt_len == 0 || bk.stmt_start as int + bk.stmt_len as int <= ns) && (bk.term.kind != TM_GOTO && bk.term.kind != TM_DROP && bk.term.kind != TM_ASSERT && bk.term.kind != TM_SWITCH && bk.term.kind != TM_CALL || bk.term.t0 as int < nb);
}

spec fn blk_term_ok(bk: BasicBlock, np: int, no: int, nsw: int, nop: int, ndp: int) bool {
    return (bk.term.kind != TM_DROP || bk.term.a as int < np) && (bk.term.kind != TM_ASSERT && bk.term.kind != TM_SWITCH || bk.term.a as int < no) && (bk.term.kind != TM_SWITCH || bk.term.sw_len == 0 || bk.term.sw_start as int + bk.term.sw_len as int <= nsw) && (bk.term.kind != TM_CALL || (bk.term.a == IR_NONE || bk.term.a as int < no) && (bk.term.args_len == 0 || bk.term.args_start as int + bk.term.args_len as int <= nop) && (bk.term.dests_len == 0 || bk.term.dests_start as int + bk.term.dests_len as int <= ndp));
}

spec fn op_pool_ok(oi: OperandId, no: int) bool {
    return oi == IR_NONE || oi as int < no;
}

spec fn dp_pool_ok(pi: PlaceId, np: int) bool {
    return pi == IR_NONE || pi as int < np;
}

spec fn sw_pool_ok(pair: u64, nb: int) bool {
    return (pair & 0xFFFFFFFFu64) as int < nb;
}

const fn check_places(t: &CoreTables)
    panics if true
    ensures forall p in 0..t.places.view().len() {
        place_ok(t.places.view()[p], t.locals.view().len(), t.projections.view().len())
    }
{
    let nl = t.locals.len();
    let nj = t.projections.len();
    for p in 0..t.places.len()
        invariant forall q in 0..p as int { place_ok(t.places.view()[q], nl as int, nj as int) }
    {
        let pl = t.places.at(p);
        if pl.base as usize >= nl || pl.proj_len != 0 && (pl.proj_start as usize > nj || pl.proj_len as usize > nj - pl.proj_start as usize) {
            panic("CoreArena::seal: bad place");
        }
    }
}

const fn check_projs(t: &CoreTables)
    panics if true
    ensures forall j in 0..t.projections.view().len() { proj_ok(t.projections.view()[j], t.operands.view().len()) }
{
    let no = t.operands.len();
    for j in 0..t.projections.len()
        invariant forall q in 0..j as int { proj_ok(t.projections.view()[q], no as int) }
    {
        let pj = t.projections.at(j);
        if pj.kind == PJ_INDEX_OP && pj.data as usize >= no {
            panic("CoreArena::seal: bad projection");
        }
    }
}

const fn check_opers(t: &CoreTables)
    panics if true
    ensures forall o in 0..t.operands.view().len() {
        oper_ok(t.operands.view()[o], t.constants.view().len(), t.places.view().len())
    }
{
    let nc = t.constants.len();
    let np = t.places.len();
    for o in 0..t.operands.len()
        invariant forall q in 0..o as int { oper_ok(t.operands.view()[q], nc as int, np as int) }
    {
        let op = t.operands.at(o);
        if op.kind == OP_CONST {
            if op.data as usize >= nc {
                panic("CoreArena::seal: bad const operand");
            }
        } else if op.data as usize >= np {
            panic("CoreArena::seal: bad place operand");
        }
    }
}

const fn check_pools(t: &CoreTables)
    panics if true
    ensures forall j in 0..t.oper_pool.view().len() { op_pool_ok(t.oper_pool.view()[j], t.operands.view().len()) }
    ensures forall j in 0..t.dest_pool.view().len() { dp_pool_ok(t.dest_pool.view()[j], t.places.view().len()) }
    ensures forall j in 0..t.switch_pool.view().len() { sw_pool_ok(t.switch_pool.view()[j], t.blocks.view().len()) }
{
    let no = t.operands.len();
    let np = t.places.len();
    let nb = t.blocks.len();
    for j in 0..t.oper_pool.len()
        invariant forall q in 0..j as int { op_pool_ok(t.oper_pool.view()[q], no as int) }
    {
        let oi = t.oper_pool[j];
        if oi != IR_NONE && oi as usize >= no {
            panic("CoreArena::seal: bad oper_pool");
        }
    }
    for j in 0..t.dest_pool.len()
        invariant forall q in 0..j as int { dp_pool_ok(t.dest_pool.view()[q], np as int) }
    {
        let pi = t.dest_pool[j];
        if pi != IR_NONE && pi as usize >= np {
            panic("CoreArena::seal: bad dest_pool");
        }
    }
    for j in 0..t.switch_pool.len()
        invariant forall q in 0..j as int { sw_pool_ok(t.switch_pool.view()[q], nb as int) }
    {
        if (t.switch_pool[j] & 0xFFFFFFFFu64) as usize >= nb {
            panic("CoreArena::seal: bad switch_pool");
        }
    }
}

const fn check_stmts(t: &CoreTables)
    panics if true
    ensures forall s in 0..t.statements.view().len() {
        stmt_ok(t.statements.view()[s], t.places.view().len(), t.rvalues.view().len(), t.locals.view().len())
    }
{
    let np = t.places.len();
    let nr = t.rvalues.len();
    let nl = t.locals.len();
    for s in 0..t.statements.len()
        invariant forall q in 0..s as int { stmt_ok(t.statements.view()[q], np as int, nr as int, nl as int) }
    {
        let st = t.statements.at(s);
        if st.kind == ST_ASSIGN && (st.place as usize >= np || st.rvalue as usize >= nr) {
            panic("CoreArena::seal: bad assign stmt");
        }
        if (st.kind == ST_STORAGE_LIVE || st.kind == ST_STORAGE_DEAD) && st.a as usize >= nl {
            panic("CoreArena::seal: bad storage stmt");
        }
    }
}

const fn check_rvals_op(t: &CoreTables)
    panics if true
    ensures forall r in 0..t.rvalues.view().len() {
        rval_op_ok(t.rvalues.view()[r], t.operands.view().len(), t.places.view().len())
    }
{
    let no = t.operands.len();
    let np = t.places.len();
    for r in 0..t.rvalues.len()
        invariant forall q in 0..r as int { rval_op_ok(t.rvalues.view()[q], no as int, np as int) }
    {
        let rv0 = t.rvalues.at(r);
        if (rv0.kind == RV_USE || rv0.kind == RV_UNARY || rv0.kind == RV_CAST) && rv0.a as usize >= no {
            panic("CoreArena::seal: bad unary rvalue");
        }
        if (rv0.kind == RV_BINARY || rv0.kind == RV_REPEAT) && (rv0.a as usize >= no || rv0.b as usize >= no) {
            panic("CoreArena::seal: bad binary rvalue");
        }
        if (rv0.kind == RV_REF || rv0.kind == RV_ADDR || rv0.kind == RV_LEN || rv0.kind == RV_DISCRIMINANT) && rv0.a as usize >= np {
            panic("CoreArena::seal: bad place rvalue");
        }
    }
}

const fn check_rvals_ext(t: &CoreTables)
    panics if true
    ensures forall r in 0..t.rvalues.view().len() {
        rval_ext_ok(t.rvalues.view()[r], t.operands.view().len(), t.places.view().len(), t.oper_pool.view().len())
    }
{
    let no = t.operands.len();
    let np = t.places.len();
    let nop = t.oper_pool.len();
    for r in 0..t.rvalues.len()
        invariant forall q in 0..r as int { rval_ext_ok(t.rvalues.view()[q], no as int, np as int, nop as int) }
    {
        let rv0 = t.rvalues.at(r);
        if rv0.kind == RV_SLICE && (rv0.a as usize >= np || rv0.b != IR_NONE && rv0.b as usize >= no || rv0.item.node != IR_NONE && rv0.item.node as usize >= no) {
            panic("CoreArena::seal: bad slice rvalue");
        }
        if (rv0.kind == RV_AGGREGATE || rv0.kind == RV_CLOSURE || rv0.kind == RV_SIMD || rv0.kind == RV_INTRINSIC && !type_payload(
            rv0.c,
        )) && rv0.b != 0 && (rv0.a as usize > nop || rv0.b as usize > nop - rv0.a as usize) {
            panic("CoreArena::seal: bad range rvalue");
        }
    }
}

const fn check_blocks_stmts(t: &CoreTables)
    panics if true
    ensures forall k in 0..t.blocks.view().len() {
        blk_stmts_ok(t.blocks.view()[k], t.statements.view().len(), t.blocks.view().len())
    }
{
    let ns = t.statements.len();
    let nb = t.blocks.len();
    for k in 0..nb
        invariant forall q in 0..k as int { blk_stmts_ok(t.blocks.view()[q], ns as int, nb as int) }
    {
        let bk = t.blocks.at(k);
        if bk.stmt_len != 0 && (bk.stmt_start as usize > ns || bk.stmt_len as usize > ns - bk.stmt_start as usize) {
            panic("CoreArena::seal: bad block stmts");
        }
        let tk = bk.term.kind;
        if (tk == TM_GOTO || tk == TM_DROP || tk == TM_ASSERT || tk == TM_SWITCH || tk == TM_CALL) && bk.term.t0 as usize >= nb {
            panic("CoreArena::seal: bad block target");
        }
    }
}

const fn check_blocks_term(t: &CoreTables)
    panics if true
    ensures forall k in 0..t.blocks.view().len() {
        blk_term_ok(
            t.blocks.view()[k],
            t.places.view().len(),
            t.operands.view().len(),
            t.switch_pool.view().len(),
            t.oper_pool.view().len(),
            t.dest_pool.view().len(),
        )
    }
{
    let nb = t.blocks.len();
    let np = t.places.len();
    let no = t.operands.len();
    let nsw = t.switch_pool.len();
    let nop = t.oper_pool.len();
    let ndp = t.dest_pool.len();
    for k in 0..nb
        invariant forall q in 0..k as int {
            blk_term_ok(t.blocks.view()[q], np as int, no as int, nsw as int, nop as int, ndp as int)
        }
    {
        let tm = &t.blocks.at(k).term;
        if tm.kind == TM_DROP && tm.a as usize >= np {
            panic("CoreArena::seal: bad drop place");
        }
        if (tm.kind == TM_ASSERT || tm.kind == TM_SWITCH) && tm.a as usize >= no {
            panic("CoreArena::seal: bad term operand");
        }
        if tm.kind == TM_SWITCH && tm.sw_len != 0 && (tm.sw_start as usize > nsw || tm.sw_len as usize > nsw - tm.sw_start as usize) {
            panic("CoreArena::seal: bad switch range");
        }
        if tm.kind == TM_CALL {
            if tm.a != IR_NONE && tm.a as usize >= no {
                panic("CoreArena::seal: bad call operand");
            }
            if tm.args_len != 0 && (tm.args_start as usize > nop || tm.args_len as usize > nop - tm.args_start as usize) {
                panic("CoreArena::seal: bad call args");
            }
            if tm.dests_len != 0 && (tm.dests_start as usize > ndp || tm.dests_len as usize > ndp - tm.dests_start as usize) {
                panic("CoreArena::seal: bad call dests");
            }
        }
    }
}

pub(package) struct CoreArena
    invariant forall p in 0..self.t.places.view().len() {
        place_ok(self.t.places.view()[p], self.t.locals.view().len(), self.t.projections.view().len())
    }
    invariant forall j in 0..self.t.projections.view().len() {
        proj_ok(self.t.projections.view()[j], self.t.operands.view().len())
    }
    invariant forall o in 0..self.t.operands.view().len() {
        oper_ok(self.t.operands.view()[o], self.t.constants.view().len(), self.t.places.view().len())
    }
    invariant forall j in 0..self.t.oper_pool.view().len() {
        op_pool_ok(self.t.oper_pool.view()[j], self.t.operands.view().len())
    }
    invariant forall j in 0..self.t.dest_pool.view().len() {
        dp_pool_ok(self.t.dest_pool.view()[j], self.t.places.view().len())
    }
    invariant forall j in 0..self.t.switch_pool.view().len() {
        sw_pool_ok(self.t.switch_pool.view()[j], self.t.blocks.view().len())
    }
    invariant forall s in 0..self.t.statements.view().len() {
        stmt_ok(
            self.t.statements.view()[s],
            self.t.places.view().len(),
            self.t.rvalues.view().len(),
            self.t.locals.view().len(),
        )
    }
    invariant forall r in 0..self.t.rvalues.view().len() {
        rval_op_ok(self.t.rvalues.view()[r], self.t.operands.view().len(), self.t.places.view().len())
    }
    invariant forall r in 0..self.t.rvalues.view().len() {
        rval_ext_ok(
            self.t.rvalues.view()[r],
            self.t.operands.view().len(),
            self.t.places.view().len(),
            self.t.oper_pool.view().len(),
        )
    }
    invariant forall k in 0..self.t.blocks.view().len() {
        blk_stmts_ok(self.t.blocks.view()[k], self.t.statements.view().len(), self.t.blocks.view().len())
    }
    invariant forall k in 0..self.t.blocks.view().len() {
        blk_term_ok(
            self.t.blocks.view()[k],
            self.t.places.view().len(),
            self.t.operands.view().len(),
            self.t.switch_pool.view().len(),
            self.t.oper_pool.view().len(),
            self.t.dest_pool.view().len(),
        )
    }
{
    t: CoreTables,
}

lemma copy_places_ok(a: Seq<Place>, b: Seq<Place>, nl: int, nj: int)
    requires a == b && forall p in 0..a.len() { place_ok(a[p], nl, nj) }
    ensures forall p in 0..b.len() { place_ok(b[p], nl, nj) }
{}

lemma copy_projs_ok(a: Seq<Projection>, b: Seq<Projection>, no: int)
    requires a == b && forall j in 0..a.len() { proj_ok(a[j], no) }
    ensures forall j in 0..b.len() { proj_ok(b[j], no) }
{}

lemma copy_opers_ok(a: Seq<Operand>, b: Seq<Operand>, nc: int, np: int)
    requires a == b && forall o in 0..a.len() { oper_ok(a[o], nc, np) }
    ensures forall o in 0..b.len() { oper_ok(b[o], nc, np) }
{}

lemma copy_op_pool_ok(a: Seq<OperandId>, b: Seq<OperandId>, no: int)
    requires a == b && forall j in 0..a.len() { op_pool_ok(a[j], no) }
    ensures forall j in 0..b.len() { op_pool_ok(b[j], no) }
{}

lemma copy_dp_pool_ok(a: Seq<PlaceId>, b: Seq<PlaceId>, np: int)
    requires a == b && forall j in 0..a.len() { dp_pool_ok(a[j], np) }
    ensures forall j in 0..b.len() { dp_pool_ok(b[j], np) }
{}

lemma copy_sw_pool_ok(a: Seq<u64>, b: Seq<u64>, nb: int)
    requires a == b && forall j in 0..a.len() { sw_pool_ok(a[j], nb) }
    ensures forall j in 0..b.len() { sw_pool_ok(b[j], nb) }
{}

lemma copy_stmts_ok(a: Seq<Statement>, b: Seq<Statement>, np: int, nr: int, nl: int)
    requires a == b && forall s in 0..a.len() { stmt_ok(a[s], np, nr, nl) }
    ensures forall s in 0..b.len() { stmt_ok(b[s], np, nr, nl) }
{}

lemma copy_rval_op_ok(a: Seq<Rvalue>, b: Seq<Rvalue>, no: int, np: int)
    requires a == b && forall r in 0..a.len() { rval_op_ok(a[r], no, np) }
    ensures forall r in 0..b.len() { rval_op_ok(b[r], no, np) }
{}

lemma copy_rval_ext_ok(a: Seq<Rvalue>, b: Seq<Rvalue>, no: int, np: int, nop: int)
    requires a == b && forall r in 0..a.len() { rval_ext_ok(a[r], no, np, nop) }
    ensures forall r in 0..b.len() { rval_ext_ok(b[r], no, np, nop) }
{}

lemma copy_blk_stmts_ok(a: Seq<BasicBlock>, b: Seq<BasicBlock>, ns: int, nb: int)
    requires a == b && forall k in 0..a.len() { blk_stmts_ok(a[k], ns, nb) }
    ensures forall k in 0..b.len() { blk_stmts_ok(b[k], ns, nb) }
{}

lemma copy_blk_term_ok(a: Seq<BasicBlock>, b: Seq<BasicBlock>, np: int, no: int, nsw: int, nop: int, ndp: int)
    requires a == b && forall k in 0..a.len() { blk_term_ok(a[k], np, no, nsw, nop, ndp) }
    ensures forall k in 0..b.len() { blk_term_ok(b[k], np, no, nsw, nop, ndp) }
{}

extend CoreArena {
    pub(package) const fn empty() CoreArena {
        return CoreArena { t: CoreTables::empty() };
    }

    pub(package) const fn unseal(self: &mut Self) CoreTables
        ensures |r| r.locals.view().len() == old(self.locals_n()) && r.blocks.view().len() == old(self.blocks_n()) && r.statements.view().len() == old(self.stmts_n()) && r.places.view().len() == old(self.places_n()) && r.projections.view().len() == old(self.projs_n()) && r.operands.view().len() == old(self.operands_n()) && r.rvalues.view().len() == old(self.rvalues_n()) && r.constants.view().len() == old(self.consts_n()) && r.oper_pool.view().len() == old(self.oper_pool_n()) && r.dest_pool.view().len() == old(self.dest_pool_n()) && r.switch_pool.view().len() == old(self.switch_pool_n())
    {
        return replace(&mut self.t, CoreTables::empty());
    }

    pub(package) const fn seal(t: CoreTables) CoreArena
        panics if true
        ensures |r| r.locals_n() == old(t.locals.view().len()) && r.blocks_n() == old(t.blocks.view().len()) && r.stmts_n() == old(t.statements.view().len()) && r.places_n() == old(t.places.view().len()) && r.projs_n() == old(t.projections.view().len()) && r.operands_n() == old(t.operands.view().len()) && r.rvalues_n() == old(t.rvalues.view().len()) && r.consts_n() == old(t.constants.view().len()) && r.oper_pool_n() == old(t.oper_pool.view().len()) && r.dest_pool_n() == old(t.dest_pool.view().len()) && r.switch_pool_n() == old(t.switch_pool.view().len())
    {
        check_places(&t);
        check_projs(&t);
        check_opers(&t);
        check_pools(&t);
        check_stmts(&t);
        check_rvals_op(&t);
        check_rvals_ext(&t);
        check_blocks_stmts(&t);
        check_blocks_term(&t);
        return CoreArena { t: t };
    }

    pub(package) const fn seal_empty(t: CoreTables) CoreArena
        requires t.locals.view().len() == 0 && t.blocks.view().len() == 0 && t.statements.view().len() == 0
        requires t.places.view().len() == 0 && t.projections.view().len() == 0 && t.operands.view().len() == 0
        requires t.rvalues.view().len() == 0 && t.constants.view().len() == 0 && t.oper_pool.view().len() == 0
        requires t.dest_pool.view().len() == 0 && t.switch_pool.view().len() == 0
    {
        return CoreArena { t: t };
    }

    const fn seal_same(src: &CoreArena, t: CoreTables) CoreArena
        requires t.locals.view() == src.t.locals.view() && t.blocks.view() == src.t.blocks.view()
        requires t.statements.view() == src.t.statements.view() && t.places.view() == src.t.places.view()
        requires t.projections.view() == src.t.projections.view() && t.operands.view() == src.t.operands.view()
        requires t.rvalues.view() == src.t.rvalues.view() && t.constants.view() == src.t.constants.view()
        requires t.oper_pool.view() == src.t.oper_pool.view() && t.dest_pool.view() == src.t.dest_pool.view()
        requires t.switch_pool.view() == src.t.switch_pool.view()
    {
        copy_places_ok(src.t.places.view(), t.places.view(), t.locals.view().len(), t.projections.view().len());
        copy_projs_ok(src.t.projections.view(), t.projections.view(), t.operands.view().len());
        copy_opers_ok(src.t.operands.view(), t.operands.view(), t.constants.view().len(), t.places.view().len());
        copy_op_pool_ok(src.t.oper_pool.view(), t.oper_pool.view(), t.operands.view().len());
        copy_dp_pool_ok(src.t.dest_pool.view(), t.dest_pool.view(), t.places.view().len());
        copy_sw_pool_ok(src.t.switch_pool.view(), t.switch_pool.view(), t.blocks.view().len());
        copy_stmts_ok(
            src.t.statements.view(),
            t.statements.view(),
            t.places.view().len(),
            t.rvalues.view().len(),
            t.locals.view().len(),
        );
        copy_rval_op_ok(src.t.rvalues.view(), t.rvalues.view(), t.operands.view().len(), t.places.view().len());
        copy_rval_ext_ok(
            src.t.rvalues.view(),
            t.rvalues.view(),
            t.operands.view().len(),
            t.places.view().len(),
            t.oper_pool.view().len(),
        );
        copy_blk_stmts_ok(src.t.blocks.view(), t.blocks.view(), t.statements.view().len(), t.blocks.view().len());
        copy_blk_term_ok(
            src.t.blocks.view(),
            t.blocks.view(),
            t.places.view().len(),
            t.operands.view().len(),
            t.switch_pool.view().len(),
            t.oper_pool.view().len(),
            t.dest_pool.view().len(),
        );
        return CoreArena { t: t };
    }

    pub(package) fn remap_types(self: &mut Self, map: &Vector<TypeId>)
        panics if true
    {
        let nl = self.t.locals.len();
        let nj = self.t.projections.len();
        let no = self.t.operands.len();
        let nc = self.t.constants.len();
        let np = self.t.places.len();
        let ns = self.t.statements.len();
        let nb = self.t.blocks.len();
        let nsw = self.t.switch_pool.len();
        let nop = self.t.oper_pool.len();
        let ndp = self.t.dest_pool.len();
        remap_locals_vec(&mut self.t.locals, map);
        remap_places_vec(&mut self.t.places, map, nl, nj);
        remap_projs_vec(&mut self.t.projections, map, no);
        remap_opers_vec(&mut self.t.operands, map, nc, np);
        remap_consts_vec(&mut self.t.constants, map);
        remap_blocks_vec(&mut self.t.blocks, map, ns, nb, np, no, nsw, nop, ndp);
        remap_rvals_vec(&mut self.t.rvalues, map, no, np, nop);
    }

    pub(package) fn compact_from(src: &CoreArena) CoreArena
        panics if true
    {
        let t = CoreTables {
            locals: exact(&src.t.locals),
            blocks: exact(&src.t.blocks),
            statements: exact(&src.t.statements),
            places: exact(&src.t.places),
            projections: exact(&src.t.projections),
            operands: exact(&src.t.operands),
            rvalues: exact(&src.t.rvalues),
            constants: exact(&src.t.constants),
            oper_pool: exact(&src.t.oper_pool),
            dest_pool: exact(&src.t.dest_pool),
            switch_pool: exact(&src.t.switch_pool),
        };
        return CoreArena::seal_same(src, t);
    }

    pub(package) fn reserve_pools(
        self: &mut Self,
        locals: usize,
        blocks: usize,
        statements: usize,
        places: usize,
        projections: usize,
        operands: usize,
        rvalues: usize,
        constants: usize,
        oper_pool: usize,
        dest_pool: usize,
        switch_pool: usize,
    ) {
        self.t.locals.reserve_exact(locals);
        self.t.blocks.reserve_exact(blocks);
        self.t.statements.reserve_exact(statements);
        self.t.places.reserve_exact(places);
        self.t.projections.reserve_exact(projections);
        self.t.operands.reserve_exact(operands);
        self.t.rvalues.reserve_exact(rvalues);
        self.t.constants.reserve_exact(constants);
        self.t.oper_pool.reserve_exact(oper_pool);
        self.t.dest_pool.reserve_exact(dest_pool);
        self.t.switch_pool.reserve_exact(switch_pool);
    }

    pub(package) const fn retained_bytes(self: &Self) usize {
        let mut n = self.t.locals.capacity() * sizeof(LocalDecl) + self.t.blocks.capacity() * sizeof(BasicBlock);
        n += self.t.statements.capacity() * sizeof(Statement) + self.t.places.capacity() * sizeof(Place);
        n += self.t.projections.capacity() * sizeof(Projection) + self.t.operands.capacity() * sizeof(Operand);
        n += self.t.rvalues.capacity() * sizeof(Rvalue) + self.t.constants.capacity() * sizeof(Constant);
        n += (self.t.oper_pool.capacity() + self.t.dest_pool.capacity()) * 4 + self.t.switch_pool.capacity() * 8;
        return n;
    }

    pub(package) spec fn locals_n(self: &Self) int {
        return self.t.locals.view().len();
    }

    pub(package) spec fn blocks_n(self: &Self) int {
        return self.t.blocks.view().len();
    }

    pub(package) spec fn stmts_n(self: &Self) int {
        return self.t.statements.view().len();
    }

    pub(package) spec fn places_n(self: &Self) int {
        return self.t.places.view().len();
    }

    pub(package) spec fn projs_n(self: &Self) int {
        return self.t.projections.view().len();
    }

    pub(package) spec fn operands_n(self: &Self) int {
        return self.t.operands.view().len();
    }

    pub(package) spec fn rvalues_n(self: &Self) int {
        return self.t.rvalues.view().len();
    }

    pub(package) spec fn consts_n(self: &Self) int {
        return self.t.constants.view().len();
    }

    pub(package) spec fn oper_pool_n(self: &Self) int {
        return self.t.oper_pool.view().len();
    }

    pub(package) spec fn dest_pool_n(self: &Self) int {
        return self.t.dest_pool.view().len();
    }

    pub(package) spec fn switch_pool_n(self: &Self) int {
        return self.t.switch_pool.view().len();
    }
}
