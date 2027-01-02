// Core IR data model: typed, CFG-based, non-SSA executable form for every lowered body.
// One `CoreBody` per function, method, closure, or constant initializer; all tables are dense
// `u32`-indexed vectors inside a contract-verified `CoreArena` with no pointers into other stages.
// Types are the owning module's `TypeId`s; syntax survives only as spans and diagnostic `NodeId`s.
import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;
import utils::persist as *;

pub(package) type BlockId = u32;
pub(package) type LocalId = u32;
pub(package) type StmtId = u32;
pub(package) type PlaceId = u32;
pub(package) type OperandId = u32;
pub(package) type RvalueId = u32;
pub(package) type ProjId = u32;
pub(package) type ConstId = u32;
pub(package) const IR_NONE: u32 = 0xFFFFFFFF;

/// Local storage classes (`LocalDecl.storage`).
pub(package) const LS_ARG: u8 = 0;
pub(package) const LS_RET: u8 = 1;
pub(package) const LS_USER: u8 = 2;
pub(package) const LS_TEMP: u8 = 3;
pub(package) const LS_STATIC_REF: u8 = 4; /// static/global item reference; base of item places
pub(package) const LS_INL: u8 = 5; /// inlined callee binding (`decl` cleared); drops as a user local

/// Source declaration kind preserved after body AST release (`LocalDecl.dkind`).
pub(package) const LK_NONE: u8 = 0;
pub(package) const LK_LET: u8 = 1;
pub(package) const LK_FOR: u8 = 3; /// `for` or `inline for` binding
pub(package) const LK_PATTERN: u8 = 4;
pub(package) const LK_GHOST: u8 = 5; /// `ghost let` binding; never written or dropped at runtime

// Explicit `@derive(Copy)` tags in this file are required by the bootstrap compiler, which checks
// `Copy` bounds against written conformances only.
/// One local slot: argument, return slot (`0..returns`), user variable, or compiler temporary.
/// `name_off`/`name_len` pack the binding name relative to `span.start` (`0/0` for temps).
@derive(Copy)
pub(package) struct LocalDecl {
    pub(package) ty: TypeId,
    pub(package) storage: u8,
    pub(package) is_mutable: bool,
    pub(package) dkind: u8,
    pub(package) span: tok::Span,
    pub(package) decl: NodeId,
    pub(package) name_off: u16,
    pub(package) name_len: u16,
    pub(package) item: DefId,
}

extend LocalDecl {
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

    pub(package) const fn name(self: &Self) tok::Span {
        return tok::Span {
            start: self.span.start + self.name_off as u32,
            end: self.span.start + self.name_off as u32 + self.name_len as u32,
        };
    }
}

/// Inline assembly metadata record indexed from `RV_INTRINSIC`/`IN_ASM`; constraint and clobber
/// spans live contiguously in `CoreBody.asm_spans[cons..cons + nout + nin + nclob]`.
@derive(Copy)
pub(package) struct AsmRec {
    pub(package) template: tok::Span,
    pub(package) cons: u32, // start offset in `CoreBody.asm_spans`
    pub(package) nout: u32,
    pub(package) nin: u32,
    pub(package) nclob: u32,
}

/// Place projection kinds applied left to right from `Place.base`.
pub(package) const PJ_DEREF: u8 = 0;
pub(package) const PJ_FIELD: u8 = 1; /// named: `sub = field NodeId`; positional: `data = index`
pub(package) const PJ_INDEX_CONST: u8 = 2; /// `data = constant index`
pub(package) const PJ_UNION_FIELD: u32 = 0xFFFFFFFE; /// `PJ_FIELD.data` sentinel marking aliasing union members
pub(package) const PJ_INDEX_OP: u8 = 3; /// `data = OperandId` of dynamic index
pub(package) const PJ_DOWNCAST: u8 = 4; /// `data = variant index`, `sub = variant NodeId`

/// Single step in a `Place` projection chain (`PJ_*` kind) stored flat in `CoreTables.projections`.
@derive(Copy)
pub(package) struct Projection {
    pub(package) kind: u8,
    pub(package) data: u32,
    pub(package) sub: u32,
    pub(package) ty: TypeId, /// type after this projection applies
}

/// Return true if field projections `x` and `y` on the same struct prove distinct members.
/// Callers must check `PJ_UNION_FIELD` first because union members alias storage.
pub(package) const fn fields_differ(x: &Projection, y: &Projection) bool {
    if x.sub != NODE_NONE || y.sub != NODE_NONE {
        return x.sub != NODE_NONE && y.sub != NODE_NONE && x.sub != y.sub;
    }
    return x.data != IR_NONE && y.data != IR_NONE && x.data != y.data;
}

pub(package) const fn field_data(pj: &Projection) u32 {
    if pj.sub != NODE_NONE && pj.data != PJ_UNION_FIELD {
        return IR_NONE;
    }
    return pj.data;
}

/// Addressable storage path: root `base` local plus `proj_len` projections in `projections[proj_start..]`.
@derive(Copy)
pub(package) struct Place {
    pub(package) base: LocalId,
    pub(package) proj_start: u32,
    pub(package) proj_len: u32,
    pub(package) ty: TypeId,
}

pub(package) const OP_COPY: u8 = 0;
pub(package) const OP_MOVE: u8 = 1;
pub(package) const OP_CONST: u8 = 2;

/// Value input to an `Rvalue` or `Terminator`: `OP_COPY`/`OP_MOVE` index `places`, `OP_CONST` indexes `constants`.
@derive(Copy)
pub(package) struct Operand {
    pub(package) kind: u8,
    pub(package) data: u32,
    pub(package) ty: TypeId,
}

/// Constant kinds (`Constant.kind`).
pub(package) const CK_INT: u8 = 0; /// `val = bits` (signedness from `ty`)
pub(package) const CK_FLOAT: u8 = 1; /// `span` preserves exact source literal spelling
pub(package) const CK_BOOL: u8 = 2; /// `val = 0 | 1`
pub(package) const CK_STR: u8 = 3; /// `span` indexes source literal content
pub(package) const CK_UNIT: u8 = 4;
pub(package) const CK_ITEM: u8 = 5; /// `item = DefId`, `val = targ_val(start, len)` into `targ_pool`
pub(package) const CK_WIDE: u8 = 6; /// `val = wide-literal index` in module `Ast`
pub(package) const CK_FBITS: u8 = 7; /// folded `const fn` IEEE-754 bits (`f32` in low 32 bits)
pub(package) const CK_BYTES: u8 = 8; /// folded `const fn` `str`: `val = (start << 32) | len` in `CoreBody.bytes`
pub(package) const CK_UNDEF: u8 = 9; /// uninitialized storage hole preserved through CTFE folding

/// Compile-time literal or item constant (`CK_*` kind); fixed at 32 bytes for cache-dense pool indexing.
@derive(Copy)
pub(package) struct Constant {
    pub(package) kind: u8,
    pub(package) ty: TypeId,
    pub(package) val: i64,
    pub(package) raw: tok::Span,
    pub(package) item: DefId,
}
static_assert(sizeof(Constant) == 32, "Constant stays 32 bytes: CK_ITEM keeps its generic arguments in val");

pub(package) const fn targ_val(start: u32, len: u32) i64 {
    return len as i64 << 32 | start as i64;
}

extend Constant {
    pub(package) const fn targ_start(self: &Self) u32 {
        return self.val as u32;
    }

    pub(package) const fn targ_len(self: &Self) u32 {
        return (self.val >> 32) as u32;
    }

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
                break;
            }
            if v > (0xFFFFFFFFFFFFFFFFu64 - d as u64) / base {
                return false;
            }
            v = v * base + d as u64;
            any = true;
            i += 1;
        }
        if !any {
            return false;
        }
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

/// Rvalue kinds (`Rvalue.kind`) and borrowck replay tape opcodes (`TP_*`, packed as `(kind << 56) | (aux << 32) | node`).
pub(package) const RV_USE: u8 = 0; /// `a = OperandId`; `b = 1` (shared) or `2` (mut) for array-to-slice borrow view
pub(package) const TP_SCOPE_PUSH: u8 = 1;
pub(package) const TP_SCOPE_POP: u8 = 2;
pub(package) const TP_NLL: u8 = 3;
pub(package) const TP_MARK_PUSH: u8 = 4;
pub(package) const TP_MARK_POP: u8 = 5;
pub(package) const TP_LET: u8 = 6;
pub(package) const TP_LET_TUPLE: u8 = 7;
pub(package) const TP_ASSIGN_PRE: u8 = 8;
pub(package) const TP_ASSIGN_POST: u8 = 9;
pub(package) const TP_RET_VAL: u8 = 10;
pub(package) const TP_RET_POST: u8 = 11;
pub(package) const TP_CALL_MARK: u8 = 12;
pub(package) const TP_CALL: u8 = 13;
pub(package) const TP_REF: u8 = 14;
pub(package) const TP_CAST_ERASE: u8 = 15;
pub(package) const TP_SLICE: u8 = 16;
pub(package) const TP_CLOSURE: u8 = 17;
pub(package) const TP_FLOW_SAVE: u8 = 19;
pub(package) const TP_FLOW_ELSE: u8 = 20;
pub(package) const TP_FLOW_JOIN: u8 = 21;
pub(package) const TP_LOOP_PUSH: u8 = 22;
pub(package) const TP_LOOP_POP: u8 = 23;
pub(package) const TP_BODY_START: u8 = 24;
pub(package) const TP_BODY_END: u8 = 25;
pub(package) const TP_MATCH_PRE: u8 = 26;
pub(package) const TP_ARM: u8 = 27;
pub(package) const TP_ARM_END: u8 = 28;
pub(package) const TP_MATCH_POST: u8 = 29;
pub(package) const TP_CONST_MOVE: u8 = 30; /// move consumed by a folded `const fn` call (no IR op survives)

pub(package) const RV_REF: u8 = 1; /// `a = PlaceId`, `b = 1` if `&mut`
pub(package) const RV_ADDR: u8 = 2; /// `a = PlaceId`, `b = 1` if `*mut`
pub(package) const RV_UNARY: u8 = 3; /// `a = OperandId`, `b = TokenType`
pub(package) const RV_BINARY: u8 = 4; /// `a, b = OperandId`, `c = TokenType`
pub(package) const RV_CAST: u8 = 5; /// `a = OperandId`, `b = CAST_*`, `target = ty`
pub(package) const RV_AGGREGATE: u8 = 6; /// `a..a+b` in `oper_pool`, `c = AGG_*`, `item = decl/variant`
pub(package) const RV_REPEAT: u8 = 7; /// `a = elem OperandId`, `b = count OperandId`
pub(package) const RV_LEN: u8 = 8; /// `a = PlaceId`
pub(package) const RV_DISCRIMINANT: u8 = 9; /// `a = PlaceId`
pub(package) const RV_DYN: u8 = 10; /// `a = OperandId`, `b = alloc TypeId`
pub(package) const RV_CLOSURE: u8 = 11; /// `a..a+b` capture operands, `item = closure body owner`
pub(package) const RV_INTRINSIC: u8 = 12; /// `a..a+b` operands (or `b = TypeId` if `type_payload(c)`), `c = IN_*`
pub(package) const RV_SLICE: u8 = 13; /// `a = base PlaceId`, `b = lo` (`IR_NONE` = 0), `item.node = hi` (`IR_NONE` = len), `c & 1` = inclusive
pub(package) const RV_SIMD: u8 = 14; /// `a..a+b` operands, `c = SIMD_*`, `item.node = simd_aux` index or `IR_NONE`

/// Return the taken arm index of a literal-discriminant switch (`sw_len` for default), or `IR_NONE`.
/// Panics: `x >= b.blocks_n()`.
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

pub(package) const fn has_op_range(rv: &Rvalue) bool {
    return rv.kind == RV_AGGREGATE || rv.kind == RV_CLOSURE || rv.kind == RV_SIMD || rv.kind == RV_INTRINSIC && !type_payload(
        rv.c,
    );
}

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
pub(package) const SIMD_CAST_CHANGED: u8 = 46;
pub(package) const SIMD_NARROW_CHECKED: u8 = 47;
pub(package) const SIMD_NARROW_SAT: u8 = 48;
pub(package) const SIMD_BITCAST: u8 = 49;
pub(package) const SIMD_LOW_HALF: u8 = 50;
pub(package) const SIMD_HIGH_HALF: u8 = 51;
pub(package) const SIMD_CONCAT: u8 = 52;
pub(package) const SIMD_LOAD: u8 = 53;
pub(package) const SIMD_STORE: u8 = 54;
pub(package) const SIMD_LOAD_RAW: u8 = 55;
pub(package) const SIMD_STORE_RAW: u8 = 56;
pub(package) const SIMD_SWIZZLE: u8 = 57;
pub(package) const SIMD_SHUFFLE: u8 = 58;
pub(package) const SIMD_SWIZZLE_ZERO: u8 = 59;
pub(package) const SIMD_SWIZZLE_OOB: u8 = 60;
pub(package) const SIMD_COMPRESS: u8 = 61;
pub(package) const SIMD_EXPAND: u8 = 62;
pub(package) const SIMD_REDUCE_ADD: u8 = 63;
pub(package) const SIMD_REDUCE_MUL: u8 = 64;
pub(package) const SIMD_REDUCE_ADD_ORD: u8 = 65;
pub(package) const SIMD_REDUCE_MUL_ORD: u8 = 66;
pub(package) const SIMD_REDUCE_ADD_TREE: u8 = 67;
pub(package) const SIMD_REDUCE_MUL_TREE: u8 = 68;
pub(package) const SIMD_REDUCE_ADD_OVF: u8 = 69;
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
pub(package) const SIMD_ARG_MIN: u8 = 80;
pub(package) const SIMD_ARG_MAX: u8 = 81;
pub(package) const SIMD_ARG_MIN_NUM: u8 = 82;
pub(package) const SIMD_ARG_MAX_NUM: u8 = 83;
pub(package) const SIMD_DOT: u8 = 84;
pub(package) const SIMD_LOAD_OR: u8 = 85;
pub(package) const SIMD_LOAD_MASKED: u8 = 86;
pub(package) const SIMD_STORE_MASKED: u8 = 87;
pub(package) const SIMD_GATHER: u8 = 88;
pub(package) const SIMD_SCATTER: u8 = 89;
pub(package) const SIMD_COMPRESS_STORE: u8 = 90;
pub(package) const SIMD_GATHER_UNCHECKED: u8 = 91;
pub(package) const SIMD_GATHER_PTR: u8 = 92;
pub(package) const SIMD_SCATTER_PTR: u8 = 93;
pub(package) const SIMD_LOAD_MASKED_PTR: u8 = 94;
pub(package) const SIMD_STORE_MASKED_PTR: u8 = 95;
pub(package) const SIMD_SWIZZLE2_ZERO: u8 = 96;
pub(package) const SIMD_SWIZZLE2_OOB: u8 = 97;
pub(package) const SIMD_WIDEN_ADD_LO: u8 = 98;
pub(package) const SIMD_WIDEN_ADD_HI: u8 = 99;
pub(package) const SIMD_WIDEN_MUL_LO: u8 = 100;
pub(package) const SIMD_WIDEN_MUL_HI: u8 = 101;
pub(package) const SIMD_PAIRWISE_ADD_WIDEN: u8 = 102;
pub(package) const SIMD_PAIRWISE_DOT: u8 = 103;
pub(package) const SIMD_DOT4_ADD: u8 = 104;
pub(package) const SIMD_APPROX_MIN: u8 = 105;
pub(package) const SIMD_APPROX_MAX: u8 = 106;
pub(package) const SIMD_APPROX_MADD: u8 = 107;
pub(package) const SIMD_APPROX_MSUB: u8 = 108;
pub(package) const SIMD_APPROX_RCP: u8 = 109;
pub(package) const SIMD_APPROX_RCP_NR: u8 = 110;
pub(package) const SIMD_APPROX_RSQRT: u8 = 111;
pub(package) const SIMD_APPROX_RSQRT_NR: u8 = 112;
pub(package) const SIMD_APPROX_TRUNC: u8 = 113;
pub(package) const SIMD_APPROX_REDUCE_MIN: u8 = 114;
pub(package) const SIMD_APPROX_REDUCE_MAX: u8 = 115;
pub(package) const SIMD_APPROX_REDUCE_ADD: u8 = 116;
pub(package) const SIMD_APPROX_REDUCE_MUL: u8 = 117;
pub(package) const SIMD_APPROX_SWIZZLE: u8 = 118;

pub(package) const SR_VEC: u8 = 0;
pub(package) const SR_MASK: u8 = 1;
pub(package) const SR_CHOOSE: u8 = 2;
pub(package) const SR_LANES: u8 = 3;
pub(package) const SR_CHANGED: u8 = 4;
pub(package) const SR_BITCAST: u8 = 5;
pub(package) const SR_HALF: u8 = 6;
pub(package) const SR_CONCAT: u8 = 7;
pub(package) const SR_ANY: u8 = 8;
pub(package) const SR_LOAD: u8 = 9;
pub(package) const SR_STORE: u8 = 10;
pub(package) const SR_INDEX: u8 = 11;
pub(package) const SR_RT_INDEX: u8 = 12;
pub(package) const SR_MASKED: u8 = 13;
pub(package) const SR_REDUCE: u8 = 14;
pub(package) const SR_DOT: u8 = 15;
pub(package) const SR_MLOAD: u8 = 16;
pub(package) const SR_MSTORE: u8 = 17;
pub(package) const SR_WIDEN_HALF: u8 = 18;
pub(package) const SR_DOT4: u8 = 19;

pub(package) const SE_ANY: u8 = 0;
pub(package) const SE_INT: u8 = 1;
pub(package) const SE_FLOAT: u8 = 2;
pub(package) const SE_SIGNED: u8 = 3;
pub(package) const SE_SINT: u8 = 4;

pub(package) const SM_NONE: u8 = 0;
pub(package) const SM_READ: u8 = 1;
pub(package) const SM_WRITE: u8 = 2;
pub(package) const SM_READ_LANES: u8 = 3;
pub(package) const SM_WRITE_LANES: u8 = 4;

/// Static descriptor for one `SIMD_*` opcode in `SIMD_OPS` (arity, type-checking rule, element class, memory effect).
pub(package) struct SimdOp {
    pub(package) name: str<'static>,
    pub(package) arity: u8,
    pub(package) rule: u8, // `SR_*` result-type rule
    pub(package) elem: u8, // `SE_*` required lane element class
    pub(package) effect: u8, // `SM_*` memory read/write effect
}

const fn sop(name: str<'static>, arity: u8, rule: u8, elem: u8) SimdOp {
    return SimdOp { name: name, arity: arity, rule: rule, elem: elem, effect: SM_NONE };
}

const fn mop(name: str<'static>, arity: u8, rule: u8, effect: u8) SimdOp {
    return SimdOp { name: name, arity: arity, rule: rule, elem: SE_ANY, effect: effect };
}

// Fixed at 96 for bootstrap compatibility with pre-existing `OP_CMP_LANES` discriminants.
pub(package) const SIMD_BASE_CODES: usize = 96;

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

pub(package) const fn simd_op(c: u8) SimdOp {
    let t: []SimdOp = SIMD_OPS;
    return t[c as usize];
}

pub(package) const fn aux_lane(b: &CoreBody, start: u32, i: u64) u32 {
    return b.simd_aux[(start as u64 + 1 + i / 4) as usize] >> (i % 4 * 8) as u32 & 0xFF;
}

pub(package) const fn simd_writes(c: u8) bool {
    let e = simd_op(c).effect;
    return e == SM_WRITE || e == SM_WRITE_LANES;
}

pub(package) const SI_BINARY: u32 = 1;
pub(package) const SI_UNARY: u32 = 2;
pub(package) const SI_CAST: u32 = 3;
pub(package) const SI_SIMD: u32 = 4;
pub(package) const SI_HINT: u32 = 5;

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
pub(package) const OP_CMP_LANES: u32 = OP_SIMD + SIMD_BASE_CODES as u32;
pub(package) const OP_CHOOSE_LANES: u32 = OP_CMP_LANES + 6;
pub(package) const OP_LANES_TO_MASK: u32 = OP_CHOOSE_LANES + 1;
pub(package) const OP_MASK_TO_LANES: u32 = OP_CHOOSE_LANES + 2;
pub(package) const OP_ANY_LANES: u32 = OP_CHOOSE_LANES + 3;
pub(package) const OP_ALL_LANES: u32 = OP_CHOOSE_LANES + 4;
pub(package) const OP_SHL_SCALAR: u32 = OP_CHOOSE_LANES + 5;
pub(package) const OP_SHR_SCALAR: u32 = OP_CHOOSE_LANES + 6;
pub(package) const OP_EXT_SIMD: u32 = OP_CHOOSE_LANES + 7;
pub(package) const OP_COUNT: u32 = OP_EXT_SIMD + (SIMD_CODES - SIMD_BASE_CODES) as u32;

pub(package) const fn simd_op_code(c: u8) u32 {
    if c as usize < SIMD_BASE_CODES {
        return OP_SIMD + c as u32;
    }
    return OP_EXT_SIMD + (c as usize - SIMD_BASE_CODES) as u32;
}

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

pub(package) const CAST_NUMERIC: u8 = 0;
pub(package) const CAST_COERCE_FROM: u8 = 1;
pub(package) const CAST_SIMD_ARRAY: u8 = 2;
pub(package) const CAST_MASK_BITS: u8 = 3;
pub(package) const CAST_UNCHECKED: u8 = 4;

pub(package) const AGG_STRUCT: u8 = 0;
pub(package) const AGG_TUPLE: u8 = 1;
pub(package) const AGG_ARRAY: u8 = 2;
pub(package) const AGG_VARIANT: u8 = 3;

pub(package) const IN_SIZEOF: u8 = 0;
pub(package) const IN_ALIGNOF: u8 = 1;
pub(package) const IN_VA_START: u8 = 2;
pub(package) const IN_VA_ARG: u8 = 3;
pub(package) const IN_VA_END: u8 = 4;
pub(package) const IN_TYPE_INFO: u8 = 5;
pub(package) const IN_ZEROED: u8 = 6;
pub(package) const IN_REFLECT: u8 = 7;
pub(package) const IN_ASM: u8 = 10;
pub(package) const IN_SAFEPOINT: u8 = 11;
pub(package) const IN_DANGLING: u8 = 12;
pub(package) const IN_DYN_TID: u8 = 13;
pub(package) const IN_DYN_DATA: u8 = 14;
pub(package) const IN_BOUNDS: u8 = 15;
pub(package) const CHECK_LANES: NodeId = 1;
pub(package) const IN_BOUNDS_PROVEN: u8 = 16;
pub(package) const IN_RANGE_BOUNDS: u8 = 17;
pub(package) const IN_RANGE_BOUNDS_PROVEN: u8 = 18;
pub(package) const IN_BOUNDS_GROUP: u8 = 19;
pub(package) const CHECK_VEC: NodeId = 2;
pub(package) const IN_SAFEPOINT_C: u8 = 20;
pub(package) const IN_CHUNK: u8 = 21;
pub(package) const IN_LIKELY: u8 = 22;
pub(package) const IN_BOUNDS_GROUP_PROVEN: u8 = 23;
pub(package) const IN_UNLIKELY: u8 = 24;
pub(package) const IN_RETURN_ADDRESS: u8 = 25;
pub(package) const IN_VOLATILE_LOAD: u8 = 26;
pub(package) const IN_VOLATILE_STORE: u8 = 27;
pub(package) const IN_GROUP_FITS: u8 = 28;
pub(package) const IN_TYPE_NAME: u8 = 29;
pub(package) const IN_DECLASSIFY: u8 = 30;
pub(package) const IN_PREFETCH_READ: u8 = 31;
pub(package) const IN_PREFETCH_WRITE: u8 = 32;
pub(package) const IN_NT_LOAD: u8 = 33;
pub(package) const IN_NT_STORE: u8 = 34;
pub(package) const IN_SFENCE: u8 = 35;
pub(package) const IN_SIMD_LOAD_NT: u8 = 36;
pub(package) const IN_SIMD_STORE_NT: u8 = 37;
pub(package) const IN_TYPE_ID: u8 = 38;
pub(package) const IN_CUSTOM_ATTR: u8 = 39;
pub(package) const IN_CUSTOM_ATTRS: u8 = 40;
pub(package) const IN_ANNOTATED: u8 = 41;
pub(package) const IN_ANNOTATED_FNS: u8 = 42;
pub(package) const IN_SIMD_LOAD_INTERLEAVED: u8 = 43;
pub(package) const IN_SIMD_STORE_INTERLEAVED: u8 = 44;
pub(package) const IN_SIMD_NATIVE_LANES: u8 = 45;

/// Return true for intrinsics whose `Rvalue.b` holds a `TypeId` rather than an operand count.
pub(package) const fn type_payload(c: u8) bool {
    return c == IN_SIZEOF || c == IN_ALIGNOF || c == IN_TYPE_INFO || c == IN_DANGLING || c == IN_TYPE_NAME || c == IN_TYPE_ID || c == IN_SIMD_NATIVE_LANES || c == IN_CUSTOM_ATTR || c == IN_CUSTOM_ATTRS || c == IN_ANNOTATED || c == IN_ANNOTATED_FNS;
}

/// `Rvalue.item.module` sentinel marking a bounds check discharged by the prover (rather than local BCE).
pub(package) const CHECK_PROVER: ModuleId = 0xFFFF;

/// Prover fact kinds stamped onto `Terminator.proved` before inlining and emission.
pub(package) const CP_NONE: u8 = 0;
pub(package) const CP_BOUNDS: u8 = 1; /// container index/slice/set call proved in bounds
pub(package) const CP_NO_PANIC: u8 = 2; /// contracted call's `requires` and `!panics if` proved
pub(package) const CP_SW_COVERED: u8 = 3; /// `TM_SWITCH` default arm proved unreachable
pub(package) const CP_ASSUME: u8 = 4; /// proved pure boolean kept as LIR `O_ASSUME` (no runtime check)

/// High-bit tags in the lower 32 bits of a prover fact record (`(kept << 32) | payload`).
pub(package) const FACT_CALL_BOUNDS: u32 = 0x80000000;
pub(package) const FACT_CALL_NOPANIC: u32 = 0xC0000000;
pub(package) const FACT_CALL_MASK: u32 = 0x3FFFFFFF;
pub(package) const FACT_TAG_MASK: u32 = 0xF0000000;
pub(package) const FACT_VAL_MASK: u32 = 0x0FFFFFFF;
pub(package) const FACT_SW_DEAD: u32 = 0x10000000;
pub(package) const FACT_ASSERT_ARM: u32 = 0xFE;
pub(package) const FACT_DFLT_ARM: u32 = 0xFF;
pub(package) const FACT_ARITH_NUW: u32 = 0x20000000;
pub(package) const FACT_ARITH_NSW: u32 = 0x30000000;
pub(package) const FACT_DIV_EXACT: u32 = 0x40000000;
pub(package) const FACT_BODY_FLAGS: u32 = 0x50000000;
pub(package) const BF_TOTAL: u8 = 1;
pub(package) const FACT_FLOAT_LOCAL: u32 = 0x60000000;
pub(package) const FACT_FLOAT_RV: u32 = 0x70000000;
pub(package) const FF_NONNAN: u32 = 1;
pub(package) const FF_FINITE: u32 = 2;
pub(package) const FF_NONNEG: u32 = 4;
pub(package) const FF_NONEG0: u32 = 8;

pub(package) const RVF_NUW: u8 = 1;
pub(package) const RVF_NSW: u8 = 2;
pub(package) const RVF_EXACT: u8 = 4;
pub(package) const RVF_F_NONNAN: u8 = 8;
pub(package) const RVF_F_FINITE: u8 = 16;
pub(package) const RVF_F_NONNEG: u8 = 32;
pub(package) const RVF_F_NONEG0: u8 = 64;

pub(package) const CRET_NONNULL: u16 = 1;
pub(package) const CRET_BOOL: u16 = 2;
pub(package) const CRET_RANGE: u16 = 4;
pub(package) const CRET_F_NONNAN: u16 = 32;
pub(package) const CRET_F_FINITE: u16 = 64;
pub(package) const CRET_F_NONNEG: u16 = 128;
pub(package) const CRET_F_NONEG0: u16 = 256;

pub(package) const FFK_FIELD_CMP_FIELD: u8 = 1;
pub(package) const FFK_FIELD_CMP_CONST: u8 = 2;
pub(package) const FFK_FIELD_REM_ZERO: u8 = 3;
pub(package) const FFK_FIELD_NONNULL: u8 = 4;
pub(package) const FFK_FIELD_LE_DIV_TPARAM: u8 = 5;

/// Pure relational, range, non-null, or divisibility fact extracted from a struct `invariant` for LIR `O_ASSUME`.
/// `sub1`/`sub2` hold a second-level field index (`IR_NONE` for direct fields).
@derive(Copy)
pub(package) struct FieldFact {
    pub(package) param: u32,
    pub(package) f1: u32,
    pub(package) sub1: u32,
    pub(package) f2: u32,
    pub(package) sub2: u32,
    pub(package) op: u8,
    pub(package) kind: u8,
    pub(package) val: u64,
}

pub(package) const SBK_NONE: u8 = 0;
pub(package) const SBK_ELEM_PTR: u8 = 1;
pub(package) const SBK_ARR_ELEM_PTR: u8 = 2;
pub(package) const SBK_STR_BYTE_AT: u8 = 3;
pub(package) const SBK_STR_SLICE: u8 = 4;
pub(package) const SBK_RANGE_SLICE: u8 = 5;
pub(package) const SBK_ARR_RANGE_SLICE: u8 = 6;
pub(package) const SBK_ELEM_SET: u8 = 7;
pub(package) const SBK_SLICE_SET: u8 = 8;
pub(package) const SBK_ARR_SET: u8 = 9;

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

pub(package) const fn is_check(c: u8) bool {
    return c == IN_BOUNDS || c == IN_BOUNDS_PROVEN || c == IN_BOUNDS_GROUP || c == IN_BOUNDS_GROUP_PROVEN || c == IN_RANGE_BOUNDS || c == IN_RANGE_BOUNDS_PROVEN;
}

pub(package) const fn check_arity(c: u8) u32 {
    if c == IN_BOUNDS || c == IN_BOUNDS_PROVEN {
        return 2;
    }
    return 3;
}

/// Right-hand side of `ST_ASSIGN` (`RV_*` kind); `a`, `b`, `c`, `target`, and `item` payloads are
/// tag-dependent (operand/place/pool-range/type/operator/intrinsic encodings verified by `ir::verify`).
@derive(Copy)
pub(package) struct Rvalue {
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) target: TypeId,
    pub(package) item: DefId,
    pub(package) kind: u8,
    pub(package) c: u8,
    pub(package) pflags: u8, // proof/unchecked flags (e.g. proven overflow/bounds elision)
}

pub(package) const fn generic_cmp(r: &Rvalue) bool {
    return r.kind == RV_BINARY && r.item.node != NODE_NONE;
}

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

pub(package) const ST_ASSIGN: u8 = 0;
pub(package) const ST_STORAGE_LIVE: u8 = 1;
pub(package) const ST_STORAGE_DEAD: u8 = 2;

/// Straight-line Core IR statement inside a `BasicBlock`: assignment (`ST_ASSIGN`) or local storage
/// lifetime marker (`ST_STORAGE_LIVE`/`ST_STORAGE_DEAD`, local id in `a`).
@derive(Copy)
pub(package) struct Statement {
    pub(package) kind: u8,
    pub(package) place: PlaceId,
    pub(package) rvalue: RvalueId,
    pub(package) a: u32,
    pub(package) span: tok::Span,
}

pub(package) const TM_GOTO: u8 = 0;
pub(package) const TM_SWITCH: u8 = 1;
pub(package) const TM_CALL: u8 = 2;
pub(package) const TM_RETURN: u8 = 3;

pub(package) const RET_CANCEL: u32 = 1;
pub(package) const TM_DROP: u8 = 4;
pub(package) const TM_ASSERT: u8 = 5;
pub(package) const TM_UNREACHABLE: u8 = 6;
pub(package) const ASSERT_CALC_STEP: u32 = 16;

pub(package) const CI_NONE: u8 = 0;
pub(package) const CI_MEMCPY: u8 = 1;
pub(package) const CI_MEMMOVE: u8 = 2;
pub(package) const CI_MEMSET: u8 = 3;
pub(package) const CI_ATOMIC_LOAD: u8 = 4;
pub(package) const CI_ATOMIC_STORE: u8 = 5;
pub(package) const CI_ATOMIC_RMW: u8 = 6;
pub(package) const CI_ATOMIC_CAS: u8 = 7;
pub(package) const CI_FENCE: u8 = 8;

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

/// Block terminator: `a`, `args_*`, `dests_*`, `sw_*`, `callee`, `iface`, `recv` are interpreted by `kind`.
/// For `TM_CALL`, `callee.node == NODE_NONE` indicates an indirect fn-value call with operand `a`;
/// `TM_DROP` puts the dropped `PlaceId` in `a` and an optional bool guard local in `args_start` (`args_len == 1`).
@derive(Copy)
pub(package) struct Terminator {
    pub(package) a: u32,
    pub(package) args_start: u32,
    pub(package) args_len: u32,
    pub(package) dests_start: u32,
    pub(package) dests_len: u32,
    pub(package) sw_start: u32,
    pub(package) sw_len: u32,
    pub(package) t0: BlockId,
    pub(package) targs_start: u32,
    pub(package) targs_len: u32,
    pub(package) callee: DefId,
    pub(package) iface: TypeId,
    pub(package) recv: TypeId,
    pub(package) span: tok::Span,
    pub(package) kind: u8,
    pub(package) is_variadic: bool,
    pub(package) intr: u8,
    pub(package) proved: u8,
}
static_assert(sizeof(Terminator) == 68, "Terminator stays 68 bytes: intr and proved sit in the tail padding");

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

pub(package) const fn goto_term(to: BlockId, sp: tok::Span) Terminator {
    let mut t = term0(TM_GOTO, sp);
    t.t0 = to;
    return t;
}

/// Contiguous slice of statements `statements[stmt_start..stmt_start + stmt_len]` ending in `term`.
/// Frozen once `sealed` is true; `ir::verify` rejects any unsealed block.
@derive(Copy)
pub(package) struct BasicBlock {
    pub(package) stmt_start: u32,
    pub(package) stmt_len: u32,
    pub(package) term: Terminator,
    pub(package) sealed: bool,
}
static_assert(sizeof(BasicBlock) == 80, "BasicBlock stays 80 bytes");

/// Lowered contract-check region `[chain, cont)` entered from `pred` and terminating in `TM_ASSERT` at `check`.
pub(package) struct ContractSite {
    pub(package) pred: BlockId,
    pub(package) chain: BlockId,
    pub(package) check: BlockId,
    pub(package) cont: BlockId,
    pub(package) clause: u32,
    pub(package) kind: u32,
    pub(package) value: OperandId,
}

/// Recorded `for ind in ..end` loop metadata enabling BCE and prover induction-variable range facts.
pub(package) struct RangeLoop {
    pub(package) head: BlockId, // loop header block
    pub(package) ind: LocalId, // loop induction variable local
    pub(package) end_pl: PlaceId, // upper bound place (IR_NONE when constant)
    pub(package) end_k: ConstId, // constant upper bound (IR_NONE when dynamic)
}

/// Lowered `forall`/`exists` bounded quantifier CFG region consumed by the formal prover and `chash`.
pub(package) struct QuantSite {
    pub(package) entry: BlockId,
    pub(package) body: BlockId,
    pub(package) check: BlockId,
    pub(package) exit: BlockId,
    pub(package) var: LocalId, // bound quantifier variable local
    pub(package) lo: OperandId,
    pub(package) hi: OperandId,
    pub(package) result: PlaceId,
    pub(package) flags: u32, // `QF_EXISTS` / `QF_INCLUSIVE` bitmask
}
pub(package) const QF_EXISTS: u32 = 1;
pub(package) const QF_INCLUSIVE: u32 = 2;
pub(package) const RET_RANGE_LOCAL: u32 = 0x7FFFFFFF;
pub(package) const REL_RET_LOCAL: u32 = 0xFFFFFF;
pub(package) const REL_EQ: u64 = 0;
pub(package) const REL_NE: u64 = 1;
pub(package) const REL_LT: u64 = 2;
pub(package) const REL_LE: u64 = 3;
pub(package) const FREL_L_FIELD: u64 = 1u64 << 62;
pub(package) const FREL_L_SHIFT: u64 = 38;
pub(package) const FREL_R_FIELD: u64 = 1u64 << 37;
pub(package) const FREL_R_SHIFT: u64 = 13;
pub(package) const FREL_ID_MASK: u64 = 0xFFFFFF;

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

pub(package) fn site_mark(b: &CoreBody, s: ContractSite, bits: &mut Vector<u64>) {
    let mut stack = Vector::<u32>::new();
    site_mark_with(b, s, bits, &mut stack);
}

pub(package) const fn in_blocks(bits: &Vector<u64>, blk: u32) bool {
    return (blk / 64) as usize < bits.len() && (bits[(blk / 64) as usize] >> (blk % 64) as u64 & 1u64) != 0;
}

pub(package) const fn is_ghost_site(k: u32) bool {
    return k == CT_ASSERT || k == CT_GHOST || k == CT_OLD || k == CT_STATIC || k == CT_CALC || is_calc_step(k);
}

/// Lowered `CoreBody`: dense `u32`-indexed tables sealed in `a: CoreArena`, plus prover/contract metadata.
/// Return slots occupy locals `0..returns`; parameters occupy `returns..returns + args`.
pub(package) struct CoreBody {
    pub(package) owner: DefId,
    pub(package) module: ModuleId,
    pub(package) args: u32,
    pub(package) returns: u32,
    pub(package) is_generic: bool,
    pub(package) has_reflect: bool, /// unexpanded reflection binder: instances must re-lower
    pub(package) has_lists: bool, /// generic SIMD index list: instances and inliner must re-lower
    pub(package) has_unchecked: bool, /// contains `CAST_UNCHECKED` requiring prover discharge
    pub(package) has_zst_cond: bool, /// unfolded `sizeof(T)` branch: instances must re-lower
    pub(package) has_uninit_decl: bool, /// contains uninitialized `let`; enables move/init dataflow
    pub(package) elaborated: bool, /// drop elaboration ran (`ir::drops`); never elaborate twice
    pub(package) inline_size_ok: bool, /// pre-elaboration size passed inliner callee limits
    pub(package) inst_ticks: bool, /// emit preemption ticks only for instances calling user code
    pub(package) count_blocks: u32, /// strip-mined loop blocks excluded from inliner size budget
    pub(package) chunks: u32, /// strip-mined chunks excluded from inliner size budget
    pub(package) contract_blocks: u32, /// contract-check blocks excluded from inliner size budget
    pub(package) contract_stmts: u32,
    pub(package) contract_locals: u32,
    a: CoreArena,
    pub(package) targ_pool: Vector<TypeId>,
    pub(package) user_moves: Vector<u64>, /// per-operand bit: user-syntax `OP_MOVE` checked by borrowck
    pub(package) asms: Vector<AsmRec>,
    pub(package) asm_spans: Vector<tok::Span>,
    pub(package) bytes: Vector<u8>, /// backing bytes for `CK_BYTES` constants
    pub(package) simd_aux: Vector<u32>, /// length-prefixed packed `u8` lane index lists for `RV_SIMD`
    pub(package) demands: Vector<Terminator>, /// inlined calls carrying per-instance `static_assert`
    pub(package) tail_jumps: Vector<BlockId>, /// `TM_GOTO` blocks converted from self tail calls (`ir::recursion`)
    pub(package) contracts: Vector<ContractSite>,
    pub(package) ranges: Vector<RangeLoop>,
    pub(package) quants: Vector<QuantSite>,
    pub(package) entry_ranges: Vector<u64>, /// triples `(local << 1 | signed, lo, hi)`
    pub(package) entry_rels: Vector<u64>, /// `(p1 << 36) | (p2 << 12) | (sg << 8) | REL_*`
    pub(package) entry_nonnull: u64, /// bit 0 = ret0, bit `1 + (p - returns)` = param `p`
    pub(package) entry_field_ranges: Vector<u64>, /// triples `(place_id << 1 | signed, lo, hi)`
    pub(package) entry_field_rels: Vector<u64>, /// `FREL_*`-packed param/ret/field relations
    pub(package) body_flags: u8, /// `BF_*` prover flags
    pub(package) ret_flags: u16, /// `CRET_*` return-summary flags
    pub(package) ret_rel: u32, /// `0` or `((lir_cond + 1) << 16) | param_idx`
    pub(package) ret_lo: i64,
    pub(package) ret_hi: i64,
    pub(package) float_params: Vector<u32>, /// `(FF_* << 24) | local`
    pub(package) noalias_params: u64, /// bitmask of first 64 params proved non-aliasing via `owns`
    pub(package) field_facts: Vector<FieldFact>,
    pub(package) entry: BlockId,
}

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

    pub(package) const fn tables_ref(self: &Self) &CoreTables {
        return &self.a.t;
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

    pub(package) const fn place_has_deref(self: &Self, pl: PlaceId) bool
        panics if pl as int >= self.places_n()
    {
        return self.deref_past(pl, 0);
    }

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

    pub(package) const fn retained_bytes(self: &Self) u64 {
        let mut n = self.a.retained_bytes();
        n += (self.targ_pool.capacity() + self.simd_aux.capacity() + self.tail_jumps.capacity() + self.float_params.capacity()) * 4 + self.contracts.capacity() * sizeof(ContractSite) + self.ranges.capacity() * sizeof(RangeLoop) + self.quants.capacity() * sizeof(QuantSite) + (self.entry_ranges.capacity() + self.entry_rels.capacity() + self.entry_field_ranges.capacity() + self.entry_field_rels.capacity()) * 8 + self.field_facts.capacity() * sizeof(FieldFact);
        n += self.user_moves.capacity() * 8;
        n += self.asms.capacity() * sizeof(AsmRec) + self.asm_spans.capacity() * sizeof(tok::Span);
        n += self.demands.capacity() * sizeof(Terminator) + self.bytes.capacity();
        return n as u64;
    }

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

/// Arena of flat dense pools shared across `CoreBody`s in a `Lowerer` or standalone body.
/// Every `LocalId`/`BlockId`/`PlaceId`/`OperandId`/`RvalueId`/`ConstId` indexes into these vectors.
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

/// Sealed, invariant-enforced backing arena for `CoreBody` pools.
/// Mutating passes unseal into `CoreTables` and re-seal via `CoreArena::seal` to re-verify all indices.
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

extend LocalDecl as PlainPersist {}
extend AsmRec as PlainPersist {}
extend Projection as PlainPersist {}
extend Place as PlainPersist {}
extend Operand as PlainPersist {}
extend Constant as PlainPersist {}
extend FieldFact as PlainPersist {}
extend Rvalue as PlainPersist {}
extend Statement as PlainPersist {}
extend Terminator as PlainPersist {}
extend BasicBlock as PlainPersist {}
extend ContractSite as PlainPersist {}
extend RangeLoop as PlainPersist {}
extend QuantSite as PlainPersist {}
extend CoreTables as Persist {}

extend CoreArena as Persist {
    fn save(self: &CoreArena, w: &mut Writer) {
        self.t.save(w);
    }

    fn load(self: &mut CoreArena, r: &mut Reader) {
        let mut t = CoreTables::empty();
        t.load(r);
        if r.ok {
            *self = CoreArena::seal(t);
        } else {
            *self = CoreArena::empty();
        }
    }
}

extend CoreBody as Persist {}
