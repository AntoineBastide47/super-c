// Debug/verification lowering of LIR axioms (`check_package`): turns `O_ASSUME`, entry `ranges`,
// `rels`, `field_ranges`, `field_rels`, `bools`, `ref ... nonnull`, and return-value `retseed` /
// `RET_RANGE_PARAM` / `REL_RET_PARAM` / `FREL_RET` facts into runtime checks branching to `O_PANIC`,
// then clears the axiom metadata so a subsequent optimizer pass does not fold the checks away.
import ast::ast as ast;
import lir::ir as *;
import lir::verify as lv;

// Whether body `b` carries any axiom (or calls an extern with an external summary) that `check_body` lowers.
const fn has_axioms(pk: &Package, b: &Body) bool {
    if b.naked || b.blocks.len() == 0 {
        return false;
    }
    if b.ranges.len() != 0 || b.rels.len() != 0 || b.field_ranges.len() != 0 || b.field_rels.len() != 0 || b.bools != 0 || b.seed_ret_flags != 0 || b.seed_ret_rel != 0 {
        return true;
    }
    for k in 0..b.refs.len() {
        if (b.refs[k] & REF_NONNULL) != 0 && (b.refs[k] & REF_INNER) == 0 {
            return true;
        }
    }
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_ASSUME {
            return true;
        }
        if t.op == O_CALL && pk.ext_sums.len() != 0 {
            let gs = b.syms[t.a as usize];
            if pk.syms[gs as usize].def == NONE && pk.ext_summary(gs).is_some() {
                return true;
            }
        }
    }
    return false;
}

// Local message index in `out` for message text `text` (interned in `pk`).
fn msg_id(pk: &mut Package, out: &mut Body, text: str) u32 {
    let gm = pk.add_message(text);
    for i in 0..out.msgs.len() {
        if out.msgs[i] == gm {
            return i as u32;
        }
    }
    out.msgs.push(gm);
    return out.msgs.len() as u32 - 1;
}

// Emit instruction `t` into `out` at location `loc` (with `inl_val` when `has_inl`).
fn put(out: &mut Body, loc: u32, has_inl: bool, inl_val: u32, t: Inst) Value {
    let v = out.emit(t, loc);
    if has_inl {
        out.inl.push(inl_val);
    }
    return v;
}

// Emit a properly masked integer constant of scalar type `ty`.
fn emit_iconst(out: &mut Body, ptr_bytes: u32, loc: u32, has_inl: bool, inl_val: u32, ty: u8, val: u64) Value {
    let m = mask_of(type_bits(ty, ptr_bytes));
    let k = val & m;
    return put(
        out,
        loc,
        has_inl,
        inl_val,
        Inst { op: O_ICONST, ty: ty, aux: 0, a: k as u32, b: (k >> 32) as u32, c: VNONE },
    );
}

// Emit `if !cond { panic(msg) }` by splitting the current block into a cold trap block and a
// continuation block. All previously defined values dominate the continuation block.
fn emit_check(pk: &mut Package, out: &mut Body, loc: u32, has_inl: bool, inl_val: u32, cond: Value, msg: str) {
    let cur = out.current();
    let cur_flags = out.blocks[cur as usize].flags;
    let no_t: []u8 = [];
    let no_v: []Value = [];
    let trap_blk = out.add_block(no_t);
    out.blocks.index_mut(trap_blk as usize).flags = BLOCK_COLD;
    let cont_blk = out.add_block(no_t);
    out.blocks.index_mut(cont_blk as usize).flags = cur_flags;
    let ec = out.edge(cont_blk, no_v);
    let et = out.edge(trap_blk, no_v);
    let _ = put(out, loc, has_inl, inl_val, Inst { op: O_BR, ty: T_NONE, aux: 0, a: cond, b: ec, c: et });
    out.begin(trap_blk);
    let mid = msg_id(pk, out, msg);
    let _ = put(out, loc, has_inl, inl_val, Inst { op: O_PANIC, ty: T_NONE, aux: 0, a: mid, b: VNONE, c: VNONE });
    out.begin(cont_blk);
}

// Map a `REL_*` code + signedness to an `O_ICMP` condition code.
const fn rel_cond(sg: bool, op: u64) u16 {
    if op == REL_EQ {
        return C_EQ;
    }
    if op == REL_NE {
        return C_NE;
    }
    if op == REL_LT {
        return ast::pick(sg, C_SLT, C_ULT);
    }
    return ast::pick(sg, C_SLE, C_ULE);
}

// Emit a range check `lo <= v <= hi` (signed if `sg`) for scalar integer `v` of type `ty`.
fn check_int_range(
    pk: &mut Package,
    out: &mut Body,
    loc: u32,
    has_inl: bool,
    inl_val: u32,
    v: Value,
    ty: u8,
    sg: bool,
    lo: u64,
    hi: u64,
    msg: str,
) {
    if !is_int(ty) || ty == T_I128 {
        return;
    }
    let bits = type_bits(ty, pk.ptr_bytes);
    let m = mask_of(bits);
    if sg {
        let smin = sign_extend(1u64 << (bits - 1) as u64, bits);
        let smax = ((1u64 << (bits - 1) as u64) - 1) as i64;
        let slo = lo as i64;
        let shi = hi as i64;
        if slo > smin {
            let klo = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, ty, lo);
            let c = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: C_SGE, a: v, b: klo, c: VNONE });
            emit_check(pk, out, loc, has_inl, inl_val, c, msg);
        }
        if shi < smax {
            let khi = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, ty, hi);
            let c = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: C_SLE, a: v, b: khi, c: VNONE });
            emit_check(pk, out, loc, has_inl, inl_val, c, msg);
        }
    } else {
        if lo > 0 {
            let klo = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, ty, lo);
            let c = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: v, b: klo, c: VNONE });
            emit_check(pk, out, loc, has_inl, inl_val, c, msg);
        }
        if hi < m {
            let khi = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, ty, hi);
            let c = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: v, b: khi, c: VNONE });
            emit_check(pk, out, loc, has_inl, inl_val, c, msg);
        }
    }
}

// Emit a non-null check `v != null` on pointer `v`.
fn check_nonnull(pk: &mut Package, out: &mut Body, loc: u32, has_inl: bool, inl_val: u32, v: Value, msg: str) {
    let z = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, T_PTR, 0);
    let c = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: v, b: z, c: VNONE });
    emit_check(pk, out, loc, has_inl, inl_val, c, msg);
}

// Emit IEEE-754 float class checks (`AF_NONNAN`, `AF_FINITE`, `AF_NONNEG`, `AF_NO_NEG0`) on float `v`.
fn check_float_flags(
    pk: &mut Package,
    out: &mut Body,
    loc: u32,
    has_inl: bool,
    inl_val: u32,
    v: Value,
    ty: u8,
    af: u16,
    msg: str,
) {
    if ty != T_F32 && ty != T_F64 {
        return;
    }
    let ity = ast::pick(ty == T_F32, T_I32, T_I64);
    let abs_mask = ast::pick(ty == T_F32, 0x7FFFFFFFu64, 0x7FFFFFFFFFFFFFFFu64);
    let exp_mask = ast::pick(ty == T_F32, 0x7F800000u64, 0x7FF0000000000000u64);
    let neg0_bits = ast::pick(ty == T_F32, 0x80000000u64, 0x8000000000000000u64);
    if (af & (AF_NONNAN | AF_FINITE | AF_NO_NEG0)) != 0 {
        let bits = put(out, loc, has_inl, inl_val, Inst { op: O_BITCAST, ty: ity, aux: 0, a: v, b: VNONE, c: VNONE });
        if (af & (AF_NONNAN | AF_FINITE)) != 0 {
            let am = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, ity, abs_mask);
            let ab = put(out, loc, has_inl, inl_val, Inst { op: O_AND, ty: ity, aux: 0, a: bits, b: am, c: VNONE });
            let em = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, ity, exp_mask);
            let cc = ast::pick((af & AF_FINITE) != 0, C_ULT, C_ULE);
            let ok = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: cc, a: ab, b: em, c: VNONE });
            emit_check(pk, out, loc, has_inl, inl_val, ok, msg);
        }
        if (af & AF_NO_NEG0) != 0 {
            let n0 = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, ity, neg0_bits);
            let ok = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: bits, b: n0, c: VNONE });
            emit_check(pk, out, loc, has_inl, inl_val, ok, msg);
        }
    }
    if (af & AF_NONNEG) != 0 {
        let fz = put(out, loc, has_inl, inl_val, Inst { op: O_FCONST, ty: ty, aux: 0, a: 0, b: 0, c: VNONE });
        let ok = put(out, loc, has_inl, inl_val, Inst { op: O_FCMP, ty: T_I8, aux: C_OGE, a: v, b: fz, c: VNONE });
        emit_check(pk, out, loc, has_inl, inl_val, ok, msg);
    }
}

// Emit pointer alignment check `(ptrtoint(v) & ((1 << log2) - 1)) == 0`.
fn check_align(pk: &mut Package, out: &mut Body, loc: u32, has_inl: bool, inl_val: u32, v: Value, log2: u16, msg: str) {
    if log2 == 0 || log2 > 30 {
        return;
    }
    let ity = ast::pick(pk.ptr_bytes == 8, T_I64, T_I32);
    let iv = put(out, loc, has_inl, inl_val, Inst { op: O_PTRTOINT, ty: ity, aux: 0, a: v, b: VNONE, c: VNONE });
    let mask = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, ity, (1u64 << log2 as u64) - 1);
    let rem = put(out, loc, has_inl, inl_val, Inst { op: O_AND, ty: ity, aux: 0, a: iv, b: mask, c: VNONE });
    let z = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, ity, 0);
    let ok = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: rem, b: z, c: VNONE });
    emit_check(pk, out, loc, has_inl, inl_val, ok, msg);
}

// Load a field of type `mty` at byte offset `off` from entry pointer parameter `pk_val` (align 0).
fn load_field(out: &mut Body, loc: u32, has_inl: bool, inl_val: u32, base: Value, off: u32, mty: u8) Value {
    return put(out, loc, has_inl, inl_val, Inst { op: O_LOAD, ty: mty, aux: 0, a: base, b: VNONE, c: off });
}

// Remap old value `v` through `vals` (preserving `VFLAG`).
const fn map_val(vals: []Value, ni: usize, v: Value) Value {
    if v == VNONE {
        return VNONE;
    }
    if (v & VPARAM) != 0 {
        return vals[ni + (v & ~VPARAM) as usize];
    }
    let m = vals[(v & ~VFLAG) as usize];
    if m == VNONE {
        return VNONE;
    }
    return ast::pick((v & VFLAG) != 0, m | VFLAG, m);
}

// Rewrite edge `e` from `b` into `out` using value mapping `vals`.
fn map_edge(b: &Body, out: &mut Body, vals: []Value, ni: usize, args: &mut Vector<Value>, e: u32) u32 {
    let tk = b.edge_target(e);
    let na = b.edge_nargs(e);
    args.truncate(0);
    for q in 0..na {
        args.push(map_val(vals, ni, b.edge_arg(e, q)));
    }
    return out.edge(tk, args.as_slice());
}

// Rewrite pool list of `n` values at `at` from `b` into `out`.
fn map_list(b: &Body, out: &mut Body, vals: []Value, ni: usize, args: &mut Vector<Value>, at: u32, n: u32) u32 {
    args.truncate(0);
    for q in 0..n {
        args.push(map_val(vals, ni, b.pool[(at + q) as usize]));
    }
    return out.pool_list(args.as_slice());
}

// Emit entry-parameter axiom checks at the start of entry block `b0`.
fn emit_entry_checks(pk: &mut Package, b: &Body, out: &mut Body, loc: u32, has_inl: bool) {
    let e0 = b.blocks[0];
    let np = b.pool[b.sig as usize];
    for k in 0..64u32 {
        if k < np && (b.bools >> k as u64 & 1) != 0 {
            let pv = out.param(0, k);
            let k1 = emit_iconst(out, pk.ptr_bytes, loc, has_inl, 0, T_I8, 1);
            let ok = put(out, loc, has_inl, 0, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: pv, b: k1, c: VNONE });
            emit_check(pk, out, loc, has_inl, 0, ok, "axiom violated: bool parameter");
        }
    }
    for k in 0..b.refs.len() {
        let r = b.refs[k];
        if k as u32 < np && (r & REF_NONNULL) != 0 && (r & REF_INNER) == 0 && b.params[(e0.param_start + k as u32) as usize] == T_PTR {
            check_nonnull(pk, out, loc, has_inl, 0, out.param(0, k as u32), "axiom violated: nonnull ref");
        }
    }
    for x in 0..b.ranges.len() / 3 {
        let head = b.ranges[3 * x];
        let q = head >> 1;
        if q == RET_RANGE_PARAM || q >= np as u64 {
            continue;
        }
        let ty = b.params[(e0.param_start + q as u32) as usize];
        check_int_range(
            pk,
            out,
            loc,
            has_inl,
            0,
            out.param(0, q as u32),
            ty,
            (head & 1) != 0,
            b.ranges[3 * x + 1],
            b.ranges[3 * x + 2],
            "axiom violated: parameter range",
        );
    }
    for x in 0..b.rels.len() {
        let rec = b.rels[x];
        let k1 = rec >> 36 & 0xFFFFFF;
        let k2 = rec >> 12 & 0xFFFFFF;
        if k1 == REL_RET_PARAM || k2 == REL_RET_PARAM || k1 >= np as u64 || k2 >= np as u64 {
            continue;
        }
        let cc = rel_cond((rec >> 8 & 1) != 0, rec & 0xFF);
        let ok = put(
            out,
            loc,
            has_inl,
            0,
            Inst { op: O_ICMP, ty: T_I8, aux: cc, a: out.param(0, k1 as u32), b: out.param(0, k2 as u32), c: VNONE },
        );
        emit_check(pk, out, loc, has_inl, 0, ok, "axiom violated: parameter relation");
    }
    for x in 0..b.field_ranges.len() / 3 {
        let head = b.field_ranges[3 * x];
        let k = (head >> 40) as u32;
        let off = (head >> 8 & 0xFFFFFFFF) as u32;
        let mty = (head >> 1 & 0x7F) as u8;
        let sg = (head & 1) != 0;
        let lo = b.field_ranges[3 * x + 1];
        let hi = b.field_ranges[3 * x + 2];
        if k >= np {
            continue;
        }
        let fv = load_field(out, loc, has_inl, 0, out.param(0, k), off, mty);
        if mty == T_PTR && !sg && lo >= 1 {
            check_nonnull(pk, out, loc, has_inl, 0, fv, "axiom violated: nonnull field");
        } else {
            check_int_range(pk, out, loc, has_inl, 0, fv, mty, sg, lo, hi, "axiom violated: field range");
        }
    }
    for x in 0..b.field_rels.len() / 2 {
        let w0 = b.field_rels[2 * x];
        let w1 = b.field_rels[2 * x + 1];
        let f1 = (w0 & FREL_IS_FIELD) != 0;
        let f2 = (w1 & FREL_IS_FIELD) != 0;
        let k1 = (w0 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
        let k2 = (w1 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
        if !f1 && k1 == FREL_RET || !f2 && k2 == FREL_RET {
            continue;
        }
        let off1 = (w0 >> FREL_OFF_SHIFT & FREL_OFF_MASK) as u32;
        let off2 = (w1 >> FREL_OFF_SHIFT & FREL_OFF_MASK) as u32;
        let mty = (w0 >> 9 & 0x7F) as u8;
        let cc = rel_cond((w0 >> 8 & 1) != 0, w0 & 0xFF);
        let v1 = if f1 {
            load_field(out, loc, has_inl, 0, out.param(0, k1), off1, mty)
        } else {
            out.param(0, k1)
        };
        let v2 = if f2 {
            load_field(out, loc, has_inl, 0, out.param(0, k2), off2, mty)
        } else {
            out.param(0, k2)
        };
        let ok = put(out, loc, has_inl, 0, Inst { op: O_ICMP, ty: T_I8, aux: cc, a: v1, b: v2, c: VNONE });
        emit_check(pk, out, loc, has_inl, 0, ok, "axiom violated: field relation");
    }
}

// Emit return-value axiom checks right before `ret rv`.
fn emit_ret_checks(pk: &mut Package, b: &Body, out: &mut Body, loc: u32, has_inl: bool, inl_val: u32, rv: Value) {
    let rty = out.type_of(rv);
    let np = b.pool[b.sig as usize];
    for x in 0..b.ranges.len() / 3 {
        let head = b.ranges[3 * x];
        if head >> 1 == RET_RANGE_PARAM {
            check_int_range(
                pk,
                out,
                loc,
                has_inl,
                inl_val,
                rv,
                rty,
                (head & 1) != 0,
                b.ranges[3 * x + 1],
                b.ranges[3 * x + 2],
                "axiom violated: return range",
            );
        }
    }
    for x in 0..b.rels.len() {
        let rec = b.rels[x];
        let k1 = rec >> 36 & 0xFFFFFF;
        let k2 = rec >> 12 & 0xFFFFFF;
        if k1 != REL_RET_PARAM && k2 != REL_RET_PARAM {
            continue;
        }
        let v1 = if k1 == REL_RET_PARAM {
            rv
        } else {
            out.param(0, k1 as u32)
        };
        let v2 = if k2 == REL_RET_PARAM {
            rv
        } else {
            out.param(0, k2 as u32)
        };
        let cc = rel_cond((rec >> 8 & 1) != 0, rec & 0xFF);
        let ok = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: cc, a: v1, b: v2, c: VNONE });
        emit_check(pk, out, loc, has_inl, inl_val, ok, "axiom violated: return relation");
    }
    for x in 0..b.field_rels.len() / 2 {
        let w0 = b.field_rels[2 * x];
        let w1 = b.field_rels[2 * x + 1];
        let f1 = (w0 & FREL_IS_FIELD) != 0;
        let f2 = (w1 & FREL_IS_FIELD) != 0;
        let k1 = (w0 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
        let k2 = (w1 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
        let r1 = !f1 && k1 == FREL_RET;
        let r2 = !f2 && k2 == FREL_RET;
        if !r1 && !r2 {
            continue;
        }
        let off1 = (w0 >> FREL_OFF_SHIFT & FREL_OFF_MASK) as u32;
        let off2 = (w1 >> FREL_OFF_SHIFT & FREL_OFF_MASK) as u32;
        let mty = (w0 >> 9 & 0x7F) as u8;
        let cc = rel_cond((w0 >> 8 & 1) != 0, w0 & 0xFF);
        let v1 = if r1 {
            rv
        } else if f1 {
            load_field(out, loc, has_inl, inl_val, out.param(0, k1), off1, mty)
        } else {
            out.param(0, k1)
        };
        let v2 = if r2 {
            rv
        } else if f2 {
            load_field(out, loc, has_inl, inl_val, out.param(0, k2), off2, mty)
        } else {
            out.param(0, k2)
        };
        let ok = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: cc, a: v1, b: v2, c: VNONE });
        emit_check(pk, out, loc, has_inl, inl_val, ok, "axiom violated: return field relation");
    }
    let sf = b.seed_ret_flags;
    if (sf & RET_NONNULL) != 0 && rty == T_PTR {
        check_nonnull(pk, out, loc, has_inl, inl_val, rv, "axiom violated: retseed nonnull");
    }
    if (sf & RET_BOOL) != 0 && rty == T_I8 {
        let k1 = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, T_I8, 1);
        let ok = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: rv, b: k1, c: VNONE });
        emit_check(pk, out, loc, has_inl, inl_val, ok, "axiom violated: retseed bool");
    }
    if (sf & RET_RANGE) != 0 {
        check_int_range(
            pk,
            out,
            loc,
            has_inl,
            inl_val,
            rv,
            rty,
            true,
            b.seed_ret_lo as u64,
            b.seed_ret_hi as u64,
            "axiom violated: retseed range",
        );
    }
    let fbits = sf >> 5 & 0xF;
    if fbits != 0 && is_float(rty) {
        check_float_flags(pk, out, loc, has_inl, inl_val, rv, rty, fbits, "axiom violated: retseed float");
    }
    if b.seed_ret_rel != 0 {
        let hc = b.seed_ret_rel >> 16;
        let pi = b.seed_ret_rel & 0xFFFF;
        if hc >= 1 && hc - 1 <= C_UGE as u32 && pi < np {
            let pv = out.param(0, pi);
            let ok = put(
                out,
                loc,
                has_inl,
                inl_val,
                Inst { op: O_ICMP, ty: T_I8, aux: (hc - 1) as u16, a: rv, b: pv, c: VNONE },
            );
            emit_check(pk, out, loc, has_inl, inl_val, ok, "axiom violated: retseed relation");
        }
    }
}

// Emit runtime postcondition checks for a direct call `cv` to a declared-only symbol with `BodySum` `es`.
fn emit_ext_call_checks(
    pk: &mut Package,
    b: &Body,
    out: &mut Body,
    vals: []Value,
    ni: usize,
    t: Inst,
    cv: Value,
    es: BodySum,
    loc: u32,
    has_inl: bool,
    inl_val: u32,
) {
    if t.ty == T_NONE {
        return;
    }
    let rty = t.ty;
    let sf = es.ret_flags;
    if (sf & RET_NONNULL) != 0 && rty == T_PTR {
        check_nonnull(pk, out, loc, has_inl, inl_val, cv, "axiom violated: extern summary nonnull");
    }
    if (sf & RET_BOOL) != 0 && rty == T_I8 {
        let k1 = emit_iconst(out, pk.ptr_bytes, loc, has_inl, inl_val, T_I8, 1);
        let ok = put(out, loc, has_inl, inl_val, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: cv, b: k1, c: VNONE });
        emit_check(pk, out, loc, has_inl, inl_val, ok, "axiom violated: extern summary bool");
    }
    if (sf & RET_RANGE) != 0 {
        check_int_range(
            pk,
            out,
            loc,
            has_inl,
            inl_val,
            cv,
            rty,
            true,
            es.ret_lo as u64,
            es.ret_hi as u64,
            "axiom violated: extern summary range",
        );
    }
    let fbits = sf >> 5 & 0xF;
    if fbits != 0 && is_float(rty) {
        check_float_flags(pk, out, loc, has_inl, inl_val, cv, rty, fbits, "axiom violated: extern summary float");
    }
    if es.ret_rel != 0 {
        let hc = es.ret_rel >> 16;
        let pi = es.ret_rel & 0xFFFF;
        if hc >= 1 && hc - 1 <= C_UGE as u32 && pi < t.aux as u32 {
            let av = map_val(vals, ni, b.pool[(t.c + pi) as usize]);
            if av != VNONE && out.type_of(av) == rty {
                let ok = put(
                    out,
                    loc,
                    has_inl,
                    inl_val,
                    Inst { op: O_ICMP, ty: T_I8, aux: (hc - 1) as u16, a: cv, b: av, c: VNONE },
                );
                emit_check(pk, out, loc, has_inl, inl_val, ok, "axiom violated: extern summary relation");
            }
        }
    }
}

// Lower all axioms in body `bi` of `pk` into runtime trap checks.
fn check_body(pk: &mut Package, bi: usize) {
    if !has_axioms(pk, &pk.bodies[bi]) {
        return;
    }
    let b = replace(&mut pk.bodies[bi], Body::empty());
    let nb = b.blocks.len();
    let ni = b.insts.len();
    let has_inl = b.inl.len() != 0;
    let mut rpo = Vector::<u32>::new();
    let mut order = Vector::<u32>::new();
    lv::rpo(&b, &mut rpo, &mut order);

    let mut out = Body::new();
    b.copy_meta_into(&mut out);
    // Clear lowered axiom metadata so subsequent optimization cannot fold away the inserted traps.
    out.ranges.truncate(0);
    out.rels.truncate(0);
    out.field_ranges.truncate(0);
    out.field_rels.truncate(0);
    out.bools = 0;
    out.seed_ret_flags = 0;
    out.seed_ret_rel = 0;
    out.seed_ret_lo = 0;
    out.seed_ret_hi = 0;
    for k in 0..out.refs.len() {
        out.refs[k] &= ~REF_NONNULL;
    }
    if out.sig != NONE && (out.pool[out.sig as usize + 2] & AGG) == 0 {
        out.pool[out.sig as usize + 2] &= ~(SIG_NONNULL | SIG_BOOL);
    }

    let mut vals = Vector::<Value>::with_capacity(ni + b.params.len());
    for _ in 0..ni + b.params.len() {
        vals.push(VNONE);
    }
    let mut types = Vector::<u8>::new();
    for k in 0..nb {
        let bk = b.blocks[k];
        types.truncate(0);
        for q in bk.param_start..bk.param_start + bk.param_len as u32 {
            types.push(b.params[q as usize]);
        }
        let nk = out.add_block(&types) as usize;
        out.blocks.index_mut(nk).flags = bk.flags;
        let ps = out.blocks[nk].param_start;
        for q in 0..bk.param_len as u32 {
            vals[ni + (bk.param_start + q) as usize] = VPARAM | ps + q;
        }
    }

    let mut args = Vector::<Value>::new();
    let mut edges = Vector::<u32>::new();
    for oi in 0..order.len() {
        let k = order[oi] as usize;
        let bk = b.blocks[k];
        out.begin(k as u32);
        if k == 0 {
            let loc0 = if bk.len != 0 {
                b.locs[bk.start as usize]
            } else {
                0u32
            };
            emit_entry_checks(pk, &b, &mut out, loc0, has_inl);
        }
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            let loc = b.locs[i as usize];
            let iv = if has_inl {
                b.inl[i as usize]
            } else {
                0u32
            };
            if t.op == O_ASSUME {
                let v = map_val(&vals, ni, t.a);
                if t.aux == AK_COND {
                    emit_check(pk, &mut out, loc, has_inl, iv, v, "axiom violated: assume");
                } else if (t.aux & AK_MASK) == AK_FLOAT {
                    check_float_flags(
                        pk,
                        &mut out,
                        loc,
                        has_inl,
                        iv,
                        v,
                        out.type_of(v),
                        t.aux & 0xF,
                        "axiom violated: assume.float",
                    );
                } else if (t.aux & AK_MASK) == AK_ALIGN {
                    check_align(pk, &mut out, loc, has_inl, iv, v, t.aux & 0x3F, "axiom violated: assume.align");
                }
                continue;
            }
            if t.op == O_RET && t.a != VNONE {
                let rv = map_val(&vals, ni, t.a);
                emit_ret_checks(pk, &b, &mut out, loc, has_inl, iv, rv);
                let _ = put(
                    &mut out,
                    loc,
                    has_inl,
                    iv,
                    Inst { op: O_RET, ty: T_NONE, aux: 0, a: rv, b: VNONE, c: VNONE },
                );
                continue;
            }
            let f = op_form(t.op);
            let mut u = t;
            if lv::operand_a(f) {
                u.a = map_val(&vals, ni, t.a);
            }
            if lv::operand_b(f) {
                u.b = map_val(&vals, ni, t.b);
            }
            if lv::operand_c(f) {
                u.c = map_val(&vals, ni, t.c);
            }
            if f == F_CALL || f == F_CALLIND {
                u.c = map_list(&b, &mut out, &vals, ni, &mut args, t.c, t.aux);
            } else if f == F_VOP || f == F_ASM {
                u.a = map_list(&b, &mut out, &vals, ni, &mut args, t.a, t.b);
            } else if f == F_JMP {
                u.a = map_edge(&b, &mut out, &vals, ni, &mut args, t.a);
            } else if f == F_BR {
                u.b = map_edge(&b, &mut out, &vals, ni, &mut args, t.b);
                u.c = map_edge(&b, &mut out, &vals, ni, &mut args, t.c);
            } else if f == F_SWITCH {
                edges.truncate(0);
                for q in 0..t.aux as u32 + 1 {
                    edges.push(map_edge(&b, &mut out, &vals, ni, &mut args, b.switch_edge(t, q)));
                }
                u.c = out.pool_list(&edges);
            }
            let nv = put(&mut out, loc, has_inl, iv, u);
            vals[i as usize] = nv;
            if t.op == O_CALL && pk.ext_sums.len() != 0 {
                let gs = b.syms[t.a as usize];
                if pk.syms[gs as usize].def == NONE {
                    if let Some(es) = pk.ext_summary(gs) {
                        emit_ext_call_checks(pk, &b, &mut out, &vals, ni, t, nv, es, loc, has_inl, iv);
                    }
                }
            }
        }
    }
    for k in 0..nb {
        if rpo[k] == NONE {
            out.begin(k as u32);
            let s0 = b.blocks[k].start;
            let loc = b.locs[s0 as usize];
            let iv = if has_inl {
                b.inl[s0 as usize]
            } else {
                0u32
            };
            let _ = put(
                &mut out,
                loc,
                has_inl,
                iv,
                Inst { op: O_UNREACHABLE, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE },
            );
        }
    }
    for x in 0..b.scopes.len() {
        let sc = b.scopes[x];
        if sc.root == VNONE {
            continue;
        }
        let v = map_val(&vals, ni, sc.root);
        if v != VNONE {
            out.scopes.push(Scope { site: sc.site, group: sc.group, root: v });
        }
    }
    pk.bodies[bi] = out.compact();
}

/// Lower every axiom in every defined body of `pk` into runtime trap checks.
pub(package) fn check_package(pk: &mut Package) {
    for bi in 0..pk.bodies.len() {
        check_body(pk, bi);
    }
    if pk.ext_sums.len() != 0 {
        for s in 0..pk.syms.len() {
            if pk.ext_summary(s as u32).is_some() {
                let mut es = pk.ext_summary(s as u32).unwrap();
                es.ret_flags = 0;
                es.ret_rel = 0;
                es.rel0 = 0;
                es.rel1 = 0;
                let _ = pk.set_ext_summary(s as u32, es);
            }
        }
    }
}
