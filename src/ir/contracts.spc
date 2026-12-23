// Core IR contract-site skipping and entry/return/invariant fact extraction.
// Kept outside `ir::core` so `CoreArena` remains sealed and opaque across these passes.
import ast::ast as *;
import lexer::token_type as tt;
import ir::core as *;

/// Skip each contract check of `b` the build does not run: every one, or with `keep_checks` only the
/// `decreases` measures and the ghost code (`assert .. by`, lemma calls), which have no run-time
/// check. A conversion into a pattern type (`CT_PATTERN`) runs with `keep_pats`: the build did not
/// prove it, or runs the contract checks. A skipped chain's blocks become empty `unreachable` ones, so
/// no later pass reads the check (the inliner's vet rejects an assertion).
/// `req`, the body's module syntax when every call of the body's function is proved (the build
/// proves, and C calls no `@export`), else null: a skipped `requires` then holds at the entry, and its
/// range of a parameter is noted (`entry_ranges`; usize 32-bit under `ptr32`).
pub(package) fn skip_contracts(b: &mut CoreBody, keep_checks: bool, keep_pats: bool, req: *const Ast, ptr32: bool) {
    for i in 0..b.contracts.len() {
        let k = b.contracts[i].kind;
        if k == CT_PATTERN && !keep_pats || k != CT_PATTERN && (!keep_checks || k == CT_DECREASES || k == CT_PANICS || is_ghost_site(
            k,
        )) {
            if k == CT_REQUIRES && req != null {
                note_requires(b, i, unsafe &*req, ptr32);
            } else if k == CT_ENSURES && req != null && b.returns == 1 {
                note_ensures(b, i, unsafe &*req, ptr32);
            } else if k == CT_INVARIANT && req != null && is_pure_assumed_site(b, i, unsafe &*req) {
                // Keep pure proved loop invariants as `TM_ASSERT(CP_ASSUME)` so LIR lowers them to
                // zero-cost `O_ASSUME(AK_COND)` facts for range narrowing and bounds elimination.
                continue;
            }
            skip_site(b, i);
        }
    }
}

// Whether type `ty` is a primitive non-`int` integer or bool scalar lowerable directly to LIR.
const fn is_lowerable_int_or_bool(a: &Ast, ty: TypeId) bool {
    if ty == TYPE_NONE {
        return false;
    }
    let y = *a.type_at(ty);
    if y.kind != TypeKind::TYPE_BUILTIN {
        return false;
    }
    let bt = unsafe y.as_data.builtin;
    return bt == BuiltinType::BT_BOOL || bt_int_width(bt, false) != 0;
}

// Whether a proved `CT_INVARIANT` site `i` consists solely of pure primitive scalar comparisons
// terminating in `TM_ASSERT(CP_ASSUME)` (no calls, no drops, no `int` math type, no side effects).
fn is_pure_assumed_site(b: &CoreBody, i: usize, a: &Ast) bool {
    let s = b.contracts[i];
    if s.check as usize >= b.blocks_len() {
        return false;
    }
    let ct = b.block(s.check).term;
    if ct.kind != TM_ASSERT || ct.proved != CP_ASSUME {
        return false;
    }
    let mut bits = Vector::<u64>::new();
    bits.resize_default((b.blocks_len() + 63) / 64);
    site_mark(b, s, &mut bits);
    let mut nblks: u32 = 0;
    for blk in 0..b.blocks_len() as u32 {
        if !in_blocks(&bits, blk) {
            continue;
        }
        nblks += 1;
        if nblks > 8 {
            return false;
        }
        let bk = b.block(blk);
        let tm = bk.term;
        if tm.kind == TM_ASSERT {
            if blk != s.check || tm.proved != CP_ASSUME {
                return false;
            }
        } else if tm.kind != TM_GOTO && tm.kind != TM_SWITCH {
            return false;
        }
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = b.stmt(j);
            if st.kind == ST_STORAGE_LIVE || st.kind == ST_STORAGE_DEAD {
                continue;
            }
            if st.kind != ST_ASSIGN {
                return false;
            }
            let pl = b.place(st.place);
            if pl.proj_len != 0 || !is_lowerable_int_or_bool(a, b.local(pl.base).ty) {
                return false;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == RV_USE {
                let op = b.operand(rv.a);
                if !is_lowerable_int_or_bool(a, op.ty) {
                    return false;
                }
            } else if rv.kind == RV_UNARY {
                let op = b.operand(rv.a);
                if !is_lowerable_int_or_bool(a, op.ty) {
                    return false;
                }
                if rv.c != tt::TokenType::Bang as u8 && rv.c != tt::TokenType::Tilde as u8 {
                    return false;
                }
            } else if rv.kind == RV_BINARY {
                let oa = b.operand(rv.a);
                let ob = b.operand(rv.b);
                if !is_lowerable_int_or_bool(a, oa.ty) || !is_lowerable_int_or_bool(a, ob.ty) {
                    return false;
                }
                let op = rv.c;
                let is_cmp = op == tt::TokenType::EqualEqual as u8 || op == tt::TokenType::BangEqual as u8 || op == tt::TokenType::LessThan as u8 || op == tt::TokenType::LessThanEqual as u8 || op == tt::TokenType::GreaterThan as u8 || op == tt::TokenType::GreaterThanEqual as u8;
                let is_bit = op == tt::TokenType::Ampersand as u8 || op == tt::TokenType::Pipe as u8 || op == tt::TokenType::Caret as u8;
                if !is_cmp && !is_bit {
                    return false;
                }
            } else {
                return false;
            }
        }
    }
    return nblks > 0;
}

// Whether block `blk` reaches `target` when `cl == false` solely through gotos and `&&` false-edges
// (`TM_SWITCH` on `cl` taking default `t0`) without overwriting `cl`.
const fn reaches_check_false(b: &CoreBody, blk: BlockId, target: BlockId, cl: u32) bool {
    let mut cur = blk;
    for _ in 0..16 {
        if cur == target {
            return true;
        }
        let bk = b.block(cur);
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = b.stmt(j);
            if st.kind == ST_ASSIGN && b.place(st.place).base == cl {
                return false;
            }
        }
        let tm = bk.term;
        if tm.kind == TM_GOTO || tm.kind == TM_DROP {
            cur = tm.t0;
            continue;
        }
        if tm.kind == TM_SWITCH && tm.sw_len == 1 {
            let so = b.operand(tm.a);
            let on_cl = (so.kind == OP_COPY || so.kind == OP_MOVE) && b.place(so.data).proj_len == 0 && b.place(so.data).base == cl;
            if on_cl && (b.switch_pair(tm.sw_start as usize) >> 32) as u32 == 1 {
                cur = tm.t0;
                continue;
            }
        }
        return false;
    }
    return false;
}

// Find the `RV_BINARY` assigned to local `cl` in block `blk` (directly or via one `RV_USE` temp).
fn note_block_compare(b: &mut CoreBody, blk: BlockId, cl: u32, a: &Ast, ptr32: bool, for_ret: bool) {
    let bk = b.block(blk);
    let mut src = u32::MAX;
    for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
        let st = b.stmt(j);
        if st.kind != ST_ASSIGN || b.place(st.place).base != cl || b.place(st.place).proj_len != 0 {
            continue;
        }
        let rv = b.rvalue(st.rvalue);
        if rv.kind == RV_BINARY {
            note_compare(b, blk, rv.a, rv.b, rv.c, a, ptr32, for_ret);
            return;
        }
        if rv.kind == RV_USE {
            let op = b.operand(rv.a);
            if (op.kind == OP_COPY || op.kind == OP_MOVE) && b.place(op.data).proj_len == 0 {
                src = b.place(op.data).base;
            }
        }
    }
    if src == u32::MAX {
        return;
    }
    for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
        let st = b.stmt(j);
        if st.kind != ST_ASSIGN || b.place(st.place).base != src || b.place(st.place).proj_len != 0 {
            continue;
        }
        let rv = b.rvalue(st.rvalue);
        if rv.kind == RV_BINARY {
            note_compare(b, blk, rv.a, rv.b, rv.c, a, ptr32, for_ret);
            return;
        }
    }
}

// Walk `&&` conjunct blocks starting at `cur` up to `stop` (`s.check`), extracting each comparison on
// `cl` that must hold for the contract assertion to pass.
// Collect every block in the `&&` chain feeding `cl` that must hold for the contract assertion to pass.
fn collect_and_chain(
    b: &CoreBody,
    bits: &Vector<u64>,
    cur: BlockId,
    stop: BlockId,
    cl: u32,
    depth: u32,
    out: &mut Vector<BlockId>,
)
    panics if true
{
    if depth == 0 || !in_blocks(bits, cur) {
        return;
    }
    let tm = b.block(cur).term;
    if tm.kind == TM_SWITCH && tm.sw_len == 1 {
        let so = b.operand(tm.a);
        let on_cl = (so.kind == OP_COPY || so.kind == OP_MOVE) && b.place(so.data).proj_len == 0 && b.place(so.data).base == cl;
        let entry = b.switch_pair(tm.sw_start as usize);
        let val = (entry >> 32) as u32;
        let rhs = entry as u32;
        if on_cl && val == 1 && reaches_check_false(b, tm.t0, stop, cl) {
            out.push(cur);
            collect_and_chain(b, bits, rhs, tm.t0, cl, depth - 1, out);
            if tm.t0 != stop {
                collect_and_chain(b, bits, tm.t0, stop, cl, depth - 1, out);
            }
        }
        return;
    }
    if cur == stop || tm.kind == TM_GOTO && reaches_check_false(b, tm.t0, stop, cl) {
        out.push(cur);
        return;
    }
    if (tm.kind == TM_GOTO || tm.kind == TM_CALL || tm.kind == TM_DROP) && tm.t0 != cur {
        collect_and_chain(b, bits, tm.t0, stop, cl, depth - 1, out);
    }
}

/// The range and pairwise parameter relations that `requires` site `i` of `b` states (`entry_ranges`, `entry_rels`).
fn note_requires(b: &mut CoreBody, i: usize, a: &Ast, ptr32: bool)
    panics if true
{
    let s = b.contracts[i];
    let t = b.block(s.check).term;
    if t.kind != TM_ASSERT {
        return;
    }
    let co = b.operand(t.a);
    if co.kind != OP_COPY && co.kind != OP_MOVE {
        return;
    }
    let cl = b.place(co.data).base;
    let mut bits = Vector::<u64>::new();
    bits.resize_default((b.blocks_len() + 63) / 64);
    site_mark(b, s, &mut bits);
    let mut blks = Vector::<BlockId>::new();
    collect_and_chain(b, &bits, s.chain, s.check, cl, 16, &mut blks);
    for k in 0..blks.len() {
        note_block_compare(b, blks[k], cl, a, ptr32, false);
    }
}

/// The return-value integer range that `ensures` site `i` of `b` states (`entry_ranges` under `RET_RANGE_LOCAL`).
fn note_ensures(b: &mut CoreBody, i: usize, a: &Ast, ptr32: bool)
    panics if true
{
    let s = b.contracts[i];
    let t = b.block(s.check).term;
    if t.kind != TM_ASSERT {
        return;
    }
    let co = b.operand(t.a);
    if co.kind != OP_COPY && co.kind != OP_MOVE {
        return;
    }
    let cl = b.place(co.data).base;
    let mut bits = Vector::<u64>::new();
    bits.resize_default((b.blocks_len() + 63) / 64);
    site_mark(b, s, &mut bits);
    let mut blks = Vector::<BlockId>::new();
    collect_and_chain(b, &bits, s.chain, s.check, cl, 16, &mut blks);
    for k in 0..blks.len() {
        note_block_compare(b, blks[k], cl, a, ptr32, true);
    }
}

// Whether type `ty` is an infinite-precision specification integer (`int` or `nat`).
const fn is_math_int(a: &Ast, ty: TypeId) bool {
    let t = *a.type_at(ty);
    if t.kind != TypeKind::TYPE_BUILTIN {
        return false;
    }
    let bt = t.builtin();
    return bt == BuiltinType::BT_INT || bt == BuiltinType::BT_NAT;
}

// Resolve an operand in `blk` to an integer/null constant: `(ok, val, is_signed)`.
// Peels at most one local `RV_USE` or lossless `RV_CAST` (to `int`/`nat` or zero pointer cast).
const fn resolve_const_int(b: &CoreBody, blk: BlockId, x: OperandId, a: &Ast) (bool, u64, bool) {
    let o = b.operand(x);
    if o.kind == OP_CONST && b.constant(o.data).kind == CK_INT {
        let ct = *a.type_at(b.constant(o.data).ty);
        let csg = ct.kind == TypeKind::TYPE_BUILTIN && !bt_is_unsigned(ct.builtin());
        return true, b.constant(o.data).val as u64, csg;
    }
    if o.kind != OP_COPY && o.kind != OP_MOVE {
        return false, 0, false;
    }
    let pl = b.place(o.data);
    if pl.proj_len != 0 || pl.base < b.returns + b.args {
        return false, 0, false;
    }
    let bk = b.block(blk);
    let mut found = false;
    let mut val: u64 = 0;
    let mut csg = false;
    for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
        let st = b.stmt(j);
        if st.kind != ST_ASSIGN || b.place(st.place).base != pl.base || b.place(st.place).proj_len != 0 {
            continue;
        }
        if found {
            return false, 0, false;
        }
        let rv = b.rvalue(st.rvalue);
        if rv.kind == RV_USE || rv.kind == RV_CAST {
            let so = b.operand(rv.a);
            if so.kind == OP_CONST && b.constant(so.data).kind == CK_INT {
                let cv = b.constant(so.data).val as u64;
                if rv.kind == RV_USE || cv == 0 || is_math_int(a, rv.target) {
                    let ct = *a.type_at(b.constant(so.data).ty);
                    found = true;
                    val = cv;
                    csg = ct.kind == TypeKind::TYPE_BUILTIN && !bt_is_unsigned(ct.builtin());
                    continue;
                }
            }
        }
        return false, 0, false;
    }
    return found, val, csg;
}

// Resolve operand `x` in `blk` to a PlaceId directly or via one local `RV_USE` / lossless `as int` `RV_CAST`.
const fn resolve_place(b: &CoreBody, blk: BlockId, x: OperandId, a: &Ast) PlaceId {
    let o = b.operand(x);
    if o.kind != OP_COPY && o.kind != OP_MOVE {
        return IR_NONE;
    }
    let pid = o.data;
    let pl = b.place(pid);
    if pl.proj_len != 0 || pl.base < b.returns + b.args {
        return pid;
    }
    let bk = b.block(blk);
    let mut found = IR_NONE;
    for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
        let st = b.stmt(j);
        if st.kind != ST_ASSIGN || b.place(st.place).base != pl.base || b.place(st.place).proj_len != 0 {
            continue;
        }
        if found != IR_NONE {
            return IR_NONE;
        }
        let rv = b.rvalue(st.rvalue);
        if rv.kind == RV_USE || rv.kind == RV_CAST && is_math_int(a, rv.target) {
            let so = b.operand(rv.a);
            if so.kind == OP_COPY || so.kind == OP_MOVE {
                found = so.data;
                continue;
            }
        }
        return IR_NONE;
    }
    return found;
}

// Whether two places name the same base local and exact same projection chain.
const fn same_place(b: &CoreBody, p1: PlaceId, p2: PlaceId) bool {
    if p1 == p2 {
        return true;
    }
    let a = b.place(p1);
    let c = b.place(p2);
    if a.base != c.base || a.proj_len != c.proj_len {
        return false;
    }
    for k in 0..a.proj_len {
        let x = b.proj(a.proj_start + k);
        let y = b.proj(c.proj_start + k);
        if x.kind != y.kind || x.data != y.data || x.sub != y.sub {
            return false;
        }
    }
    return true;
}

// Whether `pid` is a parameter field path: optional single `PJ_DEREF` of a reference parameter,
// followed by 1+ `PJ_FIELD` projections. Under `for_ret`, the field must be immutable across the call.
const fn is_param_field(b: &CoreBody, pid: PlaceId, a: &Ast, for_ret: bool) bool {
    if pid == IR_NONE || pid as usize >= b.places_len() {
        return false;
    }
    let pl = b.place(pid);
    if pl.base < b.returns || pl.base >= b.returns + b.args || pl.proj_len == 0 {
        return false;
    }
    let mut idx: u32 = 0;
    if b.proj(pl.proj_start).kind == PJ_DEREF {
        let bty = *a.type_at(b.local(pl.base).ty);
        if bty.kind != TypeKind::TYPE_REFERENCE {
            return false;
        }
        if for_ret && (bty.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 || b.local(pl.base).is_mutable) {
            return false;
        }
        idx = 1;
    } else if for_ret && b.local(pl.base).is_mutable {
        return false;
    }
    if idx >= pl.proj_len {
        return false;
    }
    for k in idx..pl.proj_len {
        if b.proj(pl.proj_start + k).kind != PJ_FIELD {
            return false;
        }
    }
    return true;
}

// Map comparison token `op` to `(swap, REL_*)`, or `(false, u64::MAX)`.
const fn rel_of_op(op: u8) (bool, u64) {
    if op == tt::TokenType::EqualEqual as u8 {
        return false, REL_EQ;
    }
    if op == tt::TokenType::BangEqual as u8 {
        return false, REL_NE;
    }
    if op == tt::TokenType::LessThan as u8 {
        return false, REL_LT;
    }
    if op == tt::TokenType::LessThanEqual as u8 {
        return false, REL_LE;
    }
    if op == tt::TokenType::GreaterThan as u8 {
        return true, REL_LT;
    }
    if op == tt::TokenType::GreaterThanEqual as u8 {
        return true, REL_LE;
    }
    return false, u64::MAX;
}

// Compute tight `[lo, hi]` from `val <o> c` for an integer of width `w` and signedness `sg`.
const fn range_of_cmp(o: u8, c: u64, w: u32, sg: bool) (bool, u64, u64) {
    let m = if w >= 64 {
        ~0u64
    } else {
        (1u64 << w as u64) - 1
    };
    let (tmin, tmax) = if sg {
        (~0u64 << (w - 1) as u64, m >> 1)
    } else {
        (0u64, m)
    };
    let less = |a: u64, z: u64| if sg {
        a as i64 < z as i64
    } else {
        a < z
    };
    let (mut lo, mut hi) = (tmin, tmax);
    if o == tt::TokenType::LessThan as u8 {
        if !less(tmin, c) {
            return false, 0, 0;
        }
        hi = c.wrapping_sub(1);
    } else if o == tt::TokenType::LessThanEqual as u8 {
        hi = c;
    } else if o == tt::TokenType::GreaterThan as u8 {
        if !less(c, tmax) {
            return false, 0, 0;
        }
        lo = c.wrapping_add(1);
    } else if o == tt::TokenType::GreaterThanEqual as u8 {
        lo = c;
    } else if o == tt::TokenType::EqualEqual as u8 {
        lo = c;
        hi = c;
    } else if o == tt::TokenType::BangEqual as u8 && c == tmin {
        lo = c.wrapping_add(1);
    } else if o == tt::TokenType::BangEqual as u8 && c == tmax {
        hi = c.wrapping_sub(1);
    } else {
        return false, 0, 0;
    }
    return true, lo, hi;
}

const fn flip_cmp(op: u8) u8 {
    if op == tt::TokenType::LessThan as u8 {
        return tt::TokenType::GreaterThan as u8;
    }
    if op == tt::TokenType::LessThanEqual as u8 {
        return tt::TokenType::GreaterThanEqual as u8;
    }
    if op == tt::TokenType::GreaterThan as u8 {
        return tt::TokenType::LessThan as u8;
    }
    if op == tt::TokenType::GreaterThanEqual as u8 {
        return tt::TokenType::LessThanEqual as u8;
    }
    return op;
}

// Classify a resolved place for `note_compare`:
// kind 0 = none, kind 1 = scalar param/ret local (id = LocalId or REL_RET_LOCAL), kind 2 = param field (id = PlaceId).
const fn classify_place(b: &CoreBody, pid: PlaceId, a: &Ast, for_ret: bool) (u8, u32, TypeId) {
    if pid == IR_NONE {
        return 0, u32::MAX, TYPE_NONE;
    }
    let pl = b.place(pid);
    if pl.proj_len == 0 {
        if for_ret && b.returns == 1 && pl.base == 0 {
            return 1, REL_RET_LOCAL, b.local(0).ty;
        }
        if pl.base >= b.returns && pl.base < b.returns + b.args {
            if !for_ret || !b.local(pl.base).is_mutable {
                return 1, pl.base, b.local(pl.base).ty;
            }
        }
        return 0, u32::MAX, TYPE_NONE;
    }
    if is_param_field(b, pid, a, for_ret) {
        return 2, pid, pl.ty;
    }
    return 0, u32::MAX, TYPE_NONE;
}

// `entry_ranges` / `entry_rels` / `entry_nonnull` / `entry_field_ranges` / `entry_field_rels` of `x op y`.
fn note_compare(b: &mut CoreBody, blk: BlockId, x: OperandId, y: OperandId, op: u8, a: &Ast, ptr32: bool, for_ret: bool) {
    let rx = resolve_place(b, blk, x, a);
    let ry = resolve_place(b, blk, y, a);
    let (ckx, cvx, csgx) = resolve_const_int(b, blk, x, a);
    let (cky, cvy, csgy) = resolve_const_int(b, blk, y, a);
    let (kx, idx, tx) = classify_place(b, rx, a, for_ret);
    let (ky, idy, ty) = classify_place(b, ry, a, for_ret);
    // 1. Pointer non-null: `p != null` (requires) or `r != null` (ensures).
    if op == tt::TokenType::BangEqual as u8 {
        if kx == 1 && cky && cvy == 0 && a.type_at(tx).kind == TypeKind::TYPE_POINTER {
            if for_ret && idx == REL_RET_LOCAL {
                b.entry_nonnull |= 1u64;
                return;
            }
            if !for_ret && idx >= b.returns && idx - b.returns < 63 {
                b.entry_nonnull |= 1u64 << (1 + idx - b.returns) as u64;
                return;
            }
        }
        if ky == 1 && ckx && cvx == 0 && a.type_at(ty).kind == TypeKind::TYPE_POINTER {
            if for_ret && idy == REL_RET_LOCAL {
                b.entry_nonnull |= 1u64;
                return;
            }
            if !for_ret && idy >= b.returns && idy - b.returns < 63 {
                b.entry_nonnull |= 1u64 << (1 + idy - b.returns) as u64;
                return;
            }
        }
    }
    // 2. Pairwise relation: param-param, ret-param, param-field, ret-field, or field-field.
    if kx != 0 && ky != 0 {
        // Under `ensures`, at least one side must be `ret` (`REL_RET_LOCAL`), and not both.
        if for_ret && !((kx == 1 && idx == REL_RET_LOCAL) != (ky == 1 && idy == REL_RET_LOCAL)) {
            return;
        }
        if kx == ky && idx == idy || kx == 2 && ky == 2 && same_place(b, idx, idy) {
            return;
        }
        let lx = *a.type_at(tx);
        let ly = *a.type_at(ty);
        if lx.kind == TypeKind::TYPE_BUILTIN && ly.kind == TypeKind::TYPE_BUILTIN {
            let btx = lx.builtin();
            let bty = ly.builtin();
            let wx = bt_int_width(btx, ptr32);
            let wy = bt_int_width(bty, ptr32);
            let sgx = !bt_is_unsigned(btx);
            let sgy = !bt_is_unsigned(bty);
            if wx != 0 && wx <= 64 && wx == wy && sgx == sgy {
                let (sw, rc) = rel_of_op(op);
                if rc != u64::MAX {
                    let (k1, id1, k2, id2) = if sw {
                        (ky, idy, kx, idx)
                    } else {
                        (kx, idx, ky, idy)
                    };
                    if k1 == 1 && k2 == 1 {
                        if id1 <= FREL_ID_MASK as u32 && id2 <= FREL_ID_MASK as u32 {
                            let rec = id1 as u64 << 36 | id2 as u64 << 12 | sgx as u64 << 8 | rc;
                            let mut dup = false;
                            for e in 0..b.entry_rels.len() {
                                if b.entry_rels[e] == rec {
                                    dup = true;
                                    break;
                                }
                            }
                            if !dup {
                                b.entry_rels.push(rec);
                            }
                        }
                    } else if id1 <= FREL_ID_MASK as u32 && id2 <= FREL_ID_MASK as u32 {
                        let rec = pick(k1 == 2, FREL_L_FIELD, 0u64) | id1 as u64 << FREL_L_SHIFT | pick(
                            k2 == 2,
                            FREL_R_FIELD,
                            0u64,
                        ) | id2 as u64 << FREL_R_SHIFT | sgx as u64 << 8 | rc;
                        let mut dup = false;
                        for e in 0..b.entry_field_rels.len() {
                            if b.entry_field_rels[e] == rec {
                                dup = true;
                                break;
                            }
                        }
                        if !dup {
                            b.entry_field_rels.push(rec);
                        }
                    }
                }
            }
        }
        return;
    }
    // 3. Value-to-constant range: param/ret range (`entry_ranges`) or entry field range (`entry_field_ranges`).
    let (ek, eid, ety, cv, csg, o) = if kx != 0 && cky {
        (kx, idx, tx, cvy, csgy, op)
    } else if ky != 0 && ckx {
        (ky, idy, ty, cvx, csgx, flip_cmp(op))
    } else {
        return;
    };
    // Under `ensures`, only `ret <op> CONST` is a return range (not post-call param/field ranges).
    if for_ret && !(ek == 1 && eid == REL_RET_LOCAL) {
        return;
    }
    let ly = *a.type_at(ety);
    if ly.kind != TypeKind::TYPE_BUILTIN {
        return;
    }
    let bt = ly.builtin();
    let w = bt_int_width(bt, ptr32);
    if w == 0 || w > 64 {
        return;
    }
    let sg = !bt_is_unsigned(bt);
    // Reject constants (e.g. from `as int`) that lie outside the target type's representable range.
    let mask = if w >= 64 {
        ~0u64
    } else {
        (1u64 << w as u64) - 1
    };
    let (tmin, tmax) = if sg {
        (~0u64 << (w - 1) as u64, mask >> 1)
    } else {
        (0u64, mask)
    };
    if sg {
        if !csg && cv > tmax || csg && (cv as i64 < tmin as i64 || cv as i64 > tmax as i64) {
            return;
        }
    } else if csg && cv as i64 < 0 || cv > tmax {
        return;
    }
    let (ok, lo, hi) = range_of_cmp(o, cv, w, sg);
    if !ok {
        return;
    }
    let less = |a: u64, z: u64| if sg {
        a as i64 < z as i64
    } else {
        a < z
    };
    if ek == 1 {
        let key = if for_ret {
            RET_RANGE_LOCAL as u64
        } else {
            eid as u64
        };
        for e in 0..b.entry_ranges.len() / 3 {
            if b.entry_ranges[3 * e] >> 1 == key {
                let (ol, oh) = (b.entry_ranges[3 * e + 1], b.entry_ranges[3 * e + 2]);
                b.entry_ranges[3 * e + 1] = pick(less(ol, lo), lo, ol);
                b.entry_ranges[3 * e + 2] = pick(less(hi, oh), hi, oh);
                return;
            }
        }
        b.entry_ranges.push(key << 1 | sg as u64);
        b.entry_ranges.push(lo);
        b.entry_ranges.push(hi);
        return;
    }
    // `ek == 2`: entry field range (`requires s.len > 0`, `self.repr.small.len >= 0x80`, ...).
    for e in 0..b.entry_field_ranges.len() / 3 {
        let ep = (b.entry_field_ranges[3 * e] >> 1) as PlaceId;
        if same_place(b, ep, eid) && (b.entry_field_ranges[3 * e] & 1) == sg as u64 {
            let (ol, oh) = (b.entry_field_ranges[3 * e + 1], b.entry_field_ranges[3 * e + 2]);
            b.entry_field_ranges[3 * e + 1] = pick(less(ol, lo), lo, ol);
            b.entry_field_ranges[3 * e + 2] = pick(less(hi, oh), hi, oh);
            return;
        }
    }
    b.entry_field_ranges.push(eid as u64 << 1 | sg as u64);
    b.entry_field_ranges.push(lo);
    b.entry_field_ranges.push(hi);
}

/// The blocks of `b` that no build runs, as bits: all of them for the body of a spec function or a lemma
/// (`whole`); else those of the contract sites, every site but a pattern type's without `checks_run`, else
/// the ghost code and the measures (as `skip_contracts`). A read in them moves nothing and uses no value:
/// the borrow check skips it.
pub(package) fn ghost_blocks(b: &CoreBody, checks_run: bool, whole: bool) Vector<u64> {
    let mut out = Vector::<u64>::new();
    if whole {
        out.resize_default((b.blocks_len() + 63) / 64);
        for i in 0..b.blocks_len() {
            out.set(i / 64, out[i / 64] | 1u64 << (i % 64) as u64);
        }
        return out;
    }
    for i in 0..b.contracts.len() {
        let s = b.contracts[i];
        if s.kind == CT_PATTERN || checks_run && s.kind != CT_DECREASES && s.kind != CT_PANICS && !is_ghost_site(s.kind) {
            continue;
        }
        if out.len() == 0 {
            out.resize_default((b.blocks_len() + 63) / 64);
        }
        site_mark(b, s, &mut out);
    }
    return out;
}

/// The block a jump of `b` to `blk` reaches: past a site that starts there, which the evaluator does not
/// run (a body it runs before the proofs still holds the site): a ghost site, a `panics if` (where the
/// function may panic, no check), and with `all` a contract check too (no `-fcontract-checks`, no proof
/// run: a clause may call a spec function).
pub(package) const fn past_site(b: &CoreBody, blk: BlockId, all: bool) BlockId {
    for i in 0..b.contracts.len() {
        let s = b.contracts[i];
        if s.chain == blk && (all || is_ghost_site(s.kind) || s.kind == CT_PANICS || s.kind == CT_DECREASES) {
            return s.cont;
        }
    }
    return blk;
}

/// Skip contract check `i` of `b` (`skip_contracts`).
pub(package) fn skip_site(b: &mut CoreBody, i: usize)
    panics if true
{
    let s = b.contracts[i];
    let mut bits = Vector::<u64>::new();
    bits.resize_default((b.blocks_len() + 63) / 64);
    site_mark(b, s, &mut bits);
    // Every edge into the check goes to its continuation: the site's predecessor's, and the edges of
    // the blocks the drop elaboration put before it (a local dropped before an `ensures`).
    for blk in 0..b.blocks_len() {
        if in_blocks(&bits, blk as u32) {
            continue;
        }
        let t = b.block(blk as u32).term;
        if t.kind == TM_SWITCH {
            for k in t.sw_start..t.sw_start + t.sw_len {
                let e = b.switch_pair(k as usize);
                if e as u32 == s.chain {
                    b.set_switch_target(k as usize, s.cont);
                }
            }
        }
        if t.kind != TM_RETURN && t.kind != TM_UNREACHABLE && t.t0 == s.chain {
            let mut nt = t;
            nt.t0 = s.cont;
            b.set_term(blk as u32, nt);
        }
    }
    for blk in 0..b.blocks_len() {
        if in_blocks(&bits, blk as u32) {
            let sp = b.block(blk as u32).term.span;
            b.set_block_unreachable(blk as u32, sp);
        }
    }
}

fn collect_tail_ensures(b: &CoreBody, jumps: &Vector<BlockId>, out: &mut Vector<usize>)
    panics if true
{
    for j in 0..jumps.len() {
        let call = jumps[j];
        if call as usize >= b.blocks_len() || b.block(call).term.kind != TM_CALL {
            continue;
        }
        let mut x = b.block(call).term.t0;
        for _k in 0..b.blocks_len() {
            let mut site = b.contracts.len();
            for i in 0..b.contracts.len() {
                if b.contracts[i].pred == x && b.contracts[i].kind == CT_ENSURES && b.block(x).term.t0 == b.contracts[i].chain {
                    site = i;
                }
            }
            if site < b.contracts.len() {
                let mut dup = false;
                for q in 0..out.len() {
                    if out[q] == site {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    out.push(site);
                }
                x = b.contracts[site].cont;
                continue;
            }
            let t = b.block(x).term;
            if t.kind != TM_GOTO {
                break;
            }
            x = t.t0;
        }
    }
}

/// Skip the `ensures` checks on the path from each call of `b`'s function to itself that the
/// tail-call pass converted in `conv` (a copy of `b` whose `ensures` checks were skipped, then
/// converted): the jump replaces those checks, which the proof covers.
pub(package) fn skip_tail_ensures(b: &mut CoreBody, conv: &CoreBody)
    panics if true
{
    let mut sites = Vector::<usize>::new();
    collect_tail_ensures(b, &conv.tail_jumps, &mut sites);
    for k in 0..sites.len() {
        skip_site(b, sites[k]);
    }
}

// Encode a `PJ_FIELD` projection: positional index in low 31 bits, or field decl `NodeId` with bit 31 set
// when `data == IR_NONE` (named struct fields in Core IR carry their `NodeId` in `sub`).
const fn inv_field_key(p: Projection) u32 {
    if p.data != IR_NONE {
        return p.data;
    }
    if p.sub != NODE_NONE {
        return p.sub | 0x80000000u32;
    }
    return IR_NONE;
}

// Resolve operand `x` in invariant body `ib` (at block `blk`) to a 1- or 2-level field path of `self`
// (param local `ib.returns`), returning `(true, f1, sub1)` where `sub1 == IR_NONE` for a direct field.
const fn inv_self_field(ib: &CoreBody, blk: BlockId, x: OperandId, ia: &Ast) (bool, u32, u32) {
    let pid = resolve_place(ib, blk, x, ia);
    if pid == IR_NONE {
        return false, 0, IR_NONE;
    }
    let pl = ib.place(pid);
    if pl.base != ib.returns || pl.proj_len == 0 {
        return false, 0, IR_NONE;
    }
    let mut start: u32 = 0;
    if ib.proj(pl.proj_start).kind == PJ_DEREF {
        start = 1;
    }
    let rem = pl.proj_len - start;
    if rem == 1 {
        let p0 = ib.proj(pl.proj_start + start);
        if p0.kind == PJ_FIELD {
            let k0 = inv_field_key(p0);
            if k0 != IR_NONE {
                return true, k0, IR_NONE;
            }
        }
    } else if rem == 2 {
        let p0 = ib.proj(pl.proj_start + start);
        let p1 = ib.proj(pl.proj_start + start + 1);
        if p0.kind == PJ_FIELD && p1.kind == PJ_FIELD {
            let k0 = inv_field_key(p0);
            let k1 = inv_field_key(p1);
            if k0 != IR_NONE && k1 != IR_NONE {
                return true, k0, k1;
            }
        }
    }
    return false, 0, IR_NONE;
}

// Recognize `self.f % k` or `self.f & (k - 1)` (power-of-two `k > 1`) assigned to operand `x` in `blk`.
const fn inv_self_rem(ib: &CoreBody, blk: BlockId, x: OperandId, ia: &Ast) (bool, u32, u32, u64) {
    let o = ib.operand(x);
    if o.kind != OP_COPY && o.kind != OP_MOVE {
        return false, 0, IR_NONE, 0;
    }
    let pl = ib.place(o.data);
    if pl.proj_len != 0 || pl.base < ib.returns + ib.args {
        return false, 0, IR_NONE, 0;
    }
    let bk = ib.block(blk);
    for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
        let st = ib.stmt(j);
        if st.kind != ST_ASSIGN || ib.place(st.place).base != pl.base || ib.place(st.place).proj_len != 0 {
            continue;
        }
        let rv = ib.rvalue(st.rvalue);
        if rv.kind != RV_BINARY {
            return false, 0, IR_NONE, 0;
        }
        if rv.c == tt::TokenType::Percent as u8 {
            let (fx, f1, sub1) = inv_self_field(ib, blk, rv.a, ia);
            let (okc, cv, _sg) = resolve_const_int(ib, blk, rv.b, ia);
            if fx && okc && cv > 1 {
                return true, f1, sub1, cv;
            }
        } else if rv.c == tt::TokenType::Ampersand as u8 {
            let (fx, f1, sub1) = inv_self_field(ib, blk, rv.a, ia);
            let (okc, cv, _sg) = resolve_const_int(ib, blk, rv.b, ia);
            if fx && okc && cv > 0 && cv < u64::MAX && (cv + 1).is_power_of_two() {
                return true, f1, sub1, cv + 1;
            }
            let (fy, f2, sub2) = inv_self_field(ib, blk, rv.b, ia);
            let (okc2, cv2, _sg2) = resolve_const_int(ib, blk, rv.a, ia);
            if fy && okc2 && cv2 > 0 && cv2 < u64::MAX && (cv2 + 1).is_power_of_two() {
                return true, f2, sub2, cv2 + 1;
            }
        }
        return false, 0, IR_NONE, 0;
    }
    return false, 0, IR_NONE, 0;
}

// Whether block `blk` unconditionally returns constant `false` when `sw_loc` (the local just tested
// by a `TM_SWITCH` whose default arm enters `blk`, or `IR_NONE`) is `false` (`0`), following at most
// 16 `TM_GOTO` / `TM_DROP` hops and nested short-circuit `&&` switches.
const fn returns_bool_false(ib: &CoreBody, blk: BlockId, sw_loc: u32) bool {
    let mut cur = blk;
    let mut set_false = sw_loc == 0;
    let mut false_loc: u32 = sw_loc;
    for _ in 0..16 {
        if cur as usize >= ib.blocks_len() {
            return false;
        }
        let bk = ib.block(cur);
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = ib.stmt(j);
            if st.kind != ST_ASSIGN || ib.place(st.place).proj_len != 0 {
                continue;
            }
            let base = ib.place(st.place).base;
            let rv = ib.rvalue(st.rvalue);
            let mut is_f = false;
            if rv.kind == RV_USE {
                let o = ib.operand(rv.a);
                if o.kind == OP_CONST && ib.constant(o.data).kind == CK_BOOL && ib.constant(o.data).val == 0 {
                    is_f = true;
                } else if (o.kind == OP_COPY || o.kind == OP_MOVE) && ib.place(o.data).proj_len == 0 && false_loc != IR_NONE && ib.place(
                    o.data,
                ).base == false_loc {
                    is_f = true;
                }
            }
            if base == 0 {
                if !is_f {
                    return false;
                }
                set_false = true;
            } else if is_f {
                false_loc = base;
            } else if base == false_loc {
                false_loc = IR_NONE;
            }
        }
        if bk.term.kind == TM_RETURN {
            return set_false;
        }
        if bk.term.kind == TM_GOTO || bk.term.kind == TM_DROP {
            cur = bk.term.t0;
            continue;
        }
        if bk.term.kind == TM_SWITCH && bk.term.sw_len == 1 && (ib.switch_pair(bk.term.sw_start as usize) >> 32) as u32 == 1 && false_loc != IR_NONE {
            let co = ib.operand(bk.term.a);
            if (co.kind == OP_COPY || co.kind == OP_MOVE) && ib.place(co.data).proj_len == 0 && ib.place(co.data).base == false_loc {
                cur = bk.term.t0;
                continue;
            }
        }
        return false;
    }
    return false;
}

// Record one pure field fact from invariant comparison `x op y` (in block `blk` of `ib`) onto `out`.
fn note_inv_cmp(out: &mut Vector<FieldFact>, ib: &CoreBody, blk: BlockId, x: OperandId, y: OperandId, op: u8, ia: &Ast) {
    if out.len() >= 16 {
        return;
    }
    let (fx, f1, sub1) = inv_self_field(ib, blk, x, ia);
    let (fy, f2, sub2) = inv_self_field(ib, blk, y, ia);
    let ox = ib.operand(x);
    let oy = ib.operand(y);
    let x_null = ox.kind == OP_CONST && ib.constant(ox.data).kind == CK_INT && ib.constant(ox.data).val == 0 && (ox.ty == TYPE_NONE || ia.type_at(
        ox.ty,
    ).kind == TypeKind::TYPE_POINTER);
    let y_null = oy.kind == OP_CONST && ib.constant(oy.data).kind == CK_INT && ib.constant(oy.data).val == 0 && (oy.ty == TYPE_NONE || ia.type_at(
        oy.ty,
    ).kind == TypeKind::TYPE_POINTER);
    if op == tt::TokenType::BangEqual as u8 {
        if fx && y_null {
            out.push(
                FieldFact {
                    param: 0,
                    f1: f1,
                    sub1: sub1,
                    f2: 0,
                    sub2: IR_NONE,
                    op: op,
                    kind: FFK_FIELD_NONNULL,
                    val: 0,
                },
            );
            return;
        }
        if fy && x_null {
            out.push(
                FieldFact {
                    param: 0,
                    f1: f2,
                    sub1: sub2,
                    f2: 0,
                    sub2: IR_NONE,
                    op: op,
                    kind: FFK_FIELD_NONNULL,
                    val: 0,
                },
            );
            return;
        }
    }
    if fx && fy && (f1 != f2 || sub1 != sub2) {
        out.push(
            FieldFact { param: 0, f1: f1, sub1: sub1, f2: f2, sub2: sub2, op: op, kind: FFK_FIELD_CMP_FIELD, val: 0 },
        );
        return;
    }
    if fx {
        let (ok, cv, _sg) = resolve_const_int(ib, blk, y, ia);
        if ok {
            out.push(
                FieldFact {
                    param: 0,
                    f1: f1,
                    sub1: sub1,
                    f2: 0,
                    sub2: IR_NONE,
                    op: op,
                    kind: FFK_FIELD_CMP_CONST,
                    val: cv,
                },
            );
            return;
        }
    }
    if fy {
        let (ok, cv, _sg) = resolve_const_int(ib, blk, x, ia);
        if ok {
            out.push(
                FieldFact {
                    param: 0,
                    f1: f2,
                    sub1: sub2,
                    f2: 0,
                    sub2: IR_NONE,
                    op: flip_cmp(op),
                    kind: FFK_FIELD_CMP_CONST,
                    val: cv,
                },
            );
            return;
        }
    }
    if op == tt::TokenType::EqualEqual as u8 {
        let (ok_z1, cv1, _sg1) = resolve_const_int(ib, blk, y, ia);
        if ok_z1 && cv1 == 0 {
            let (rm, rf1, rsub1, rv) = inv_self_rem(ib, blk, x, ia);
            if rm {
                out.push(
                    FieldFact {
                        param: 0,
                        f1: rf1,
                        sub1: rsub1,
                        f2: 0,
                        sub2: IR_NONE,
                        op: op,
                        kind: FFK_FIELD_REM_ZERO,
                        val: rv,
                    },
                );
                return;
            }
        }
        let (ok_z2, cv2, _sg2) = resolve_const_int(ib, blk, x, ia);
        if ok_z2 && cv2 == 0 {
            let (rm, rf2, rsub2, rv) = inv_self_rem(ib, blk, y, ia);
            if rm {
                out.push(
                    FieldFact {
                        param: 0,
                        f1: rf2,
                        sub1: rsub2,
                        f2: 0,
                        sub2: IR_NONE,
                        op: op,
                        kind: FFK_FIELD_REM_ZERO,
                        val: rv,
                    },
                );
                return;
            }
        }
    }
}

/// Recognize a 0-arg `spec fn` body of the form `if sizeof(G) == 0 { ... } else { C / sizeof(G) }`
/// (with optional `as int`/`as nat` cast), returning `(true, C, gp_decl)` where `gp_decl` is the
/// `TYPE_GENERIC` parameter node of `G`. `stat_consts` supplies `(local_idx, val)` pairs for
/// `LS_STATIC_REF` immutable `const` locals (such as `isize::MAX`).
pub(package) fn spec_fn_const_div_sizeof(cb: &CoreBody, ca: &Ast, stat_consts: Slice<(u32, u64)>) (bool, u64, NodeId) {
    if cb.args != 0 || cb.returns != 1 || cb.blocks_len() < 3 {
        return false, 0, NODE_NONE;
    }
    let nl = cb.locals_len();
    if nl == 0 || nl > 128 {
        return false, 0, NODE_NONE;
    }
    // Per-local symbolic tag across the linear entry -> switch -> non-zero-branch path.
    // 0 = none, 1 = sizeof(gp), 2 = const(val), 3 = sizeof(gp) == 0, 4 = sizeof(gp) != 0, 5 = const / sizeof(gp)
    let mut lk = [0u8; 128];
    let mut lv = [0u64; 128];
    let mut lgp = [NODE_NONE; 128];
    for si in 0..stat_consts.len() {
        let (sl, sv) = stat_consts[si];
        if sl as usize < nl {
            lk[sl as usize] = 2;
            lv[sl as usize] = sv;
        }
    }
    let mut cur = cb.entry;
    let mut cond_gp: NodeId = NODE_NONE;
    let mut nz_blk: BlockId = IR_NONE;
    for _step in 0..8 {
        if cur as usize >= cb.blocks_len() {
            return false, 0, NODE_NONE;
        }
        let bk = cb.block(cur);
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = cb.stmt(j);
            if st.kind != ST_ASSIGN {
                continue;
            }
            let dp = cb.place(st.place);
            if dp.proj_len != 0 || dp.base as usize >= nl {
                continue;
            }
            let dl = dp.base as usize;
            lk[dl] = 0;
            lv[dl] = 0;
            lgp[dl] = NODE_NONE;
            let rv = cb.rvalue(st.rvalue);
            if rv.kind == RV_INTRINSIC && rv.c == IN_SIZEOF && rv.b != TYPE_NONE {
                let ty = *ca.type_at(rv.b);
                if ty.kind == TypeKind::TYPE_GENERIC && ty.as_data.decl != NODE_NONE {
                    lk[dl] = 1;
                    lgp[dl] = ty.as_data.decl;
                }
            } else if rv.kind == RV_USE || rv.kind == RV_CAST {
                let so = cb.operand(rv.a);
                if so.kind == OP_CONST && cb.constant(so.data).kind == CK_INT {
                    let cv = cb.constant(so.data).val as u64;
                    if rv.kind == RV_USE || cv == 0 || is_math_int(ca, rv.target) || !is_math_int(ca, rv.target) && cv as i64 >= 0 {
                        lk[dl] = 2;
                        lv[dl] = cv;
                    }
                } else if (so.kind == OP_COPY || so.kind == OP_MOVE) && cb.place(so.data).proj_len == 0 {
                    let sl = cb.place(so.data).base as usize;
                    if sl < nl && (rv.kind == RV_USE || is_math_int(ca, rv.target)) {
                        lk[dl] = lk[sl];
                        lv[dl] = lv[sl];
                        lgp[dl] = lgp[sl];
                    }
                }
            } else if rv.kind == RV_BINARY && (rv.c == tt::TokenType::EqualEqual as u8 || rv.c == tt::TokenType::BangEqual as u8) {
                let mut gp = NODE_NONE;
                let mut is_z = false;
                let oa = cb.operand(rv.a);
                let ob = cb.operand(rv.b);
                if (oa.kind == OP_COPY || oa.kind == OP_MOVE) && cb.place(oa.data).proj_len == 0 && cb.place(oa.data).base as usize < nl && lk[cb.place(
                    oa.data,
                ).base as usize] == 1 {
                    gp = lgp[cb.place(oa.data).base as usize];
                    let (okz, cz, _) = resolve_const_int(cb, cur, rv.b, ca);
                    is_z = okz && cz == 0 || (ob.kind == OP_COPY || ob.kind == OP_MOVE) && cb.place(ob.data).proj_len == 0 && cb.place(
                        ob.data,
                    ).base as usize < nl && lk[cb.place(ob.data).base as usize] == 2 && lv[cb.place(ob.data).base as usize] == 0;
                } else if (ob.kind == OP_COPY || ob.kind == OP_MOVE) && cb.place(ob.data).proj_len == 0 && cb.place(
                    ob.data,
                ).base as usize < nl && lk[cb.place(ob.data).base as usize] == 1 {
                    gp = lgp[cb.place(ob.data).base as usize];
                    let (okz, cz, _) = resolve_const_int(cb, cur, rv.a, ca);
                    is_z = okz && cz == 0 || (oa.kind == OP_COPY || oa.kind == OP_MOVE) && cb.place(oa.data).proj_len == 0 && cb.place(
                        oa.data,
                    ).base as usize < nl && lk[cb.place(oa.data).base as usize] == 2 && lv[cb.place(oa.data).base as usize] == 0;
                }
                if gp != NODE_NONE && is_z {
                    lk[dl] = ast::pick(rv.c == tt::TokenType::EqualEqual as u8, 3u8, 4u8);
                    lgp[dl] = gp;
                }
            }
        }
        if bk.term.kind == TM_GOTO || bk.term.kind == TM_DROP || bk.term.kind == TM_ASSERT {
            cur = bk.term.t0;
            continue;
        }
        if bk.term.kind == TM_SWITCH && bk.term.sw_len == 1 && (cb.switch_pair(bk.term.sw_start as usize) >> 32) as u32 == 1 {
            let co = cb.operand(bk.term.a);
            if (co.kind == OP_COPY || co.kind == OP_MOVE) && cb.place(co.data).proj_len == 0 {
                let cl = cb.place(co.data).base as usize;
                if cl < nl && (lk[cl] == 3 || lk[cl] == 4) {
                    cond_gp = lgp[cl];
                    let t_arm = (cb.switch_pair(bk.term.sw_start as usize) & 0xFFFFFFFFu64) as BlockId;
                    nz_blk = ast::pick(lk[cl] == 3, bk.term.t0, t_arm);
                }
            }
        }
        break;
    }
    if cond_gp == NODE_NONE || nz_blk == IR_NONE {
        return false, 0, NODE_NONE;
    }
    cur = nz_blk;
    for _step in 0..8 {
        if cur as usize >= cb.blocks_len() {
            return false, 0, NODE_NONE;
        }
        let bk = cb.block(cur);
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = cb.stmt(j);
            if st.kind != ST_ASSIGN {
                continue;
            }
            let dp = cb.place(st.place);
            if dp.proj_len != 0 || dp.base as usize >= nl {
                continue;
            }
            let dl = dp.base as usize;
            lk[dl] = 0;
            lv[dl] = 0;
            lgp[dl] = NODE_NONE;
            let rv = cb.rvalue(st.rvalue);
            if rv.kind == RV_INTRINSIC && rv.c == IN_SIZEOF && rv.b != TYPE_NONE {
                let ty = *ca.type_at(rv.b);
                if ty.kind == TypeKind::TYPE_GENERIC && ty.as_data.decl != NODE_NONE {
                    lk[dl] = 1;
                    lgp[dl] = ty.as_data.decl;
                }
            } else if rv.kind == RV_USE || rv.kind == RV_CAST {
                let so = cb.operand(rv.a);
                if so.kind == OP_CONST && cb.constant(so.data).kind == CK_INT {
                    let cv = cb.constant(so.data).val as u64;
                    if rv.kind == RV_USE || cv == 0 || is_math_int(ca, rv.target) || cv as i64 >= 0 {
                        lk[dl] = 2;
                        lv[dl] = cv;
                    }
                } else if (so.kind == OP_COPY || so.kind == OP_MOVE) && cb.place(so.data).proj_len == 0 {
                    let sl = cb.place(so.data).base as usize;
                    if sl < nl && (rv.kind == RV_USE || is_math_int(ca, rv.target) || lk[sl] == 2 && lv[sl] as i64 >= 0) {
                        lk[dl] = lk[sl];
                        lv[dl] = lv[sl];
                        lgp[dl] = lgp[sl];
                    }
                }
            } else if rv.kind == RV_BINARY && rv.c == tt::TokenType::Slash as u8 {
                let mut ok_num = false;
                let mut num: u64 = 0;
                let oa = cb.operand(rv.a);
                let (okc, cv, _) = resolve_const_int(cb, cur, rv.a, ca);
                if okc && cv > 0 {
                    ok_num = true;
                    num = cv;
                } else if (oa.kind == OP_COPY || oa.kind == OP_MOVE) && cb.place(oa.data).proj_len == 0 {
                    let al = cb.place(oa.data).base as usize;
                    if al < nl && lk[al] == 2 && lv[al] > 0 {
                        ok_num = true;
                        num = lv[al];
                    }
                }
                let ob = cb.operand(rv.b);
                if ok_num && (ob.kind == OP_COPY || ob.kind == OP_MOVE) && cb.place(ob.data).proj_len == 0 {
                    let bl = cb.place(ob.data).base as usize;
                    if bl < nl && lk[bl] == 1 && lgp[bl] == cond_gp {
                        lk[dl] = 5;
                        lv[dl] = num;
                        lgp[dl] = cond_gp;
                    }
                }
            }
        }
        if bk.term.kind == TM_RETURN {
            if lk[0] == 5 && lv[0] > 0 && lgp[0] == cond_gp {
                return true, lv[0], cond_gp;
            }
            return false, 0, NODE_NONE;
        }
        if bk.term.kind == TM_GOTO || bk.term.kind == TM_DROP || bk.term.kind == TM_ASSERT {
            cur = bk.term.t0;
            continue;
        }
        return false, 0, NODE_NONE;
    }
    return false, 0, NODE_NONE;
}

/// Extract pure field facts from a proved struct `invariant` body `ib` into `out` (with `param == 0`).
/// `div_fns` carries `(callee_node, num, callee_gidx)` entries for 0-arg `spec fn` helpers proved by
/// `spec_fn_const_div_sizeof` in the same module.
pub(package) fn extract_struct_inv(
    out: &mut Vector<FieldFact>,
    ib: &CoreBody,
    ia: &Ast,
    div_fns: Slice<(NodeId, u64, u32)>,
) {
    if ib.blocks_len() == 0 || ib.args == 0 {
        return;
    }
    let nl = ib.locals_len();
    let mut loc_f1 = Vector::<u32>::with_capacity(nl);
    let mut loc_sub1 = Vector::<u32>::with_capacity(nl);
    let mut loc_div_tp = Vector::<u32>::with_capacity(nl);
    let mut loc_div_val = Vector::<u64>::with_capacity(nl);
    for _ in 0..nl {
        loc_f1.push(IR_NONE);
        loc_sub1.push(IR_NONE);
        loc_div_tp.push(IR_NONE);
        loc_div_val.push(0);
    }
    let mut sgps = [NODE_NONE; 8];
    let mut nsgp: u32 = 0;
    let self_ty = ib.local(ib.returns).ty;
    if self_ty != TYPE_NONE {
        let mut sy = *ia.type_at(self_ty);
        if sy.kind == TypeKind::TYPE_REFERENCE && sy.as_data.elem != TYPE_NONE {
            sy = *ia.type_at(sy.as_data.elem);
        }
        if sy.kind == TypeKind::TYPE_INSTANCE {
            let sit = *ia.instance(sy.as_data.inst);
            for gi in 0..sit.n as usize {
                if gi >= 8 {
                    break;
                }
                if sit.args[gi] != TYPE_NONE {
                    let ay = *ia.type_at(sit.args[gi]);
                    if ay.kind == TypeKind::TYPE_GENERIC {
                        sgps[gi] = ay.as_data.decl;
                    }
                }
                nsgp = (gi + 1) as u32;
            }
        }
    }

    // Walk top-level entry comparison(s) in `ib` (`return f1 <op> f2`, or `&&` chain across pure calls).
    let mut cur = ib.entry;
    for _step in 0..64 {
        if cur as usize >= ib.blocks_len() {
            break;
        }
        let bk = ib.block(cur);
        let sw_loc = if bk.term.kind == TM_SWITCH && bk.term.sw_len == 1 && (ib.switch_pair(bk.term.sw_start as usize) >> 32) as u32 == 1 {
            let co = ib.operand(bk.term.a);
            if (co.kind == OP_COPY || co.kind == OP_MOVE) && ib.place(co.data).proj_len == 0 {
                ib.place(co.data).base
            } else {
                IR_NONE
            }
        } else {
            IR_NONE
        };
        let is_and_sw = sw_loc != IR_NONE && returns_bool_false(ib, bk.term.t0, sw_loc);
        // Resolve the local whose `RV_BINARY` comparison feeds `TM_RETURN` (local 0), `is_and_sw`
        // (`sw_loc`), or a `TM_GOTO`/`TM_DROP` into a join block where `dst == false` unconditionally
        // returns `false` (RHS of a nested `(a && b) && c` conjunct).
        let mut cmp_loc: u32 = if bk.term.kind == TM_RETURN {
            0
        } else if is_and_sw {
            sw_loc
        } else if (bk.term.kind == TM_GOTO || bk.term.kind == TM_DROP) && bk.stmt_len != 0 {
            let last_st = ib.stmt(bk.stmt_start + bk.stmt_len - 1);
            if last_st.kind == ST_ASSIGN && ib.place(last_st.place).proj_len == 0 {
                let dl = ib.place(last_st.place).base;
                ast::pick(returns_bool_false(ib, bk.term.t0, dl), dl, IR_NONE)
            } else {
                IR_NONE
            }
        } else {
            IR_NONE
        };
        if cmp_loc != IR_NONE && bk.stmt_len != 0 {
            let mut j = bk.stmt_start + bk.stmt_len;
            while j > bk.stmt_start {
                j -= 1;
                let st = ib.stmt(j);
                if st.kind != ST_ASSIGN {
                    continue;
                }
                let pl = ib.place(st.place);
                if pl.proj_len != 0 || pl.base != cmp_loc {
                    continue;
                }
                let r = ib.rvalue(st.rvalue);
                if r.kind == RV_USE {
                    let so = ib.operand(r.a);
                    if (so.kind == OP_COPY || so.kind == OP_MOVE) && ib.place(so.data).proj_len == 0 {
                        cmp_loc = ib.place(so.data).base;
                        continue;
                    }
                }
                break;
            }
        }
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = ib.stmt(j);
            if st.kind != ST_ASSIGN {
                continue;
            }
            let pl = ib.place(st.place);
            let r = ib.rvalue(st.rvalue);
            if pl.proj_len == 0 && pl.base >= ib.returns + ib.args && pl.base as usize < nl {
                let dl = pl.base as usize;
                loc_f1[dl] = IR_NONE;
                loc_sub1[dl] = IR_NONE;
                loc_div_tp[dl] = IR_NONE;
                loc_div_val[dl] = 0;
                if r.kind == RV_USE || r.kind == RV_CAST && is_math_int(ia, r.target) {
                    let (fx, f1, sub1) = inv_self_field(ib, cur, r.a, ia);
                    if fx {
                        loc_f1[dl] = f1;
                        loc_sub1[dl] = sub1;
                    } else {
                        let so = ib.operand(r.a);
                        if (so.kind == OP_COPY || so.kind == OP_MOVE) && ib.place(so.data).proj_len == 0 {
                            let sl = ib.place(so.data).base as usize;
                            if sl < nl {
                                loc_f1[dl] = loc_f1[sl];
                                loc_sub1[dl] = loc_sub1[sl];
                                loc_div_tp[dl] = loc_div_tp[sl];
                                loc_div_val[dl] = loc_div_val[sl];
                            }
                        }
                    }
                }
            }
            if r.kind != RV_BINARY {
                continue;
            }
            let op = r.c;
            let is_cmp = op == tt::TokenType::EqualEqual as u8 || op == tt::TokenType::BangEqual as u8 || op == tt::TokenType::LessThan as u8 || op == tt::TokenType::LessThanEqual as u8 || op == tt::TokenType::GreaterThan as u8 || op == tt::TokenType::GreaterThanEqual as u8;
            if is_cmp && cmp_loc != IR_NONE && pl.proj_len == 0 && pl.base == cmp_loc {
                let before = out.len();
                note_inv_cmp(out, ib, cur, r.a, r.b, op, ia);
                if out.len() == before && out.len() < 16 {
                    // Also match cross-block `self.f <= Self::max_len()` (where `self.f as int` was
                    // computed in a predecessor block before the `TM_CALL`).
                    let (mut fx, mut f1, mut sub1) = inv_self_field(ib, cur, r.a, ia);
                    if !fx {
                        let oa = ib.operand(r.a);
                        if (oa.kind == OP_COPY || oa.kind == OP_MOVE) && ib.place(oa.data).proj_len == 0 {
                            let al = ib.place(oa.data).base as usize;
                            if al < nl && loc_f1[al] != IR_NONE {
                                fx = true;
                                f1 = loc_f1[al];
                                sub1 = loc_sub1[al];
                            }
                        }
                    }
                    let (mut fy, mut f2, mut sub2) = inv_self_field(ib, cur, r.b, ia);
                    if !fy {
                        let ob = ib.operand(r.b);
                        if (ob.kind == OP_COPY || ob.kind == OP_MOVE) && ib.place(ob.data).proj_len == 0 {
                            let bl = ib.place(ob.data).base as usize;
                            if bl < nl && loc_f1[bl] != IR_NONE {
                                fy = true;
                                f2 = loc_f1[bl];
                                sub2 = loc_sub1[bl];
                            }
                        }
                    }
                    if fx && op == tt::TokenType::LessThanEqual as u8 {
                        let ob = ib.operand(r.b);
                        if (ob.kind == OP_COPY || ob.kind == OP_MOVE) && ib.place(ob.data).proj_len == 0 {
                            let bl = ib.place(ob.data).base as usize;
                            if bl < nl && loc_div_tp[bl] != IR_NONE {
                                out.push(
                                    FieldFact {
                                        param: 0,
                                        f1: f1,
                                        sub1: sub1,
                                        f2: loc_div_tp[bl],
                                        sub2: IR_NONE,
                                        op: tt::TokenType::LessThanEqual as u8,
                                        kind: FFK_FIELD_LE_DIV_TPARAM,
                                        val: loc_div_val[bl],
                                    },
                                );
                            }
                        }
                    } else if fy && op == tt::TokenType::GreaterThanEqual as u8 {
                        let oa = ib.operand(r.a);
                        if (oa.kind == OP_COPY || oa.kind == OP_MOVE) && ib.place(oa.data).proj_len == 0 {
                            let al = ib.place(oa.data).base as usize;
                            if al < nl && loc_div_tp[al] != IR_NONE {
                                out.push(
                                    FieldFact {
                                        param: 0,
                                        f1: f2,
                                        sub1: sub2,
                                        f2: loc_div_tp[al],
                                        sub2: IR_NONE,
                                        op: tt::TokenType::LessThanEqual as u8,
                                        kind: FFK_FIELD_LE_DIV_TPARAM,
                                        val: loc_div_val[al],
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }
        if bk.term.kind == TM_CALL && bk.term.dests_len == 1 {
            let dp = ib.place(ib.dest_arg(bk.term.dests_start as usize));
            if dp.proj_len == 0 && dp.base as usize < nl {
                let dl = dp.base as usize;
                loc_f1[dl] = IR_NONE;
                loc_sub1[dl] = IR_NONE;
                loc_div_tp[dl] = IR_NONE;
                loc_div_val[dl] = 0;
                if bk.term.callee.module == ib.module && bk.term.callee.node != NODE_NONE && bk.term.args_len == 0 {
                    for di in 0..div_fns.len() {
                        let (fn_id, num, cgidx) = div_fns[di];
                        if fn_id == bk.term.callee.node {
                            let mut targ: TypeId = TYPE_NONE;
                            if cgidx < bk.term.targs_len {
                                targ = ib.targ_pool[(bk.term.targs_start + cgidx) as usize];
                            } else if bk.term.recv != TYPE_NONE {
                                let ry = *ia.type_at(bk.term.recv);
                                if ry.kind == TypeKind::TYPE_INSTANCE {
                                    let rit = *ia.instance(ry.as_data.inst);
                                    if cgidx < rit.n as u32 {
                                        targ = rit.args[cgidx as usize];
                                    }
                                }
                            }
                            if targ != TYPE_NONE {
                                let ty = *ia.type_at(targ);
                                if ty.kind == TypeKind::TYPE_GENERIC {
                                    for gi in 0..nsgp {
                                        if sgps[gi as usize] == ty.as_data.decl {
                                            loc_div_tp[dl] = gi;
                                            loc_div_val[dl] = num;
                                            break;
                                        }
                                    }
                                }
                            }
                            break;
                        }
                    }
                }
            }
            cur = bk.term.t0;
        } else if bk.term.kind == TM_GOTO || bk.term.kind == TM_DROP || bk.term.kind == TM_ASSERT {
            cur = bk.term.t0;
        } else if is_and_sw {
            let t_arm = (ib.switch_pair(bk.term.sw_start as usize) & 0xFFFFFFFFu64) as u32;
            cur = t_arm;
        } else {
            break;
        }
    }
}
