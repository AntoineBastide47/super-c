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
    let bt = unsafe t.as_data.builtin;
    return bt == BuiltinType::BT_INT || bt == BuiltinType::BT_NAT;
}

// Resolve an operand in `blk` to an integer/null constant: `(ok, val, is_signed)`.
// Peels at most one local `RV_USE` or lossless `RV_CAST` (to `int`/`nat` or zero pointer cast).
const fn resolve_const_int(b: &CoreBody, blk: BlockId, x: OperandId, a: &Ast) (bool, u64, bool) {
    let o = b.operand(x);
    if o.kind == OP_CONST && b.constant(o.data).kind == CK_INT {
        let ct = *a.type_at(b.constant(o.data).ty);
        let csg = ct.kind == TypeKind::TYPE_BUILTIN && !bt_is_unsigned(unsafe ct.as_data.builtin);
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
                    csg = ct.kind == TypeKind::TYPE_BUILTIN && !bt_is_unsigned(unsafe ct.as_data.builtin);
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
            let btx = unsafe lx.as_data.builtin;
            let bty = unsafe ly.as_data.builtin;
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
    let bt = unsafe ly.as_data.builtin;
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
            return true, p0.data, IR_NONE;
        }
    } else if rem == 2 {
        let p0 = ib.proj(pl.proj_start + start);
        let p1 = ib.proj(pl.proj_start + start + 1);
        if p0.kind == PJ_FIELD && p1.kind == PJ_FIELD {
            return true, p0.data, p1.data;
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

// Whether block `blk` unconditionally sets return local 0 to constant `false` and returns (following
// at most 8 `TM_GOTO` / `TM_DROP` hops without overwriting local 0 with anything else).
const fn returns_bool_false(ib: &CoreBody, blk: BlockId) bool {
    let mut cur = blk;
    let mut set_false = false;
    for _ in 0..8 {
        if cur as usize >= ib.blocks_len() {
            return false;
        }
        let bk = ib.block(cur);
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = ib.stmt(j);
            if st.kind == ST_ASSIGN && ib.place(st.place).base == 0 && ib.place(st.place).proj_len == 0 {
                let rv = ib.rvalue(st.rvalue);
                if rv.kind == RV_USE {
                    let o = ib.operand(rv.a);
                    if o.kind == OP_CONST && ib.constant(o.data).kind == CK_BOOL && ib.constant(o.data).val == 0 {
                        set_false = true;
                        continue;
                    }
                }
                return false;
            }
        }
        if bk.term.kind == TM_RETURN {
            return set_false;
        }
        if bk.term.kind == TM_GOTO || bk.term.kind == TM_DROP {
            cur = bk.term.t0;
            continue;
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

/// Extract pure field facts from a proved struct `invariant` body `ib` into `out` (with `param == 0`).
pub(package) fn extract_struct_inv(out: &mut Vector<FieldFact>, ib: &CoreBody, ia: &Ast) {
    if ib.blocks_len() == 0 || ib.args == 0 {
        return;
    }
    // Walk top-level entry comparison(s) in `ib` (`return f1 <op> f2`, or `&&` chain).
    let mut cur = ib.entry;
    for _step in 0..24 {
        if cur as usize >= ib.blocks_len() {
            break;
        }
        let bk = ib.block(cur);
        let is_and_sw = bk.term.kind == TM_SWITCH && bk.term.sw_len == 1 && (ib.switch_pair(bk.term.sw_start as usize) >> 32) as u32 == 1 && returns_bool_false(
            ib,
            bk.term.t0,
        );
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = ib.stmt(j);
            if st.kind != ST_ASSIGN {
                continue;
            }
            let r = ib.rvalue(st.rvalue);
            if r.kind != RV_BINARY {
                continue;
            }
            let op = r.c;
            let is_cmp = op == tt::TokenType::EqualEqual as u8 || op == tt::TokenType::BangEqual as u8 || op == tt::TokenType::LessThan as u8 || op == tt::TokenType::LessThanEqual as u8 || op == tt::TokenType::GreaterThan as u8 || op == tt::TokenType::GreaterThanEqual as u8;
            if is_cmp && (bk.term.kind == TM_RETURN || is_and_sw) {
                // Check if this assignment feeds the return local or a verified short-circuit `&&` switch.
                let pl = ib.place(st.place);
                let feeds_ret = bk.term.kind == TM_RETURN && pl.proj_len == 0 && pl.base == 0;
                let feeds_and = is_and_sw && ib.operand(bk.term.a).kind != OP_CONST && ib.place(
                    ib.operand(bk.term.a).data,
                ).base == pl.base;
                if feeds_ret || feeds_and {
                    note_inv_cmp(out, ib, cur, r.a, r.b, op, ia);
                }
            }
        }
        if bk.term.kind == TM_GOTO {
            cur = bk.term.t0;
        } else if is_and_sw {
            let t_arm = (ib.switch_pair(bk.term.sw_start as usize) & 0xFFFFFFFFu64) as u32;
            cur = t_arm;
        } else {
            break;
        }
    }
}
