// Self tail-call conversion to in-frame loops and `@tail_call` verification over elaborated `CoreBody`s.
// Rewrites qualifying direct self-calls into argument stores plus a back-edge jump to body entry,
// preserving semantics (no post-call drops, defers, cancellation checks, frame borrows, or raw frame
// addresses); calls that stay calls are reported as `TailMiss` records.
import ast::ast as *;
import lexer::token as tok;
import ir::core as ir;
import module::loader as loader;
import borrowck::facts as bfx;

/// Rejection reason codes for `TailMiss.reason`.
pub(package) const TR_NOT_TAIL: u8 = 1; /// result is not returned directly
pub(package) const TR_DROP: u8 = 2; /// local dropped after call returns
pub(package) const TR_AFTER: u8 = 3; /// statement runs after call returns
pub(package) const TR_INSTANCE: u8 = 4; /// call may target a different generic instance
pub(package) const TR_ADJUST: u8 = 5; /// argument needs an unrepeatable type adjustment
pub(package) const TR_BORROW: u8 = 6; /// argument may borrow a frame local overwritten by the jump
pub(package) const TR_ADDRESS: u8 = 7; /// raw address of frame storage exists in the body
pub(package) const TR_CANCEL: u8 = 8; /// call can trigger a post-call task cancellation check
pub(package) const TR_VARIADIC: u8 = 9; /// function or call is variadic
// Internal sentinel: call is unreachable because an argument diverges (never reported as a miss).
const TR_DEAD: u8 = 255;

/// Sentinel for `TailMiss.local` when the frame local cannot be named.
pub(package) const LOCAL_UNKNOWN: u32 = 0xFFFFFFFE;

/// Diagnostic record for a self-call (or `@tail_call` site) that could not become a tail jump.
pub(package) struct TailMiss {
    pub(package) span: tok::Span,
    pub(package) at: tok::Span,
    pub(package) local: u32,
    pub(package) arg: u32,
    pub(package) reason: u8,
}

// Flow-insensitive frame-borrow taint: `src` maps tainted locals to the borrowed frame local
// (or `LOCAL_UNKNOWN`), and `raw` records any frame local whose raw address was taken (`IR_NONE` if none).
struct Taint {
    pub(package) on: Vector<bool>,
    pub(package) src: Vector<u32>,
    pub(package) addr: Vector<bool>,
    pub(package) raw: u32,
}

/// Rewrite every semantics-preserving self tail call in elaborated body `b` into a back-edge jump,
/// appending non-qualifying reachable self calls to `misses`.
/// Returns the count of converted calls plus statically unreachable self calls.
pub(package) fn convert(b: &mut ir::CoreBody, ow: &mut bfx::Owner, misses: &mut Vector<TailMiss>) u32 {
    let mut sites = Vector::<u32>::new();
    for bi in 0..b.blocks_len() {
        let t = b.block(bi as u32).term;
        if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE && t.callee.node == b.owner.node && t.callee.module == b.owner.module {
            sites.push(bi as u32);
        }
    }
    if sites.len() == 0 || !candidate(ow.p(), b) {
        return 0;
    }
    let tn = taint(b, ow);
    let mut ok = Vector::<u32>::new();
    let mut dead: u32 = 0;
    for s in 0..sites.len() {
        let m = check_site(b, ow, &tn, sites[s]);
        if m.reason == 0 {
            ok.push(sites[s]);
        } else if m.reason == TR_DEAD {
            dead += 1;
        } else {
            misses.push(m);
        }
    }
    if ok.len() != 0 {
        rewrite(b, ow, &tn, &ok);
    }
    return ok.len() as u32 + dead;
}

const fn reaches_return_cleanup(b: &ir::CoreBody, start: u32) bool {
    let mut cur = start;
    for _ in 0..b.blocks_len() + 1 {
        let blk = b.block(cur);
        for si in 0..blk.stmt_len {
            let st = b.stmt(blk.stmt_start + si);
            if st.kind == ir::ST_STORAGE_DEAD || st.kind == ir::ST_STORAGE_LIVE {
                continue;
            }
            if st.kind == ir::ST_ASSIGN {
                let d = b.place(st.place);
                let rv = b.rvalue(st.rvalue);
                let ds = b.local(d.base).storage;
                if d.proj_len == 0 && rv.kind == ir::RV_USE && b.operand(rv.a).kind == ir::OP_CONST && ds != ir::LS_RET && ds != ir::LS_STATIC_REF {
                    continue;
                }
            }
            return false;
        }
        let tm = blk.term;
        if tm.kind == ir::TM_GOTO || tm.kind == ir::TM_DROP {
            cur = tm.t0;
            continue;
        }
        return tm.kind == ir::TM_RETURN && tm.args_len != ir::RET_CANCEL;
    }
    return false;
}

/// Verify every returning call (direct, mutual, or indirect) in a `@tail_call` body `b`,
/// appending failed sites to `misses` and returning the total count of returning tail-call sites.
pub(package) fn check_tail_calls(b: &ir::CoreBody, ow: &mut bfx::Owner, misses: &mut Vector<TailMiss>) u32 {
    let p = ow.p();
    let a = p.module_ast_const(b.owner.module);
    let n = a.at_const(b.owner.node);
    if n.kind != NodeKind::NODE_FUNCTION {
        return 0;
    }
    if a.ext(b.owner.node).function.is_variadic() {
        misses.push(TailMiss { span: n.span, at: n.span, local: LOCAL_UNKNOWN, arg: 0, reason: TR_VARIADIC });
        return 1;
    }
    let tn = taint(b, ow);
    let mut found: u32 = 0;
    for bi in 0..b.blocks_len() {
        let t = b.block(bi as u32).term;
        if t.kind != ir::TM_CALL || t.dests_len != 1 {
            continue;
        }
        let mut dead = false;
        for k in 0..t.args_len {
            let ty = b.operand(b.oper_arg((t.args_start + k) as usize)).ty;
            if ow.ast_of(b.module).type_at(ty).kind == TypeKind::TYPE_NEVER {
                dead = true;
                break;
            }
        }
        if dead {
            continue;
        }
        let mut m = TailMiss { span: t.span, at: t.span, local: LOCAL_UNKNOWN, arg: 0, reason: 0 };
        let mut wrote_ret = false;
        let mut diverged = false;
        let mut no_deads = Vector::<ir::Statement>::new();
        let mut no_blocks = Vector::<u32>::new();
        path_after_ex(p, b, &t, &mut m, false, &mut no_deads, &mut no_blocks, &mut wrote_ret, &mut diverged);
        if diverged {
            continue;
        }
        if m.reason != 0 {
            let is_ret_site = if m.reason == TR_CANCEL {
                wrote_ret
            } else if b.returns > 0 {
                wrote_ret
            } else {
                m.reason == TR_DROP && reaches_return_cleanup(b, t.t0)
            };
            if is_ret_site {
                found += 1;
                misses.push(m);
            }
            continue;
        }
        found += 1;
        if t.is_variadic {
            m.reason = TR_VARIADIC;
            misses.push(m);
            continue;
        }
        let cps = callee_params(ow, &t);
        let mut bad = false;
        for k in 0..t.args_len {
            let oi = b.oper_arg((t.args_start + k) as usize);
            let o = b.operand(oi);
            let mut by_ref = false;
            if k < cps.len && o.kind != ir::OP_CONST {
                let ca = ow.ast_of(t.callee.module);
                let pt = ca.type_of(ca.list(cps)[k as usize]);
                if pt != TYPE_NONE && ca.type_at(pt).kind == TypeKind::TYPE_REFERENCE && ow.ast_of(b.module).type_at(
                    o.ty,
                ).kind != TypeKind::TYPE_REFERENCE {
                    by_ref = true;
                }
            }
            let src = if by_ref {
                place_root(b, &tn, o.data)
            } else if ow.carries(b.module, o.ty) {
                operand_taint(b, &tn, oi)
            } else {
                ir::IR_NONE
            };
            if src != ir::IR_NONE {
                m.reason = TR_BORROW;
                m.arg = k;
                m.local = src;
                misses.push(m);
                bad = true;
                break;
            }
        }
        if bad {
            continue;
        }
        if tn.raw != ir::IR_NONE {
            m.reason = TR_ADDRESS;
            m.local = tn.raw;
            misses.push(m);
        }
    }
    return found;
}

fn candidate(p: &loader::Package, b: &ir::CoreBody) bool {
    let a = p.module_ast_const(b.owner.module);
    let n = a.at_const(b.owner.node);
    if n.kind != NodeKind::NODE_FUNCTION || a.ext(b.owner.node).function.is_variadic() {
        return false;
    }
    let c = a.container_of(b.owner.node);
    return c == NODE_NONE || a.at_const(c).kind == NodeKind::NODE_EXTEND;
}

fn check_site(b: &ir::CoreBody, ow: &mut bfx::Owner, tn: &Taint, bi: u32) TailMiss {
    let t = b.block(bi).term;
    let mut m = TailMiss { span: t.span, at: t.span, local: LOCAL_UNKNOWN, arg: 0, reason: 0 };
    for k in 0..t.args_len {
        let ty = b.operand(b.oper_arg((t.args_start + k) as usize)).ty;
        if ow.ast_of(b.module).type_at(ty).kind == TypeKind::TYPE_NEVER {
            m.reason = TR_DEAD;
            return m;
        }
    }
    if !same_instance(ow.p(), b, &t) {
        m.reason = TR_INSTANCE;
        return m;
    }
    if t.dests_len != 1 || t.args_len != b.args || t.is_variadic {
        m.reason = TR_NOT_TAIL;
        return m;
    }
    let mut no_deads = Vector::<ir::Statement>::new();
    let mut no_blocks = Vector::<u32>::new();
    path_after(ow.p(), b, &t, &mut m, false, &mut no_deads, &mut no_blocks);
    if m.reason != 0 {
        return m;
    }
    for k in 0..t.args_len {
        let oi = b.oper_arg((t.args_start + k) as usize);
        let o = b.operand(oi);
        let pt = b.local(b.returns + k).ty;
        m.arg = k;
        let ak = arg_kind(ow, b.module, &o, pt);
        if ak == AK_NONE {
            m.reason = TR_ADJUST;
            return m;
        }
        let src = if ak == AK_REF {
            place_root(b, tn, o.data)
        } else if ow.carries(b.module, pt) {
            operand_taint(b, tn, oi)
        } else {
            ir::IR_NONE
        };
        if src != ir::IR_NONE {
            m.reason = TR_BORROW;
            m.local = src;
            return m;
        }
    }
    if tn.raw != ir::IR_NONE {
        m.reason = TR_ADDRESS;
        m.local = tn.raw;
    }
    return m;
}

fn same_instance(p: &loader::Package, b: &ir::CoreBody, t: &ir::Terminator) bool {
    if t.iface != TYPE_NONE || t.recv != TYPE_NONE {
        return false;
    }
    let a = p.module_ast_const(b.owner.module);
    let own = a.ext(b.owner.node).function.generics;
    let ext = a.container_of(b.owner.node);
    let eg = if ext != NODE_NONE {
        a.ext(ext).extend_def.generics
    } else {
        NodeList { start: 0, len: 0 }
    };
    if t.targs_len == own.len {
        if eg.len != 0 && !has_receiver(a, b) {
            return false;
        }
        return own_params(a, b, t.targs_start, own);
    }
    if t.targs_len == eg.len + own.len {
        return own_params(a, b, t.targs_start, eg) && own_params(a, b, t.targs_start + eg.len, own);
    }
    return false;
}

fn own_params(a: &Ast, b: &ir::CoreBody, start: u32, list: NodeList) bool {
    for k in 0..list.len {
        let y = *a.type_at(b.targ_pool[(start + k) as usize]);
        if y.kind != TypeKind::TYPE_GENERIC || y.module != b.owner.module || y.as_data.decl != a.list(list)[k as usize] {
            return false;
        }
    }
    return true;
}

fn has_receiver(a: &Ast, b: &ir::CoreBody) bool {
    let ext = a.container_of(b.owner.node);
    let tgt = a.type_of(a.ext(ext).extend_def.target_type);
    for k in 0..b.args {
        let mut ty = b.local(b.returns + k).ty;
        let y = *a.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            ty = y.as_data.elem;
        }
        if ty == tgt {
            return true;
        }
    }
    return false;
}

// Argument-to-parameter adjustment matching `CEmit::emit_call_arg`; `AK_NONE` rejects conversion.
const AK_NONE: u8 = 0;
const AK_SAME: u8 = 1;
const AK_REF: u8 = 2;
const AK_DEREF: u8 = 3;
const AK_CAST: u8 = 4;

fn arg_kind(ow: &bfx::Owner, m: ModuleId, o: &ir::Operand, pt: TypeId) u8 {
    if o.ty == pt {
        return AK_SAME;
    }
    let a = ow.ast_of(m);
    let y = *a.type_at(pt);
    let z = *a.type_at(o.ty);
    if y.kind == TypeKind::TYPE_BUILTIN && z.kind == TypeKind::TYPE_BUILTIN {
        return pick(numeric(y.builtin()) && numeric(z.builtin()), AK_CAST, AK_NONE);
    }
    if y.fn_sig() && z.kind == TypeKind::TYPE_FUNCTION && !z.fn_sig() {
        return AK_SAME;
    }
    if o.kind == ir::OP_CONST {
        return AK_NONE;
    }
    if y.kind == TypeKind::TYPE_REFERENCE && y.as_data.elem == o.ty {
        return AK_REF;
    }
    if z.kind == TypeKind::TYPE_REFERENCE && z.as_data.elem == pt && y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
        return AK_DEREF;
    }
    return AK_NONE;
}

const fn numeric(t: BuiltinType) bool {
    return t as u32 >= BuiltinType::BT_I8 as u32 && t as u32 <= BuiltinType::BT_F64 as u32;
}

fn result_fields(p: &loader::Package, b: &ir::CoreBody, ty: TypeId) Vector<NodeId> {
    let mut out = Vector::<NodeId>::new();
    let a = p.module_ast_const(b.module);
    let y = *a.type_at(ty);
    if y.kind != TypeKind::TYPE_INSTANCE {
        return out;
    }
    let it = *a.instance(y.as_data.inst);
    let da = p.module_ast_const(it.module);
    if !p.modules[it.module as usize].prelude || da.at_const(it.decl).kind != NodeKind::NODE_STRUCT {
        return out;
    }
    let ms = da.ext(it.decl).aggregate.members;
    for i in 0..ms.len {
        out.push(da.list(ms)[i as usize]);
    }
    return out;
}

const fn member_of(b: &ir::CoreBody, fields: &Vector<NodeId>, pj: ir::Projection) u32 {
    if pj.kind != ir::PJ_FIELD {
        return ir::IR_NONE;
    }
    if b.returns > 1 {
        return pick(pj.data < b.returns, pj.data, ir::IR_NONE);
    }
    for i in 0..fields.len() {
        if fields[i] == pj.sub {
            return i as u32;
        }
    }
    return ir::IR_NONE;
}

const fn rebuilds(
    b: &ir::CoreBody,
    rv: &ir::Rvalue,
    fields: &Vector<NodeId>,
    whole: &Vector<u32>,
    mem_l: &Vector<u32>,
    mem_k: &Vector<u32>,
) bool {
    if rv.kind != ir::RV_AGGREGATE || rv.c != ir::AGG_TUPLE || rv.b as usize != fields.len() {
        return false;
    }
    for i in 0..rv.b {
        let o = b.operand(b.oper_arg((rv.a + i) as usize));
        if o.kind == ir::OP_CONST {
            return false;
        }
        let sp = b.place(o.data);
        let mut k: u32 = ir::IR_NONE;
        if sp.proj_len == 1 && whole.contains(&sp.base) {
            k = member_of(b, fields, b.proj(sp.proj_start));
        } else if sp.proj_len == 0 {
            for j in 0..mem_l.len() {
                if mem_l[j] == sp.base {
                    k = mem_k[j];
                }
            }
        }
        if k != i {
            return false;
        }
    }
    return true;
}

fn path_after(
    p: &loader::Package,
    b: &ir::CoreBody,
    t: &ir::Terminator,
    m: &mut TailMiss,
    collect: bool,
    deads: &mut Vector<ir::Statement>,
    blocks: &mut Vector<u32>,
) {
    let mut wrote_ret = false;
    let mut diverged = false;
    path_after_ex(p, b, t, m, collect, deads, blocks, &mut wrote_ret, &mut diverged);
}

// Traces the linear continuation after call terminator `t` to prove it is in strict tail position
// (only forwarding/rebuilding the call result into return slots and running `ST_STORAGE_DEAD`).
// Populates `m.reason` on any blocking drop, cancel probe, post-call side effect, or non-tail use;
// when `collect` is true, records skipped blocks and non-arg/ret `ST_STORAGE_DEAD` statements for rewrite.
fn path_after_ex(
    p: &loader::Package,
    b: &ir::CoreBody,
    t: &ir::Terminator,
    m: &mut TailMiss,
    collect: bool,
    deads: &mut Vector<ir::Statement>,
    blocks: &mut Vector<u32>,
    wrote_ret: &mut bool,
    diverged: &mut bool,
) {
    // Track alias locals holding the whole call destination (`whole`) or unpacked fields (`mem_l`/`mem_k`).
    let dp = b.place(b.dest_arg(t.dests_start as usize));
    if dp.proj_len != 0 || b.returns > 64 {
        m.reason = TR_NOT_TAIL;
        return;
    }
    let all = if b.returns == 64 {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        (1u64 << b.returns as u64) - 1
    };
    let fields = result_fields(p, b, dp.ty);
    let mut whole = Vector::<u32>::new();
    let mut mem_l = Vector::<u32>::new();
    let mut mem_k = Vector::<u32>::new();
    whole.push(dp.base);
    let mut done: u64 = 0;
    let mut seen_cancel = false;
    let mut cur = t.t0;
    // Walk at most `blocks_len() + 1` blocks so any cycle without `TM_RETURN` fails as `TR_NOT_TAIL`.
    for _ in 0..b.blocks_len() + 1 {
        let blk = b.block(cur);
        if collect && !seen_cancel {
            blocks.push(cur);
        }
        // Statements: permit result forwarding, single-return tuple/struct rebuilds, dead-const writes, and storage deaths.
        for si in 0..blk.stmt_len {
            let st = b.stmt(blk.stmt_start + si);
            if st.kind == ir::ST_STORAGE_DEAD {
                let sk = b.local(st.a).storage;
                if collect && !seen_cancel && sk != ir::LS_ARG && sk != ir::LS_RET {
                    deads.push(st);
                }
                continue;
            }
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let d = b.place(st.place);
            let rv = b.rvalue(st.rvalue);
            let to_ret = d.base < b.returns;
            if d.proj_len == 0 && rv.kind == ir::RV_USE && b.operand(rv.a).kind != ir::OP_CONST {
                let sp = b.place(b.operand(rv.a).data);
                let same = d.ty == sp.ty;
                let mut k: u32 = ir::IR_NONE;
                if sp.proj_len == 1 && whole.contains(&sp.base) {
                    k = member_of(b, &fields, b.proj(sp.proj_start));
                } else if sp.proj_len == 0 {
                    for i in 0..mem_l.len() {
                        if mem_l[i] == sp.base {
                            k = mem_k[i];
                        }
                    }
                }
                if same && sp.proj_len == 0 && whole.contains(&sp.base) && (!to_ret || b.returns == 1) {
                    if to_ret {
                        done = done | 1;
                    } else {
                        whole.push(d.base);
                    }
                    continue;
                }
                if same && k != ir::IR_NONE && (!to_ret || b.returns > 1 && d.base == k) {
                    if to_ret {
                        done = done | 1u64 << k as u64;
                    } else {
                        mem_l.push(d.base);
                        mem_k.push(k);
                    }
                    continue;
                }
            }
            if to_ret && b.returns == 1 && d.proj_len == 0 && d.ty == dp.ty && rebuilds(
                b,
                &rv,
                &fields,
                &whole,
                &mem_l,
                &mem_k,
            ) {
                done = 1;
                continue;
            }
            let ds = b.local(d.base).storage;
            let held = whole.contains(&d.base) || mem_l.contains(&d.base);
            if d.proj_len == 0 && rv.kind == ir::RV_USE && b.operand(rv.a).kind == ir::OP_CONST && ds != ir::LS_RET && ds != ir::LS_STATIC_REF && !held {
                continue;
            }
            if done == all && b.returns > 0 {
                *wrote_ret = true;
            }
            if !seen_cancel {
                m.reason = if to_ret || held || reads_any(b, &rv, &whole) || reads_any(b, &rv, &mem_l) {
                    TR_NOT_TAIL
                } else {
                    TR_AFTER
                };
                m.at = st.span;
            }
            return;
        }
        if done == all && b.returns > 0 {
            *wrote_ret = true;
        }
        // Terminators: follow `TM_GOTO`, accept complete `TM_RETURN`, or classify blocking drop/cancel/work.
        let tm = blk.term;
        if tm.kind == ir::TM_GOTO {
            cur = tm.t0;
            continue;
        }
        if tm.kind == ir::TM_RETURN {
            if seen_cancel {
                if tm.args_len != ir::RET_CANCEL && done == all {
                    *wrote_ret = true;
                }
                return;
            }
            if tm.args_len == ir::RET_CANCEL || done != all {
                m.reason = TR_NOT_TAIL;
            }
            return;
        }
        if tm.kind == ir::TM_UNREACHABLE {
            if !seen_cancel {
                *diverged = true;
            }
            return;
        }
        if tm.kind == ir::TM_DROP {
            if !seen_cancel {
                m.reason = TR_DROP;
                m.local = b.place(tm.a).base;
                m.at = tm.span;
            }
            return;
        }
        let probe = p.sugar_item(loader::SugarItem::SI_CANCEL_PROBE);
        if tm.kind == ir::TM_CALL && probe.node != NODE_NONE && tm.callee.node == probe.node && tm.callee.module == probe.module {
            if !seen_cancel {
                m.reason = TR_CANCEL;
                m.at = tm.span;
                seen_cancel = true;
            }
            let nxt = b.block(tm.t0).term;
            if !collect && nxt.kind == ir::TM_SWITCH {
                cur = nxt.t0;
                continue;
            }
            return;
        }
        if !seen_cancel {
            let mut reads = false;
            for i in 0..whole.len() {
                reads = reads || term_reads(b, &tm, whole[i]);
            }
            for i in 0..mem_l.len() {
                reads = reads || term_reads(b, &tm, mem_l[i]);
            }
            m.reason = if reads {
                TR_NOT_TAIL
            } else {
                TR_AFTER
            };
            m.at = tm.span;
        }
        return;
    }
    if !seen_cancel {
        m.reason = TR_NOT_TAIL;
    }
}

fn reads_any(b: &ir::CoreBody, rv: &ir::Rvalue, ls: &Vector<u32>) bool {
    for i in 0..ls.len() {
        if rv_reads(b, rv, ls[i]) {
            return true;
        }
    }
    return false;
}

fn place_reads(b: &ir::CoreBody, pl: u32, l: u32) bool {
    let p = b.place(pl);
    if p.base == l {
        return true;
    }
    for i in 0..p.proj_len {
        let pj = b.proj(p.proj_start + i);
        if pj.kind == ir::PJ_INDEX_OP && op_reads(b, pj.data, l) {
            return true;
        }
    }
    return false;
}

fn op_reads(b: &ir::CoreBody, o: u32, l: u32) bool {
    let op = b.operand(o);
    return op.kind != ir::OP_CONST && place_reads(b, op.data, l);
}

/// Append all operand IDs read by `rv` to `out` (place-reading rvalues are checked via `rv_place`).
pub(package) fn rv_operands(b: &ir::CoreBody, rv: &ir::Rvalue, out: &mut Vector<u32>) {
    out.truncate(0);
    if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
        out.push(rv.a);
    } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
        out.push(rv.a);
        out.push(rv.b);
    } else if rv.kind == ir::RV_SLICE {
        if rv.b != ir::IR_NONE {
            out.push(rv.b);
        }
        if rv.item.node != ir::IR_NONE {
            out.push(rv.item.node);
        }
    } else if ir::has_op_range(rv) {
        for i in 0..rv.b {
            let e = b.oper_arg((rv.a + i) as usize);
            if e != ir::IR_NONE {
                out.push(e);
            }
        }
    }
}

/// Return true when `rv.a` is a `PlaceId` (borrow, address-of, len, or discriminant read).
pub(package) const fn rv_place(rv: &ir::Rvalue) bool {
    return rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT || rv.kind == ir::RV_SLICE;
}

fn rv_reads(b: &ir::CoreBody, rv: &ir::Rvalue, l: u32) bool {
    if rv_place(rv) && place_reads(b, rv.a, l) {
        return true;
    }
    if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
        return op_reads(b, rv.a, l);
    }
    if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
        return op_reads(b, rv.a, l) || op_reads(b, rv.b, l);
    }
    if rv.kind == ir::RV_SLICE {
        if rv.b != ir::IR_NONE && op_reads(b, rv.b, l) {
            return true;
        }
        return rv.item.node != ir::IR_NONE && op_reads(b, rv.item.node, l);
    }
    if ir::has_op_range(rv) {
        for i in 0..rv.b {
            let e = b.oper_arg((rv.a + i) as usize);
            if e != ir::IR_NONE && op_reads(b, e, l) {
                return true;
            }
        }
    }
    return false;
}

fn term_reads(b: &ir::CoreBody, t: &ir::Terminator, l: u32) bool {
    if (t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT) && op_reads(b, t.a, l) {
        return true;
    }
    if t.kind == ir::TM_CALL {
        if t.a != ir::IR_NONE && op_reads(b, t.a, l) {
            return true;
        }
        for k in 0..t.args_len {
            if op_reads(b, b.oper_arg((t.args_start + k) as usize), l) {
                return true;
            }
        }
    }
    return false;
}

const fn place_root(b: &ir::CoreBody, tn: &Taint, pl: u32) u32 {
    let p = b.place(pl);
    if b.local(p.base).storage == ir::LS_STATIC_REF {
        return ir::IR_NONE;
    }
    if !b.place_has_deref(pl) {
        return p.base;
    }
    if tn.on[p.base as usize] {
        return tn.src[p.base as usize];
    }
    return ir::IR_NONE;
}

fn operand_taint(b: &ir::CoreBody, tn: &Taint, o: u32) u32 {
    let op = b.operand(o);
    if op.kind == ir::OP_CONST {
        return ir::IR_NONE;
    }
    return place_taint(b, tn, op.data);
}

fn place_taint(b: &ir::CoreBody, tn: &Taint, pl: u32) u32 {
    let p = b.place(pl);
    if tn.on[p.base as usize] {
        return tn.src[p.base as usize];
    }
    for i in 0..p.proj_len {
        let pj = b.proj(p.proj_start + i);
        if pj.kind == ir::PJ_INDEX_OP {
            let s = operand_taint(b, tn, pj.data);
            if s != ir::IR_NONE {
                return s;
            }
        }
    }
    return ir::IR_NONE;
}

fn mark(tn: &mut Taint, ow: &mut bfx::Owner, b: &ir::CoreBody, l: u32, src: u32) bool {
    if tn.on[l as usize] || b.local(l).storage == ir::LS_STATIC_REF || !ow.carries(b.module, b.local(l).ty) {
        return false;
    }
    tn.on.set(l as usize, true);
    tn.src.set(l as usize, src);
    return true;
}

fn mark_borrowed(tn: &mut Taint, ow: &mut bfx::Owner, b: &ir::CoreBody) bool {
    let mut grew = false;
    for l in 0..b.locals_len() {
        if tn.addr[l] && mark(tn, ow, b, l as u32, LOCAL_UNKNOWN) {
            grew = true;
        }
    }
    return grew;
}

fn taint(b: &ir::CoreBody, ow: &mut bfx::Owner) Taint {
    let n = b.locals_len();
    let mut tn = Taint {
        on: Vector::<bool>::new(),
        src: Vector::<u32>::new(),
        addr: Vector::<bool>::new(),
        raw: ir::IR_NONE,
    };
    tn.on.resize_default(n);
    tn.addr.resize_default(n);
    for _ in 0..n {
        tn.src.push(ir::IR_NONE);
    }
    let mut ops = Vector::<u32>::new();
    for _ in 0..n + 2 {
        let mut grew = false;
        for si in 0..b.stmts_len() {
            let st = b.stmt(si as u32);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            let d = b.place(st.place);
            let mut src = ir::IR_NONE;
            let viewed = rv.kind == ir::RV_SLICE && ow.ast_of(b.module).type_at(b.place(rv.a).ty).kind != TypeKind::TYPE_ARRAY;
            if !viewed && (rv.kind == ir::RV_REF || rv.kind == ir::RV_SLICE || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_USE && rv.b != 0) {
                let pl = if rv.kind == ir::RV_USE {
                    b.operand(rv.a).data
                } else {
                    rv.a
                };
                src = place_root(b, &tn, pl);
                if src != ir::IR_NONE && src != LOCAL_UNKNOWN && !tn.addr[src as usize] {
                    tn.addr.set(src as usize, true);
                    grew = true;
                }
                if src != ir::IR_NONE && rv.kind == ir::RV_ADDR && tn.raw == ir::IR_NONE {
                    tn.raw = src;
                    grew = true;
                }
            }
            if rv.kind == ir::RV_CLOSURE {
                rv_operands(b, &rv, &mut ops);
                for i in 0..ops.len() {
                    let op = b.operand(ops[i]);
                    if op.kind == ir::OP_CONST {
                        continue;
                    }
                    let r = place_root(b, &tn, op.data);
                    if r != ir::IR_NONE {
                        src = r;
                        if r != LOCAL_UNKNOWN && !tn.addr[r as usize] {
                            tn.addr.set(r as usize, true);
                            grew = true;
                        }
                    }
                }
            }
            if src == ir::IR_NONE {
                if rv_place(&rv) && rv.kind != ir::RV_LEN && rv.kind != ir::RV_DISCRIMINANT {
                    src = place_taint(b, &tn, rv.a);
                }
                rv_operands(b, &rv, &mut ops);
                for i in 0..ops.len() {
                    if src == ir::IR_NONE {
                        src = operand_taint(b, &tn, ops[i]);
                    }
                }
            }
            if src == ir::IR_NONE {
                continue;
            }
            if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_ASM || rv.c == ir::IN_VOLATILE_STORE || rv.c == ir::IN_NT_STORE || rv.c == ir::IN_SIMD_STORE_NT || rv.c == ir::IN_SIMD_STORE_INTERLEAVED) && tn.raw == ir::IR_NONE {
                tn.raw = src;
                grew = true;
            }
            let dk = ow.ast_of(b.module).type_at(d.ty).kind;
            let cast_out = rv.kind == ir::RV_CAST && !ow.carries(b.module, rv.target);
            if (cast_out || dk == TypeKind::TYPE_POINTER) && tn.raw == ir::IR_NONE {
                tn.raw = src;
                grew = true;
            }
            if b.local(d.base).storage == ir::LS_STATIC_REF && tn.raw == ir::IR_NONE {
                tn.raw = src;
                grew = true;
            }
            if b.place_has_deref(st.place) {
                if ow.carries(b.module, d.ty) && mark_borrowed(&mut tn, ow, b) {
                    grew = true;
                }
            } else if mark(&mut tn, ow, b, d.base, src) {
                grew = true;
            }
        }
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind == ir::TM_CALL && call_taint(b, ow, &mut tn, &t) {
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    return tn;
}

fn callee_params(ow: &bfx::Owner, t: &ir::Terminator) NodeList {
    if t.callee.node == NODE_NONE {
        return NodeList { start: 0, len: 0 };
    }
    let n = ow.ast_of(t.callee.module).at_const(t.callee.node);
    if n.kind != NodeKind::NODE_FUNCTION {
        return NodeList { start: 0, len: 0 };
    }
    return ow.ast_of(t.callee.module).ext(t.callee.node).function.params;
}

fn call_taint(b: &ir::CoreBody, ow: &mut bfx::Owner, tn: &mut Taint, t: &ir::Terminator) bool {
    let mut grew = false;
    let mut given: u32 = 0;
    let mut src = ir::IR_NONE;
    let mut rsrc = ir::IR_NONE;
    let ps = callee_params(ow, t);
    if t.a != ir::IR_NONE {
        let s = operand_taint(b, tn, t.a);
        if s != ir::IR_NONE {
            given += 1;
            src = s;
        }
    }
    for k in 0..t.args_len {
        let o = b.oper_arg((t.args_start + k) as usize);
        let op = b.operand(o);
        let mut s = operand_taint(b, tn, o);
        let mut pk = TypeKind::TYPE_ERROR;
        if k < ps.len {
            let ca = ow.ast_of(t.callee.module);
            let pn = ca.at_const(ca.list(ps)[k as usize]).as_data.parameter.ty;
            if pn != NODE_NONE {
                let pty = ca.type_of(pn);
                if pty != TYPE_NONE {
                    pk = ca.type_at(pty).kind;
                }
            }
        }
        let mut implicit = false;
        if op.kind != ir::OP_CONST && pk == TypeKind::TYPE_REFERENCE {
            let ok = ow.ast_of(b.module).type_at(op.ty).kind;
            if ok != TypeKind::TYPE_REFERENCE && ok != TypeKind::TYPE_POINTER {
                let r = place_root(b, tn, op.data);
                if r != ir::IR_NONE {
                    s = r;
                    implicit = true;
                    if r != LOCAL_UNKNOWN && !tn.addr[r as usize] {
                        tn.addr.set(r as usize, true);
                        grew = true;
                    }
                }
            }
        }
        if s == ir::IR_NONE {
            continue;
        }
        given += 1;
        src = s;
        if !implicit || autoref_returned(ow, t, k) {
            rsrc = s;
        }
        if pk == TypeKind::TYPE_POINTER && tn.raw == ir::IR_NONE {
            tn.raw = s;
            grew = true;
        }
    }
    if given == 0 {
        return grew;
    }
    for k in 0..t.dests_len {
        let dp = b.place(b.dest_arg((t.dests_start + k) as usize));
        if rsrc != ir::IR_NONE && mark(tn, ow, b, dp.base, rsrc) {
            grew = true;
        }
    }
    if given >= 2 && mark_borrowed(tn, ow, b) {
        grew = true;
    }
    return grew;
}

fn autoref_returned(ow: &mut bfx::Owner, t: &ir::Terminator, k: u32) bool {
    let ps = callee_params(ow, t);
    if k >= ps.len {
        return true;
    }
    let rel = ow.callee_rel(t.callee);
    let cm = t.callee.module;
    let ca = ow.ast_of(cm);
    let pn = ca.at_const(ca.at_const(ca.list(ps)[k as usize]).as_data.parameter.ty);
    if !pn.is_ref_type() {
        return true;
    }
    let tk = ow.lt_tok(cm, pn.as_data.indirect_type.lifetime);
    if tk != 0 && (rel & 0xFFFF) != 0 {
        return true;
    }
    let p0 = ca.at_const(ca.list(ps)[0]);
    let self_ref = ca.at_const(p0.as_data.parameter.ty).is_ref_type() && ow.span_text_is(
        cm,
        ca.at_const(p0.as_data.parameter.name).as_data.name.text,
        "self",
    );
    let rets = ca.ext(t.callee.node).function.returns;
    for r in 0..rets.len {
        let rn = ca.slot_type_node(ca.list(rets)[r as usize]);
        if (tk != 0 || k == 0 || !self_ref) && node_has_lt(ow, cm, rn, tk, 0) {
            return true;
        }
    }
    return false;
}

fn node_has_lt(ow: &bfx::Owner, m: ModuleId, tn: NodeId, tk: u64, depth: i32) bool {
    if tn == NODE_NONE || depth > 6 {
        return false;
    }
    let a = ow.ast_of(m);
    let n = a.at_const(tn);
    if n.has_lt_slot() {
        return ow.lt_tok(m, n.as_data.indirect_type.lifetime) == tk || node_has_lt(
            ow,
            m,
            n.as_data.indirect_type.ty,
            tk,
            depth + 1,
        );
    }
    if n.kind == NodeKind::NODE_ARRAY_TYPE {
        return node_has_lt(ow, m, n.as_data.array_type.element, tk, depth + 1);
    }
    let args = if n.kind == NodeKind::NODE_TYPE_PATH {
        a.at_const(tn).as_data.type_path.args
    } else if n.kind == NodeKind::NODE_TUPLE_TYPE {
        n.as_data.array_literal.elements
    } else {
        return n.kind != NodeKind::NODE_POINTER_TYPE;
    };
    if n.kind == NodeKind::NODE_TYPE_PATH && a.at_const(tn).as_data.type_path.parts.len == 1 && ow.span_text_is(
        m,
        a.at_const(a.list(a.at_const(tn).as_data.type_path.parts)[0]).as_data.name.text,
        "Self",
    ) {
        return true;
    }
    let mut named: u32 = 0;
    for i in 0..args.len {
        let aid = a.list(args)[i as usize];
        if a.at_const(aid).kind == NodeKind::NODE_LIFETIME {
            if ow.lt_tok(m, aid) == tk {
                return true;
            }
            named += 1;
        } else if node_has_lt(ow, m, aid, tk, depth + 1) {
            return true;
        }
    }
    if tk != 0 || n.kind != NodeKind::NODE_TYPE_PATH {
        return false;
    }
    let d = a.path_def(tn);
    return d.node != NODE_NONE && ow.ast_of(d.module).lifetimes_of(d.node).len > named;
}

// Prepend a fresh entry block so the loop header has a dedicated preheader; stage parameter reads
// into temporaries before storing into parameters, then rebuild the statement pool in block order.
fn rewrite(b: &mut ir::CoreBody, ow: &bfx::Owner, tn: &Taint, sites: &Vector<u32>) {
    let mut bt = b.unseal();
    let head = b.entry;
    let sp0 = bt.blocks.at(head as usize).term.span;
    let e = bt.add_block();
    bt.blocks[e as usize].term = ir::goto_term(head, sp0);
    bt.blocks[e as usize].sealed = true;
    b.entry = e;
    let mut slot = Vector::<u32>::new();
    for _ in 0..bt.blocks.len() {
        slot.push(ir::IR_NONE);
    }
    let mut extra = Vector::<ir::Statement>::new();
    let mut extra_at = Vector::<u32>::new();
    let mut rvs = Vector::<ir::Rvalue>::new();
    let mut tmps = Vector::<u32>::new();
    let mut paths = Vector::<u32>::new();
    for s in 0..sites.len() {
        let bi = sites[s];
        let t = bt.blocks.at(bi as usize).term;
        slot.set(bi as usize, extra_at.len() as u32);
        extra_at.push(extra.len() as u32);
        rvs.truncate(0);
        tmps.truncate(0);
        let n = t.args_len;
        for k in 0..n {
            let o = bt.oper_pool[(t.args_start + k) as usize];
            let op = *bt.operands.at(o as usize);
            let pt = bt.locals.at((b.returns + k) as usize).ty;
            let ak = arg_kind(ow, b.module, &op, pt);
            if ak == AK_REF {
                let y = *ow.ast_of(b.module).type_at(pt);
                let mt = (y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8) as u32;
                rvs.push(ir::rv(ir::RV_REF, op.data, mt, 0, pt));
            } else if ak == AK_DEREF {
                let src = *bt.places.at(op.data as usize);
                let ps = bt.projections.len() as u32;
                for i in 0..src.proj_len {
                    bt.projections.push(*bt.projections.at((src.proj_start + i) as usize));
                }
                bt.projections.push(ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: pt });
                bt.places.push(ir::Place { base: src.base, proj_start: ps, proj_len: src.proj_len + 1, ty: pt });
                bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: bt.places.len() as u32 - 1, ty: pt });
                rvs.push(ir::rv(ir::RV_USE, bt.operands.len() as u32 - 1, 0, 0, pt));
            } else if ak == AK_CAST {
                rvs.push(ir::rv(ir::RV_CAST, o, ir::CAST_NUMERIC, 0, pt));
            } else {
                rvs.push(ir::rv(ir::RV_USE, o, 0, 0, pt));
            }
            tmps.push(ir::IR_NONE);
        }
        for k in 0..n {
            let rv = rvs[k as usize];
            if identity_t(&bt, &rv, b.returns + k) || !needs_copy_t(&bt, b.returns, tn, &rv, k) {
                continue;
            }
            let tl = bt.add_local(ir::LocalDecl::anon(rv.target, ir::LS_TEMP, t.span));
            tmps.set(k as usize, tl);
            extra.push(store(&mut bt, tl, rv, t.span));
        }
        for k in 0..n {
            let mut rv = rvs[k as usize];
            let pl = b.returns + k;
            if identity_t(&bt, &rv, pl) {
                continue;
            }
            let tl = tmps[k as usize];
            if tl != ir::IR_NONE {
                bt.places.push(ir::Place { base: tl, proj_start: 0, proj_len: 0, ty: rv.target });
                bt.operands.push(ir::Operand { kind: ir::OP_MOVE, data: bt.places.len() as u32 - 1, ty: rv.target });
                rv = ir::rv(ir::RV_USE, bt.operands.len() as u32 - 1, 0, 0, rv.target);
            }
            bt.locals.index_mut(pl as usize).is_mutable = true;
            extra.push(store(&mut bt, pl, rv, t.span));
        }
        let mut m = TailMiss { span: t.span, at: t.span, local: LOCAL_UNKNOWN, arg: 0, reason: 0 };
        let mut deads = Vector::<ir::Statement>::new();
        b.seal(bt);
        path_after(ow.p(), b, &t, &mut m, true, &mut deads, &mut paths);
        bt = b.unseal();
        assert(m.reason == 0 && tn.raw == ir::IR_NONE, "a converted call passed its checks");
        for i in 0..deads.len() {
            extra.push(deads[i]);
        }
        bt.blocks[bi as usize].term = ir::goto_term(head, t.span);
        b.tail_jumps.push(bi);
    }
    extra_at.push(extra.len() as u32);
    let mut reach = Vector::<bool>::new();
    b.seal(bt);
    reachable(b, &mut reach);
    bt = b.unseal();
    bt.constants.push(
        ir::Constant {
            kind: ir::CK_UNIT,
            ty: Ast::builtin(BuiltinType::BT_VOID),
            val: 0,
            raw: tok::Span::empty(),
            item: DefId { module: 0, node: NODE_NONE },
        },
    );
    let unit = bt.constants.len() as u32 - 1;
    for i in 0..paths.len() {
        let p = paths[i] as usize;
        if reach[p] {
            continue;
        }
        let blk = *bt.blocks.at(p);
        for si in 0..blk.stmt_len {
            let st = *bt.statements.at((blk.stmt_start + si) as usize);
            if st.kind == ir::ST_ASSIGN && bt.rvalues.at(st.rvalue as usize).kind == ir::RV_USE {
                let o = bt.operands.index_mut(bt.rvalues.at(st.rvalue as usize).a as usize);
                o.kind = ir::OP_CONST;
                o.data = unit;
                o.ty = Ast::builtin(BuiltinType::BT_VOID);
            }
        }
        bt.blocks[p].stmt_len = 0;
        bt.blocks[p].term = ir::term0(ir::TM_UNREACHABLE, blk.term.span);
    }
    let mut ns = Vector::<ir::Statement>::with_capacity(bt.statements.len() + extra.len());
    for bi in 0..bt.blocks.len() {
        let blk = *bt.blocks.at(bi);
        let s0 = ns.len() as u32;
        for i in 0..blk.stmt_len {
            ns.push(*bt.statements.at((blk.stmt_start + i) as usize));
        }
        let x = slot[bi];
        if x != ir::IR_NONE {
            for i in extra_at[x as usize]..extra_at[x as usize + 1] {
                ns.push(extra[i as usize]);
            }
        }
        bt.blocks[bi].stmt_start = s0;
        bt.blocks[bi].stmt_len = ns.len() as u32 - s0;
    }
    bt.statements = ns;
    b.seal(bt);
}

fn reachable(b: &ir::CoreBody, out: &mut Vector<bool>) {
    out.clear();
    out.resize_default(b.blocks_len());
    let mut stack = Vector::<u32>::new();
    let mut next = Vector::<u32>::new();
    stack.push(b.entry);
    out.set(b.entry as usize, true);
    while stack.len() != 0 {
        let t = b.block(stack[stack.len() - 1]).term;
        stack.truncate(stack.len() - 1);
        next.truncate(0);
        if t.kind == ir::TM_SWITCH {
            for k in 0..t.sw_len {
                next.push((b.switch_pair((t.sw_start + k) as usize) & 0xFFFFFFFFu64) as u32);
            }
        }
        if t.kind != ir::TM_RETURN && t.kind != ir::TM_UNREACHABLE && t.t0 != ir::IR_NONE {
            next.push(t.t0);
        }
        for k in 0..next.len() {
            if !out[next[k] as usize] {
                out.set(next[k] as usize, true);
                stack.push(next[k]);
            }
        }
    }
}

const fn identity_t(bt: &ir::CoreTables, rv: &ir::Rvalue, l: u32) bool {
    if rv.kind != ir::RV_USE {
        return false;
    }
    let op = *bt.operands.at(rv.a as usize);
    if op.kind == ir::OP_CONST {
        return false;
    }
    let pl = *bt.places.at(op.data as usize);
    return pl.base == l && pl.proj_len == 0;
}

const fn place_reads_t(bt: &ir::CoreTables, pl: ir::PlaceId, l: u32) bool {
    let p = *bt.places.at(pl as usize);
    if p.base == l {
        return true;
    }
    for i in 0..p.proj_len {
        let pj = *bt.projections.at((p.proj_start + i) as usize);
        if pj.kind == ir::PJ_INDEX_OP {
            let op = *bt.operands.at(pj.data as usize);
            if op.kind != ir::OP_CONST && bt.places.at(op.data as usize).base == l {
                return true;
            }
        }
    }
    return false;
}

const fn place_has_deref_t(bt: &ir::CoreTables, pl: ir::PlaceId) bool {
    let p = *bt.places.at(pl as usize);
    for i in 0..p.proj_len {
        if bt.projections.at((p.proj_start + i) as usize).kind == ir::PJ_DEREF {
            return true;
        }
    }
    return false;
}

const fn needs_copy_t(bt: &ir::CoreTables, returns: u32, tn: &Taint, rv: &ir::Rvalue, k: u32) bool {
    let pl = if rv.kind == ir::RV_REF {
        rv.a
    } else {
        let op = *bt.operands.at(rv.a as usize);
        if op.kind == ir::OP_CONST {
            return false;
        }
        if place_has_deref_t(bt, op.data) && tn.on[bt.places.at(op.data as usize).base as usize] {
            return true;
        }
        op.data
    };
    for j in 0..k + 1 {
        if place_reads_t(bt, pl, returns + j) {
            return true;
        }
    }
    return false;
}
fn store(b: &mut ir::CoreTables, l: u32, rv: ir::Rvalue, sp: tok::Span) ir::Statement {
    b.places.push(ir::Place { base: l, proj_start: 0, proj_len: 0, ty: b.locals.at(l as usize).ty });
    b.rvalues.push(rv);
    return ir::Statement {
        kind: ir::ST_ASSIGN,
        place: b.places.len() as u32 - 1,
        rvalue: b.rvalues.len() as u32 - 1,
        a: 0,
        span: sp,
    };
}
