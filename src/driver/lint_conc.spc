// Concurrency lints run over typed modules in `lint_package`:
// 1. Unbounded blocking waits (`std::parallel::*` send/recv/wait/acquire/join) inside `Free::free`
//    (destructors run with cancellation masked; unbounded waits can hang shutdown).
// 2. Loop arms matching wait/cancellation outcomes (`None`/`Rejected`/`Err`/`Cancelled`/`Closed` or
//    `is_cancelled()`) without exiting the loop or mutating the `while` condition.
import ast::ast as ast;
import lexer::token_type as tt;
import module::loader as loader;
import utils::errors as diag;
import utils::diag_codes as dc;

pub(package) fn id_valid(a: &ast::Ast, id: ast::NodeId) bool {
    if id == ast::NODE_NONE {
        return false;
    }
    let raw = (id & ast::NODE_BODY_MASK) as usize;
    let lim = if (id & ast::NODE_BODY) != 0 {
        a.b.nodes.len()
    } else {
        a.nodes.len()
    };
    return raw < lim;
}

pub(package) fn span_text<'a>(src: str<'a>, a: &ast::Ast, id: ast::NodeId) str<'a> {
    if !id_valid(a, id) {
        return "";
    }
    let sp = a.at_const(id).span;
    if sp.start as usize <= sp.end as usize && sp.end as usize <= src.len() {
        return src[sp.start as usize..sp.end as usize];
    }
    return "";
}

pub(package) fn ident_name<'a>(src: str<'a>, a: &ast::Ast, id: ast::NodeId) str<'a> {
    if !id_valid(a, id) {
        return "";
    }
    if a.at_const(id).kind == ast::NodeKind::NODE_IDENTIFIER {
        return span_text(src, a, id);
    }
    return "";
}

fn callee_leaf<'a>(src: str<'a>, a: &ast::Ast, callee: ast::NodeId) (str<'a>, ast::NodeId) {
    if !id_valid(a, callee) {
        return ("", ast::NODE_NONE);
    }
    let mut cur = callee;
    if a.at_const(cur).kind == ast::NodeKind::NODE_GENERIC_SPECIALIZATION {
        cur = a.at_const(cur).as_data.specialization.expression;
    }
    if !id_valid(a, cur) {
        return ("", ast::NODE_NONE);
    }
    let n = a.at_const(cur);
    if n.kind == ast::NodeKind::NODE_MEMBER {
        let m = n.as_data.member.member;
        return (ident_name(src, a, m), cur);
    }
    if n.kind == ast::NodeKind::NODE_IDENTIFIER {
        return (ident_name(src, a, cur), cur);
    }
    return ("", cur);
}

const fn is_unbounded_wait_name(name: str) bool {
    return name == "send" || name == "recv" || name == "send_batch" || name == "recv_batch" || name == "wait" || name == "acquire" || name == "join";
}

const fn is_wait_call_name(name: str) bool {
    return name == "recv" || name == "send" || name == "recv_until" || name == "send_until" || name == "recv_batch" || name == "send_batch" || name == "wait" || name == "wait_until" || name == "accept";
}

const fn is_cancel_variant_name(name: str) bool {
    return name == "None" || name == "Rejected" || name == "Err" || name == "Cancelled" || name == "Closed";
}

fn is_parallel_call(p: &loader::Package, a: &ast::Ast, call_id: ast::NodeId, callee_node: ast::NodeId) bool {
    if let Some(ci) = a.call_info.get(&call_id) {
        let fmod = (*ci >> 40) as usize;
        if fmod < p.modules.len() {
            let mp = p.modules[fmod].path.as_str();
            if mp.starts_with("std::parallel::") {
                return true;
            }
        }
    }
    if id_valid(a, callee_node) {
        let def = a.resolution_def(callee_node);
        if def.node != ast::NODE_NONE && def.module as usize < p.modules.len() {
            let mp = p.modules[def.module as usize].path.as_str();
            if mp.starts_with("std::parallel::") {
                return true;
            }
        }
    }
    return false;
}

fn extend_is_free(src: str, a: &ast::Ast, iface_ty: ast::NodeId) bool {
    if !id_valid(a, iface_ty) {
        return false;
    }
    let t = span_text(src, a, iface_ty);
    return t == "Free" || t.ends_with("::Free");
}

// Walk a `Free::free` body flagging unbounded `std::parallel::*` waits outside `within(...)`.
fn check_free_body(
    p: &loader::Package,
    a: &ast::Ast,
    src: str,
    id: ast::NodeId,
    in_within: bool,
    errs: &mut diag::Errors,
) {
    if !id_valid(a, id) {
        return;
    }
    let n = *a.at_const(id);
    switch n.kind {
        NODE_CALL => {
            let cd = n.as_data.call;
            let (name, cnode) = callee_leaf(src, a, cd.callee);
            let now_within = in_within || name == "within";
            if !in_within && is_unbounded_wait_name(name) && is_parallel_call(p, a, id, cnode) {
                let sp = n.span;
                let slen = if sp.end > sp.start {
                    sp.end - sp.start
                } else {
                    1u32
                };
                errs.warn(
                    dc::FREE_UNBOUNDED_WAIT,
                    sp.start,
                    slen,
                    format(
                        "unbounded blocking wait '{}' inside Free::free (cancellation is masked in destructors); use a try_*/timed variant or wrap in task::within(...)",
                        name,
                    ),
                );
            }
            check_free_body(p, a, src, cd.callee, in_within, errs);
            for i in 0..cd.args.len {
                check_free_body(p, a, src, a.list(cd.args)[i as usize], now_within, errs);
            }
        },
        NODE_BLOCK | NODE_SELECT | NODE_INTERP => {
            let list = n.as_data.block.statements;
            for i in 0..list.len {
                check_free_body(p, a, src, a.list(list)[i as usize], in_within, errs);
            }
        },
        NODE_LET => {
            check_free_body(p, a, src, n.as_data.let_stmt.value, in_within, errs);
        },
        NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_LAUNCH | NODE_OLD => {
            check_free_body(p, a, src, n.as_data.single.value, in_within, errs);
        },
        NODE_RETURN => {
            let list = n.as_data.return_stmt.values;
            for i in 0..list.len {
                check_free_body(p, a, src, a.list(list)[i as usize], in_within, errs);
            }
        },
        NODE_IF => {
            let d = n.as_data.if_stmt;
            check_free_body(p, a, src, d.condition, in_within, errs);
            check_free_body(p, a, src, d.then_branch, in_within, errs);
            check_free_body(p, a, src, d.else_branch, in_within, errs);
        },
        NODE_WHILE => {
            let d = n.as_while();
            check_free_body(p, a, src, d.condition, in_within, errs);
            check_free_body(p, a, src, d.body, in_within, errs);
        },
        NODE_FOR | NODE_INLINE_FOR | NODE_PARALLEL_FOR => {
            let d = a.ext_for(id);
            check_free_body(p, a, src, d.iterable, in_within, errs);
            check_free_body(p, a, src, d.body, in_within, errs);
        },
        NODE_UNARY => {
            check_free_body(p, a, src, n.as_data.unary.operand, in_within, errs);
        },
        NODE_BINARY | NODE_ASSIGNMENT => {
            let d = n.as_binary();
            check_free_body(p, a, src, d.left, in_within, errs);
            check_free_body(p, a, src, d.right, in_within, errs);
        },
        NODE_RANGE => {
            let d = n.as_pattern_range();
            check_free_body(p, a, src, d.start, in_within, errs);
            check_free_body(p, a, src, d.end, in_within, errs);
        },
        NODE_CLOSURE => {
            // Only closures passed directly to `within(...)` run synchronously inside `free`.
            if in_within {
                check_free_body(p, a, src, a.ext(id).closure.body, in_within, errs);
            }
        },
        NODE_INDEX => {
            let d = n.as_data.index;
            check_free_body(p, a, src, d.object, in_within, errs);
            check_free_body(p, a, src, d.index, in_within, errs);
        },
        NODE_MEMBER => {
            check_free_body(p, a, src, n.as_data.member.object, in_within, errs);
        },
        NODE_CAST => {
            check_free_body(p, a, src, n.as_data.cast.expression, in_within, errs);
        },
        NODE_MATCH => {
            let d = n.as_data.match_expr;
            check_free_body(p, a, src, d.value, in_within, errs);
            for i in 0..d.arms.len {
                check_free_body(p, a, src, a.list(d.arms)[i as usize], in_within, errs);
            }
        },
        NODE_MATCH_ARM => {
            let d = n.as_data.match_arm;
            check_free_body(p, a, src, d.guard, in_within, errs);
            check_free_body(p, a, src, d.body, in_within, errs);
        },
        NODE_SELECT_ARM => {
            let d = n.as_select_arm();
            check_free_body(p, a, src, d.body, in_within, errs);
        },
        NODE_ARRAY_LITERAL | NODE_TUPLE => {
            let list = n.as_data.array_literal.elements;
            for i in 0..list.len {
                check_free_body(p, a, src, a.list(list)[i as usize], in_within, errs);
            }
        },
        NODE_STRUCT_INITIALIZER => {
            let list = n.as_data.struct_initializer.fields;
            for i in 0..list.len {
                check_free_body(p, a, src, a.list(list)[i as usize], in_within, errs);
            }
            if n.as_data.struct_initializer.base != ast::NODE_NONE {
                check_free_body(p, a, src, n.as_data.struct_initializer.base, in_within, errs);
            }
        },
        NODE_FIELD_INITIALIZER => {
            check_free_body(p, a, src, n.as_data.field_initializer.value, in_within, errs);
        },
        _ => {},
    }
}

// Collect all identifier names appearing in a `while` condition expression.
fn collect_cond_idents(a: &ast::Ast, src: str, id: ast::NodeId, out: &mut Vector<String>) {
    if !id_valid(a, id) {
        return;
    }
    let n = *a.at_const(id);
    switch n.kind {
        NODE_IDENTIFIER => {
            let nm = ident_name(src, a, id);
            if nm.len() != 0 {
                out.push(String::from_str(nm));
            }
        },
        NODE_UNARY => {
            collect_cond_idents(a, src, n.as_data.unary.operand, out);
        },
        NODE_BINARY => {
            let d = n.as_binary();
            collect_cond_idents(a, src, d.left, out);
            collect_cond_idents(a, src, d.right, out);
        },
        NODE_RANGE => {
            let d = n.as_pattern_range();
            collect_cond_idents(a, src, d.start, out);
            collect_cond_idents(a, src, d.end, out);
        },
        NODE_CALL => {
            let d = n.as_data.call;
            collect_cond_idents(a, src, d.callee, out);
            for i in 0..d.args.len {
                collect_cond_idents(a, src, a.list(d.args)[i as usize], out);
            }
        },
        NODE_MEMBER => {
            collect_cond_idents(a, src, n.as_data.member.object, out);
        },
        NODE_INDEX => {
            let d = n.as_data.index;
            collect_cond_idents(a, src, d.object, out);
            collect_cond_idents(a, src, d.index, out);
        },
        NODE_CAST => {
            collect_cond_idents(a, src, n.as_data.cast.expression, out);
        },
        _ => {},
    }
}

const fn has_str(v: &Vector<String>, s: str) bool {
    for i in 0..v.len() {
        if v.at(i).as_str() == s {
            return true;
        }
    }
    return false;
}

// True if `expr` exits the enclosing loop (`break`, `return`, `panic`, `abort`, `exit`) or writes
// to any variable referenced in the enclosing `while` condition.
fn arm_exits_or_updates_cond(a: &ast::Ast, src: str, id: ast::NodeId, cond_vars: &Vector<String>) bool {
    if !id_valid(a, id) {
        return false;
    }
    let n = *a.at_const(id);
    switch n.kind {
        NODE_BREAK | NODE_RETURN => {
            return true;
        },
        NODE_CALL => {
            let cd = n.as_data.call;
            let (nm, _) = callee_leaf(src, a, cd.callee);
            if nm == "panic" || nm == "abort" || nm == "exit" || nm == "store" {
                return true;
            }
            for i in 0..cd.args.len {
                if arm_exits_or_updates_cond(a, src, a.list(cd.args)[i as usize], cond_vars) {
                    return true;
                }
            }
            return false;
        },
        NODE_ASSIGNMENT => {
            let d = n.as_binary();
            // Check target root identifier against `cond_vars`.
            let mut lhs = d.left;
            while id_valid(a, lhs) {
                let ln = *a.at_const(lhs);
                if ln.kind == ast::NodeKind::NODE_IDENTIFIER {
                    let nm = ident_name(src, a, lhs);
                    if has_str(cond_vars, nm) {
                        return true;
                    }
                    break;
                }
                if ln.kind == ast::NodeKind::NODE_MEMBER {
                    lhs = ln.as_data.member.object;
                } else if ln.kind == ast::NodeKind::NODE_INDEX {
                    lhs = ln.as_data.index.object;
                } else {
                    break;
                }
            }
            return arm_exits_or_updates_cond(a, src, d.right, cond_vars);
        },
        NODE_BLOCK => {
            let list = n.as_data.block.statements;
            for i in 0..list.len {
                if arm_exits_or_updates_cond(a, src, a.list(list)[i as usize], cond_vars) {
                    return true;
                }
            }
            return false;
        },
        NODE_LET => {
            return arm_exits_or_updates_cond(a, src, n.as_data.let_stmt.value, cond_vars);
        },
        NODE_EXPRESSION_STATEMENT | NODE_DEFER => {
            return arm_exits_or_updates_cond(a, src, n.as_data.single.value, cond_vars);
        },
        NODE_IF => {
            let d = n.as_data.if_stmt;
            return arm_exits_or_updates_cond(a, src, d.then_branch, cond_vars) || arm_exits_or_updates_cond(
                a,
                src,
                d.else_branch,
                cond_vars,
            );
        },
        NODE_MATCH => {
            let d = n.as_data.match_expr;
            for i in 0..d.arms.len {
                if arm_exits_or_updates_cond(a, src, a.list(d.arms)[i as usize], cond_vars) {
                    return true;
                }
            }
            return false;
        },
        NODE_MATCH_ARM => {
            return arm_exits_or_updates_cond(a, src, n.as_data.match_arm.body, cond_vars);
        },
        // Do not count `break` of an inner loop as exiting the outer loop; `return` still exits.
        NODE_WHILE | NODE_FOR | NODE_CLOSURE => {
            return false;
        },
        _ => {
            return false;
        },
    }
}

fn pattern_cancel_name<'a>(a: &ast::Ast, src: str<'a>, pat: ast::NodeId) str<'a> {
    if !id_valid(a, pat) {
        return "";
    }
    let n = *a.at_const(pat);
    if n.kind == ast::NodeKind::NODE_PATTERN_NAME {
        let nm = ident_name(src, a, n.as_data.pattern.name);
        if is_cancel_variant_name(nm) {
            return nm;
        }
    } else if n.kind == ast::NodeKind::NODE_PATTERN_OR {
        let kids = n.as_data.pattern.children;
        for i in 0..kids.len {
            let nm = pattern_cancel_name(a, src, a.list(kids)[i as usize]);
            if nm.len() != 0 {
                return nm;
            }
        }
    }
    return "";
}

fn is_wait_scrutinee(p: &loader::Package, a: &ast::Ast, src: str, expr: ast::NodeId, wait_vars: &Vector<String>) bool {
    if !id_valid(a, expr) {
        return false;
    }
    let n = *a.at_const(expr);
    if n.kind == ast::NodeKind::NODE_CALL {
        let (nm, cnode) = callee_leaf(src, a, n.as_data.call.callee);
        return is_wait_call_name(nm) && is_parallel_call(p, a, expr, cnode);
    }
    if n.kind == ast::NodeKind::NODE_IDENTIFIER {
        return has_str(wait_vars, ident_name(src, a, expr));
    }
    return false;
}

fn is_cancel_check_cond(p: &loader::Package, a: &ast::Ast, src: str, cond: ast::NodeId) bool {
    if !id_valid(a, cond) {
        return false;
    }
    let n = *a.at_const(cond);
    if n.kind == ast::NodeKind::NODE_CALL {
        let (nm, cnode) = callee_leaf(src, a, n.as_data.call.callee);
        return nm == "is_cancelled" && is_parallel_call(p, a, cond, cnode);
    }
    if n.kind == ast::NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Bang {
        let opnd = n.as_data.unary.operand;
        if id_valid(a, opnd) && a.at_const(opnd).kind == ast::NodeKind::NODE_CALL {
            let (nm, cnode) = callee_leaf(src, a, a.at_const(opnd).as_data.call.callee);
            return (nm == "wait" || nm == "wait_until") && is_parallel_call(p, a, opnd, cnode);
        }
    }
    return false;
}

fn check_loop_body(
    p: &loader::Package,
    a: &ast::Ast,
    src: str,
    id: ast::NodeId,
    cond_vars: &Vector<String>,
    wait_vars: &mut Vector<String>,
    errs: &mut diag::Errors,
) {
    if !id_valid(a, id) {
        return;
    }
    let n = *a.at_const(id);
    switch n.kind {
        NODE_BLOCK => {
            let saved = wait_vars.len();
            let list = n.as_data.block.statements;
            for i in 0..list.len {
                check_loop_body(p, a, src, a.list(list)[i as usize], cond_vars, wait_vars, errs);
            }
            wait_vars.truncate(saved);
        },
        NODE_LET => {
            let ld = n.as_let();
            if is_wait_scrutinee(p, a, src, ld.value, wait_vars) {
                let nm = ident_name(src, a, ld.name);
                if nm.len() != 0 {
                    wait_vars.push(String::from_str(nm));
                }
            }
            check_loop_body(p, a, src, ld.value, cond_vars, wait_vars, errs);
        },
        NODE_EXPRESSION_STATEMENT => {
            check_loop_body(p, a, src, n.as_data.single.value, cond_vars, wait_vars, errs);
        },
        NODE_MATCH => {
            let md = n.as_data.match_expr;
            let is_wait = is_wait_scrutinee(p, a, src, md.value, wait_vars);
            for i in 0..md.arms.len {
                let aid = a.list(md.arms)[i as usize];
                if !id_valid(a, aid) {
                    continue;
                }
                let ma = a.at_const(aid).as_data.match_arm;
                if is_wait {
                    let vname = pattern_cancel_name(a, src, ma.pattern);
                    if vname.len() != 0 && !arm_exits_or_updates_cond(a, src, ma.body, cond_vars) {
                        let sp = a.at_const(aid).span;
                        let slen = if sp.end > sp.start {
                            sp.end - sp.start
                        } else {
                            1u32
                        };
                        errs.warn(
                            dc::CANCEL_LOOP_NO_EXIT,
                            sp.start,
                            slen,
                            format(
                                "loop arm matches '{}' from a blocking wait without exiting the loop or updating the loop condition (can spin after cancellation/close)",
                                vname,
                            ),
                        );
                    }
                }
                check_loop_body(p, a, src, ma.body, cond_vars, wait_vars, errs);
            }
        },
        NODE_IF => {
            let d = n.as_data.if_stmt;
            if is_cancel_check_cond(p, a, src, d.condition) && !arm_exits_or_updates_cond(
                a,
                src,
                d.then_branch,
                cond_vars,
            ) {
                let sp = n.span;
                let slen = if sp.end > sp.start {
                    sp.end - sp.start
                } else {
                    1u32
                };
                errs.warn(
                    dc::CANCEL_LOOP_NO_EXIT,
                    sp.start,
                    slen,
                    String::from_str(
                        "loop branch handles cancellation without exiting the loop or updating the loop condition",
                    ),
                );
            }
            check_loop_body(p, a, src, d.then_branch, cond_vars, wait_vars, errs);
            check_loop_body(p, a, src, d.else_branch, cond_vars, wait_vars, errs);
        },
        NODE_WHILE => {
            // Nested loop starts its own condition-variable set.
            let wd = n.as_while();
            let mut inner_cond = Vector::<String>::new();
            collect_cond_idents(a, src, wd.condition, &mut inner_cond);
            let mut inner_waits = Vector::<String>::new();
            check_loop_body(p, a, src, wd.body, &inner_cond, &mut inner_waits, errs);
        },
        NODE_FOR => {
            let fd = a.ext_for(id);
            let inner_cond = Vector::<String>::new();
            let mut inner_waits = Vector::<String>::new();
            check_loop_body(p, a, src, fd.body, &inner_cond, &mut inner_waits, errs);
        },
        _ => {},
    }
}

fn check_fn_loops(p: &loader::Package, a: &ast::Ast, src: str, id: ast::NodeId, errs: &mut diag::Errors) {
    if !id_valid(a, id) {
        return;
    }
    let n = *a.at_const(id);
    switch n.kind {
        NODE_WHILE => {
            let wd = n.as_while();
            let mut cond_vars = Vector::<String>::new();
            collect_cond_idents(a, src, wd.condition, &mut cond_vars);
            let mut wait_vars = Vector::<String>::new();
            check_loop_body(p, a, src, wd.body, &cond_vars, &mut wait_vars, errs);
        },
        NODE_BLOCK | NODE_SELECT => {
            let list = n.as_data.block.statements;
            for i in 0..list.len {
                check_fn_loops(p, a, src, a.list(list)[i as usize], errs);
            }
        },
        NODE_IF => {
            let d = n.as_data.if_stmt;
            check_fn_loops(p, a, src, d.then_branch, errs);
            check_fn_loops(p, a, src, d.else_branch, errs);
        },
        NODE_FOR | NODE_INLINE_FOR | NODE_PARALLEL_FOR => {
            check_fn_loops(p, a, src, a.ext(id).for_stmt.body, errs);
        },
        NODE_LET => {
            check_fn_loops(p, a, src, n.as_data.let_stmt.value, errs);
        },
        NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_LAUNCH => {
            check_fn_loops(p, a, src, n.as_data.single.value, errs);
        },
        NODE_CALL => {
            let cd = n.as_data.call;
            for i in 0..cd.args.len {
                check_fn_loops(p, a, src, a.list(cd.args)[i as usize], errs);
            }
        },
        NODE_CLOSURE => {
            check_fn_loops(p, a, src, a.ext(id).closure.body, errs);
        },
        NODE_MATCH => {
            let md = n.as_data.match_expr;
            for i in 0..md.arms.len {
                let aid = a.list(md.arms)[i as usize];
                if id_valid(a, aid) {
                    check_fn_loops(p, a, src, a.at_const(aid).as_data.match_arm.body, errs);
                }
            }
        },
        NODE_SELECT_ARM => {
            check_fn_loops(p, a, src, n.as_data.select_arm.body, errs);
        },
        _ => {},
    }
}

/// Run concurrency lints on module `mi`, recording any warnings into `errs`.
pub(package) fn check_module(p: &loader::Package, mi: usize, errs: &mut diag::Errors) {
    if !p.modules[mi].has_ast {
        return;
    }
    let a = p.module_ast_const(mi as ast::ModuleId);
    let src = p.modules[mi].orig_source();
    if !id_valid(a, a.root) || a.at_const(a.root).kind != ast::NodeKind::NODE_PROGRAM {
        return;
    }
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let id = a.list(items)[i as usize];
        if !id_valid(a, id) {
            continue;
        }
        let n = *a.at_const(id);
        if n.kind == ast::NodeKind::NODE_FUNCTION {
            let fd = a.ext(id).function;
            check_fn_loops(p, a, src, fd.body, errs);
        } else if n.kind == ast::NodeKind::NODE_EXTEND {
            let ed = a.ext_extend(id);
            let is_free = extend_is_free(src, a, ed.interface_type);
            for j in 0..ed.items.len {
                let mid = a.list(ed.items)[j as usize];
                if !id_valid(a, mid) || a.at_const(mid).kind != ast::NodeKind::NODE_FUNCTION {
                    continue;
                }
                let fd = a.ext(mid).function;
                check_fn_loops(p, a, src, fd.body, errs);
                if is_free && ident_name(src, a, fd.name) == "free" {
                    check_free_body(p, a, src, fd.body, false, errs);
                }
            }
        }
    }
}
