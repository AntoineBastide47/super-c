// Stylistic lint pass over typed modules: enforces the 5000-line file cap and naming
// conventions (`UPPER_SNAKE_CASE` constants, `snake_case` functions/parameters/variables/modules,
// `PascalCase` structs/enums/unions/interfaces), skipping `extern "C"`, `@export`/`@import`,
// and `_`-prefixed names.
import ast::ast as ast;
import driver::lint_conc as lconc;
import module::loader as loader;
import utils::errors as diag;
import utils::diag_codes as dc;

const MAX_FILE_LINES: usize = 5000;

const fn is_skipped_name(name: str) bool {
    return name.len() == 0 || name.byte_at(0) == b'_';
}

const fn is_ident_text(name: str) bool {
    if name.len() == 0 {
        return false;
    }
    for i in 0..name.len() {
        let b = name.byte_at(i);
        let ok = b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z' || b >= b'0' && b <= b'9' || b == b'_';
        if !ok {
            return false;
        }
    }
    return true;
}

const fn is_upper_snake(name: str) bool {
    if is_skipped_name(name) {
        return true;
    }
    let b0 = name.byte_at(0);
    if b0 < b'A' || b0 > b'Z' {
        return false;
    }
    for i in 1..name.len() {
        let b = name.byte_at(i);
        let ok = b >= b'A' && b <= b'Z' || b >= b'0' && b <= b'9' || b == b'_';
        if !ok {
            return false;
        }
    }
    return true;
}

const fn is_lower_snake(name: str) bool {
    if is_skipped_name(name) {
        return true;
    }
    let b0 = name.byte_at(0);
    if b0 < b'a' || b0 > b'z' {
        return false;
    }
    for i in 1..name.len() {
        let b = name.byte_at(i);
        let ok = b >= b'a' && b <= b'z' || b >= b'0' && b <= b'9' || b == b'_';
        if !ok {
            return false;
        }
    }
    return true;
}

const fn is_pascal(name: str) bool {
    if is_skipped_name(name) {
        return true;
    }
    let b0 = name.byte_at(0);
    if b0 < b'A' || b0 > b'Z' {
        return false;
    }
    for i in 1..name.len() {
        let b = name.byte_at(i);
        let ok = b >= b'A' && b <= b'Z' || b >= b'a' && b <= b'z' || b >= b'0' && b <= b'9';
        if !ok {
            return false;
        }
    }
    return true;
}

const fn count_lines(src: str) usize {
    if src.len() == 0 {
        return 0;
    }
    let mut n: usize = 0;
    for i in 0..src.len() {
        if src.byte_at(i) == b'\n' {
            n += 1;
        }
    }
    if src.byte_at(src.len() - 1) != b'\n' {
        n += 1;
    }
    return n;
}

fn is_ffi_pinned(a: &ast::Ast, id: ast::NodeId) bool {
    return a.attr_of(id, ast::AttrKind::ATTR_EXPORT) != null || a.attr_of(id, ast::AttrKind::ATTR_IMPORT) != null;
}

fn check_const_name(a: &ast::Ast, src: str, name_id: ast::NodeId, errs: &mut diag::Errors) {
    if !lconc::id_valid(a, name_id) {
        return;
    }
    let name = lconc::ident_name(src, a, name_id);
    if !is_upper_snake(name) {
        errs.warn_span(
            dc::STYLE_CONST_NAMING,
            a.at_const(name_id).span,
            format("constant '{}' should use UPPER_SNAKE_CASE", name),
        );
    }
}

fn check_fn_name(a: &ast::Ast, src: str, name_id: ast::NodeId, errs: &mut diag::Errors) {
    if !lconc::id_valid(a, name_id) {
        return;
    }
    let name = lconc::ident_name(src, a, name_id);
    if !is_lower_snake(name) {
        errs.warn_span(
            dc::STYLE_FN_NAMING,
            a.at_const(name_id).span,
            format("function '{}' should use lowercase snake_case", name),
        );
    }
}

fn check_param_name(a: &ast::Ast, src: str, name_id: ast::NodeId, errs: &mut diag::Errors) {
    if !lconc::id_valid(a, name_id) {
        return;
    }
    let name = lconc::ident_name(src, a, name_id);
    if !is_lower_snake(name) {
        errs.warn_span(
            dc::STYLE_PARAM_NAMING,
            a.at_const(name_id).span,
            format("parameter '{}' should use lowercase snake_case", name),
        );
    }
}

fn check_var_name(a: &ast::Ast, src: str, name_id: ast::NodeId, errs: &mut diag::Errors) {
    if !lconc::id_valid(a, name_id) {
        return;
    }
    let name = lconc::ident_name(src, a, name_id);
    if !is_lower_snake(name) {
        errs.warn_span(
            dc::STYLE_VAR_NAMING,
            a.at_const(name_id).span,
            format("variable '{}' should use lowercase snake_case", name),
        );
    }
}

fn check_type_name(a: &ast::Ast, src: str, label: str, name_id: ast::NodeId, errs: &mut diag::Errors) {
    if !lconc::id_valid(a, name_id) {
        return;
    }
    let name = lconc::ident_name(src, a, name_id);
    if !is_pascal(name) {
        errs.warn_span(
            dc::STYLE_TYPE_NAMING,
            a.at_const(name_id).span,
            format("{} '{}' should use PascalCase", label, name),
        );
    }
}

fn check_param_list(a: &ast::Ast, src: str, params: ast::NodeList, errs: &mut diag::Errors) {
    for i in 0..params.len {
        let pid = a.list(params)[i as usize];
        if !lconc::id_valid(a, pid) {
            continue;
        }
        let pn = a.at_const(pid);
        if pn.kind == ast::NodeKind::NODE_PARAMETER {
            check_param_name(a, src, pn.as_data.parameter.name, errs);
        } else if pn.kind == ast::NodeKind::NODE_IDENTIFIER {
            check_param_name(a, src, pid, errs);
        }
    }
}

fn check_binding_pat(a: &ast::Ast, src: str, mi: ast::ModuleId, pat0: ast::NodeId, errs: &mut diag::Errors) {
    if !lconc::id_valid(a, pat0) {
        return;
    }
    let mut stack = Vector::<ast::NodeId>::new();
    stack.push(pat0);
    let mut steps: usize = 0;
    let limit = a.nnodes() + 16;
    while stack.len() != 0 && steps < limit {
        steps += 1;
        let id = stack.pop().unwrap();
        if !lconc::id_valid(a, id) {
            continue;
        }
        let n = *a.at_const(id);
        switch n.kind {
            NODE_IDENTIFIER => {
                check_var_name(a, src, id, errs);
            },
            NODE_PATTERN_NAME => {
                let pd = n.as_data.pattern;
                if lconc::id_valid(a, pd.name) {
                    let res = a.resolution_def(pd.name);
                    let is_resolved_sym = res.node != ast::NODE_NONE && (res.module != mi || res.node != id && res.node != pd.name);
                    if !is_resolved_sym {
                        check_var_name(a, src, pd.name, errs);
                    }
                }
                let mut i = pd.children.len;
                while i > 0 {
                    i -= 1;
                    stack.push(a.list(pd.children)[i as usize]);
                }
            },
            NODE_PATTERN_TUPLE | NODE_PATTERN_STRUCT | NODE_PATTERN_SLICE | NODE_PATTERN_FIELD => {
                let ch = n.as_data.pattern.children;
                let mut i = ch.len;
                while i > 0 {
                    i -= 1;
                    stack.push(a.list(ch)[i as usize]);
                }
            },
            NODE_PATTERN_OR => {
                let ch = n.as_data.pattern.children;
                if ch.len != 0 {
                    stack.push(a.list(ch)[0]);
                }
            },
            NODE_PATTERN_REST => {
                stack.push(n.as_data.pattern.name);
            },
            _ => {},
        }
    }
}

fn push_list_rev(a: &ast::Ast, list: ast::NodeList, stack: &mut Vector<ast::NodeId>) {
    let mut i = list.len;
    while i > 0 {
        i -= 1;
        stack.push(a.list(list)[i as usize]);
    }
}

fn check_body(a: &ast::Ast, src: str, mi: ast::ModuleId, body_id: ast::NodeId, errs: &mut diag::Errors) {
    if !lconc::id_valid(a, body_id) {
        return;
    }
    let body_start = a.at_const(body_id).span.start;
    let mut stack = Vector::<ast::NodeId>::new();
    stack.push(body_id);
    let mut steps: usize = 0;
    let limit = a.nnodes() * 2 + 64;
    while stack.len() != 0 && steps < limit {
        steps += 1;
        let id = stack.pop().unwrap();
        if !lconc::id_valid(a, id) {
            continue;
        }
        let n = *a.at_const(id);
        switch n.kind {
            NODE_BLOCK | NODE_SELECT | NODE_INTERP => {
                push_list_rev(a, n.as_data.block.statements, &mut stack);
            },
            NODE_CONST => {
                let cd = n.as_const_def();
                if !cd.is_extern && !cd.is_static_mut && !is_ffi_pinned(a, id) {
                    check_const_name(a, src, cd.name, errs);
                }
                stack.push(cd.value);
            },
            NODE_LET => {
                let ld = n.as_let();
                if n.span.start >= body_start {
                    check_binding_pat(a, src, mi, ld.name, errs);
                }
                stack.push(ld.value);
            },
            NODE_FOR | NODE_INLINE_FOR | NODE_PARALLEL_FOR | NODE_FORALL | NODE_EXISTS => {
                let fl = a.ext_for(id);
                check_binding_pat(a, src, mi, fl.binding, errs);
                stack.push(fl.body);
                stack.push(fl.iterable);
            },
            NODE_CLOSURE => {
                let cl = a.ext_closure(id);
                check_param_list(a, src, cl.params, errs);
                stack.push(cl.body);
            },
            NODE_IF => {
                let d = n.as_data.if_stmt;
                stack.push(d.else_branch);
                stack.push(d.then_branch);
                stack.push(d.condition);
            },
            NODE_WHILE => {
                let d = n.as_while();
                stack.push(d.body);
                stack.push(d.condition);
            },
            NODE_MATCH => {
                let d = n.as_data.match_expr;
                push_list_rev(a, d.arms, &mut stack);
                stack.push(d.value);
            },
            NODE_MATCH_ARM | NODE_MATCHES => {
                let d = n.as_data.match_arm;
                check_binding_pat(a, src, mi, d.pattern, errs);
                stack.push(d.body);
                stack.push(d.guard);
            },
            NODE_SELECT_ARM => {
                let d = n.as_select_arm();
                check_binding_pat(a, src, mi, d.binding, errs);
                stack.push(d.body);
                stack.push(d.value);
                stack.push(d.op);
            },
            NODE_RETURN => {
                push_list_rev(a, n.as_data.return_stmt.values, &mut stack);
            },
            NODE_BREAK => {
                stack.push(n.as_data.flow.value);
            },
            NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_LAUNCH | NODE_OLD => {
                stack.push(n.as_single().value);
            },
            NODE_UNARY => {
                stack.push(n.as_unary().operand);
            },
            NODE_BINARY | NODE_ASSIGNMENT | NODE_STATIC_ASSERT => {
                let d = n.as_binary();
                stack.push(d.right);
                stack.push(d.left);
            },
            NODE_CALL => {
                let d = n.as_data.call;
                push_list_rev(a, d.args, &mut stack);
                stack.push(d.callee);
            },
            NODE_INDEX => {
                let d = n.as_data.index;
                stack.push(d.index);
                stack.push(d.object);
            },
            NODE_MEMBER => {
                stack.push(n.as_member().object);
            },
            NODE_CAST => {
                stack.push(n.as_cast().expression);
            },
            NODE_GENERIC_SPECIALIZATION => {
                stack.push(n.as_data.specialization.expression);
            },
            NODE_RANGE => {
                let d = n.as_pattern_range();
                stack.push(d.end);
                stack.push(d.start);
            },
            NODE_ARRAY_LITERAL | NODE_TUPLE => {
                push_list_rev(a, n.as_array_literal().elements, &mut stack);
            },
            NODE_STRUCT_INITIALIZER => {
                let d = n.as_data.struct_initializer;
                stack.push(d.base);
                push_list_rev(a, d.fields, &mut stack);
            },
            NODE_FIELD_INITIALIZER => {
                stack.push(n.as_data.field_initializer.value);
            },
            _ => {},
        }
    }
}

fn check_module_name(p: &loader::Package, mi: usize, src: str, errs: &mut diag::Errors) {
    let md = p.modules.at(mi);
    if md.implicit_index || md.file.len() == 0 {
        return;
    }
    let len = if src.len() > 0 {
        1u32
    } else {
        0u32
    };
    let base = loader::basename_of(&md.file);
    let stem = if base.ends_with(".spc") {
        base.slice(0, base.len() - 4)
    } else {
        base
    };
    let mut warned_stem = false;
    if !is_lower_snake(stem) {
        errs.warn(dc::STYLE_MODULE_NAMING, 0, len, format("module '{}' should use lowercase snake_case", stem));
        warned_stem = true;
    }
    let mp = md.path.as_str();
    if mp.len() == 0 || mp.starts_with("::") || mp.starts_with("..::") || mp == ".." {
        return;
    }
    let mf = md.file.as_str();
    if mf.len() >= 2 && mf.byte_at(1) == b':' && mp.starts_with(mf.slice(0, 2)) {
        return;
    }
    let mut start: usize = 0;
    let mut i: usize = 0;
    while i <= mp.len() {
        let sep = i + 1 < mp.len() && mp.byte_at(i) == b':' && mp.byte_at(i + 1) == b':';
        if i == mp.len() || sep {
            let seg = mp.slice(start, i);
            let is_last = i == mp.len();
            if !(is_last && warned_stem && seg == stem) && !is_lower_snake(seg) {
                errs.warn(dc::STYLE_MODULE_NAMING, 0, len, format("module '{}' should use lowercase snake_case", seg));
            }
            if sep {
                i += 2;
                start = i;
                continue;
            }
        }
        i += 1;
    }
}

fn check_function(a: &ast::Ast, src: str, mi: ast::ModuleId, id: ast::NodeId, check_name: bool, errs: &mut diag::Errors) {
    let fd = a.ext(id).function;
    if fd.is_extern() {
        return;
    }
    if lconc::id_valid(a, fd.name) && !is_ident_text(lconc::ident_name(src, a, fd.name)) {
        return;
    }
    if check_name && !is_ffi_pinned(a, id) {
        check_fn_name(a, src, fd.name, errs);
    }
    check_param_list(a, src, fd.params, errs);
    check_param_list(a, src, fd.named_returns, errs);
    check_body(a, src, mi, fd.body, errs);
}

/// Run stylistic lints (file line cap and naming conventions) on typed module `mi`.
pub(package) fn check_module(p: &loader::Package, mi: usize, errs: &mut diag::Errors) {
    if mi >= p.modules.len() || !p.modules[mi].has_ast {
        return;
    }
    let md = p.modules.at(mi);
    let src = md.orig_source();
    if !md.implicit_index && md.file.len() != 0 {
        let lines = count_lines(src);
        if lines > MAX_FILE_LINES {
            let len = if src.len() > 0 {
                1u32
            } else {
                0u32
            };
            errs.warn(
                dc::STYLE_FILE_TOO_LONG,
                0,
                len,
                format(
                    "file has {} lines (limit is 5000): large files slow down compiler speed and are harder to maintain; refactor or split it into smaller files",
                    lines,
                ),
            );
        }
    }
    check_module_name(p, mi, src, errs);

    let a = p.module_ast_const(mi as ast::ModuleId);
    if !lconc::id_valid(a, a.root) || a.at_const(a.root).kind != ast::NodeKind::NODE_PROGRAM {
        return;
    }
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let id = a.list(items)[i as usize];
        if !lconc::id_valid(a, id) || p.is_gen_synth(mi as ast::ModuleId, id) {
            continue;
        }
        let n = *a.at_const(id);
        switch n.kind {
            NODE_EXTERN_BLOCK => {},
            NODE_CONST => {
                let cd = n.as_const_def();
                if !cd.is_extern && !cd.is_static_mut && !is_ffi_pinned(a, id) {
                    check_const_name(a, src, cd.name, errs);
                }
            },
            NODE_FUNCTION => {
                check_function(a, src, mi as ast::ModuleId, id, true, errs);
            },
            NODE_STRUCT => {
                let ag = a.ext_agg(id);
                if !ag.is_extern && !is_ffi_pinned(a, id) {
                    let is_builtin_str = md.pkg == loader::PKG_STD && lconc::id_valid(a, ag.name) && lconc::ident_name(
                        src,
                        a,
                        ag.name,
                    ) == "str";
                    if !is_builtin_str {
                        let label = if ag.is_union {
                            "union"
                        } else {
                            "struct"
                        };
                        check_type_name(a, src, label, ag.name, errs);
                    }
                }
            },
            NODE_ENUM => {
                let ag = a.ext_agg(id);
                if !ag.is_extern && !is_ffi_pinned(a, id) {
                    check_type_name(a, src, "enum", ag.name, errs);
                }
            },
            NODE_INTERFACE => {
                let idata = a.ext(id).interface_def;
                if !is_ffi_pinned(a, id) {
                    check_type_name(a, src, "interface", idata.name, errs);
                }
                for j in 0..idata.items.len {
                    let mid = a.list(idata.items)[j as usize];
                    if !lconc::id_valid(a, mid) {
                        continue;
                    }
                    let mn = *a.at_const(mid);
                    if mn.kind == ast::NodeKind::NODE_FUNCTION {
                        check_function(a, src, mi as ast::ModuleId, mid, true, errs);
                    } else if mn.kind == ast::NodeKind::NODE_CONST {
                        let cd = mn.as_const_def();
                        if !cd.is_extern && !cd.is_static_mut && !is_ffi_pinned(a, mid) {
                            check_const_name(a, src, cd.name, errs);
                        }
                    }
                }
            },
            NODE_EXTEND => {
                let ed = a.ext_extend(id);
                let is_iface_impl = ed.interface_type != ast::NODE_NONE;
                for j in 0..ed.items.len {
                    let mid = a.list(ed.items)[j as usize];
                    if !lconc::id_valid(a, mid) || p.is_gen_synth(mi as ast::ModuleId, mid) {
                        continue;
                    }
                    let mn = *a.at_const(mid);
                    if mn.kind == ast::NodeKind::NODE_FUNCTION {
                        check_function(a, src, mi as ast::ModuleId, mid, !is_iface_impl, errs);
                    } else if mn.kind == ast::NodeKind::NODE_CONST {
                        let cd = mn.as_const_def();
                        if !is_iface_impl && !cd.is_extern && !cd.is_static_mut && !is_ffi_pinned(a, mid) {
                            check_const_name(a, src, cd.name, errs);
                        }
                    }
                }
            },
            _ => {},
        }
    }
}
