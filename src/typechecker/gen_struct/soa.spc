// SoA and AoSoA container and loop desugaring.
import typechecker::gen_struct::core as *;
import typechecker::gen_struct::desugar as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import module::loader as loader;

fn soa_is_pure_place(ast: &Ast, id0: NodeId) bool {
    let mut id = ast.peel(id0, false);
    for _d in 0..16 {
        let nd = *ast.at_const(id);
        if nd.kind == NodeKind::NODE_IDENTIFIER {
            return true;
        }
        if nd.kind == NodeKind::NODE_MEMBER && !nd.as_member().path {
            id = ast.peel(nd.as_data.member.object, false);
            continue;
        }
        if nd.kind == NodeKind::NODE_UNARY && nd.as_unary().op == tt::TokenType::Star {
            id = ast.peel(nd.as_data.unary.operand, false);
            continue;
        }
        return false;
    }
    return false;
}

fn soa_is_tuple_struct(p: &loader::Package, elem_ty: TypeId) bool {
    if elem_ty == TYPE_NONE || elem_ty == TYPE_ERROR {
        return false;
    }
    let y = tt_get(p, elem_ty);
    let mut dm: ModuleId = 0;
    let mut dn = NODE_NONE;
    if y.kind == TypeKind::TYPE_STRUCT {
        dm = y.module;
        dn = y.as_data.decl;
    } else if y.kind == TypeKind::TYPE_INSTANCE {
        let it = tt_inst(p, y.as_data.inst);
        dm = it.module;
        dn = it.decl;
    } else {
        return false;
    }
    let a = p.module_ast_const(dm);
    return a.at_const(dn).kind == NodeKind::NODE_STRUCT && a.ext_agg(dn).is_tuple;
}

fn soa_is_fn_def(p: &loader::Package, d: DefId) bool {
    if d.node == NODE_NONE || d.module as usize >= p.modules.len() || !p.modules[d.module as usize].has_ast {
        return false;
    }
    return p.module_ast_const(d.module).at_const(d.node).kind == NodeKind::NODE_FUNCTION;
}

fn soa_field_name(p: &loader::Package, m: ModuleId, mname: NodeId, is_tup: bool) String {
    let sp = p.modules[m as usize].ast.get_ref().at_const(mname).as_data.name.text;
    let raw = p.modules[m as usize].source.as_str().slice(sp.start as usize, sp.end as usize);
    if is_tup {
        return format("_{}", raw);
    }
    return String::from(raw);
}

fn soa_mk_ref_ident(p: &mut loader::Package, m: ModuleId, name: str, target: DefId) NodeId {
    let id = mk_ident(p, m, name);
    let ast = p.modules[m as usize].ast.get_mut();
    ast.grow_sidetables();
    ast.set_resolution_def(id, target);
    return id;
}

fn soa_mk_usize_lit(p: &mut loader::Package, m: ModuleId, val: i64) NodeId {
    let s = format("{}usize", val);
    return mk_lit(p, m, &s, tt::TokenType::IntegerLiteral);
}

fn soa_mk_const_expr(p: &mut loader::Package, m: ModuleId, w_ty: TypeId) NodeId {
    let y = tt_get(p, w_ty);
    if y.kind == TypeKind::TYPE_CONST {
        return soa_mk_usize_lit(p, m, y.as_data.value);
    }
    if y.kind == TypeKind::TYPE_GENERIC {
        let nm = def_name_str(p, y.module, y.as_data.decl);
        return soa_mk_ref_ident(p, m, &nm, DefId { module: y.module, node: y.as_data.decl });
    }
    return soa_mk_usize_lit(p, m, 0);
}

fn soa_mk_member(p: &mut loader::Package, m: ModuleId, obj: NodeId, field: str, sp: tok::Span) NodeId {
    let mem = mk_ident(p, m, field);
    return p.modules[m as usize].ast.get_mut().add(
        Node {
            kind: NODE_MEMBER,
            span: sp,
            as_data: NodeAs {
                member: MemberData { object: obj, member: mem, path: false, targs: NodeList { start: 0, len: 0 } },
            },
        },
    );
}

fn soa_mk_addr(p: &mut loader::Package, m: ModuleId, opnd: NodeId, is_mut: bool, sp: tok::Span) NodeId {
    let q = pick(is_mut, TypeQualifier::TYPE_QUAL_MUT, TypeQualifier::TYPE_QUAL_NONE);
    return p.modules[m as usize].ast.get_mut().add(
        Node {
            kind: NODE_UNARY,
            span: sp,
            as_data: NodeAs { unary: UnaryData { op: tt::TokenType::Ampersand, operand: opnd, qualifier: q } },
        },
    );
}

fn soa_mk_deref(p: &mut loader::Package, m: ModuleId, opnd: NodeId, sp: tok::Span) NodeId {
    return p.modules[m as usize].ast.get_mut().add(
        Node {
            kind: NODE_UNARY,
            span: sp,
            as_data: NodeAs { unary: UnaryData { op: tt::TokenType::Star, operand: opnd, qualifier: TYPE_QUAL_NONE } },
        },
    );
}

fn soa_mk_bin(p: &mut loader::Package, m: ModuleId, op: tt::TokenType, l: NodeId, r: NodeId, sp: tok::Span) NodeId {
    return p.modules[m as usize].ast.get_mut().add(
        Node { kind: NODE_BINARY, span: sp, as_data: NodeAs { binary: BinaryData { op: op, left: l, right: r } } },
    );
}

fn soa_mk_index(p: &mut loader::Package, m: ModuleId, obj: NodeId, idx: NodeId, sp: tok::Span) NodeId {
    return p.modules[m as usize].ast.get_mut().add(
        Node { kind: NODE_INDEX, span: sp, as_data: NodeAs { index: IndexData { object: obj, index: idx } } },
    );
}

fn soa_mk_call(p: &mut loader::Package, m: ModuleId, callee: NodeId, args: &Vector<NodeId>, sp: tok::Span) NodeId {
    let ast = p.modules[m as usize].ast.get_mut();
    let al = commit_vec(ast, args);
    return ast.add(Node { kind: NODE_CALL, span: sp, as_data: NodeAs { call: CallData { callee: callee, args: al } } });
}

fn soa_mk_helper_call(p: &mut loader::Package, m: ModuleId, hname: str, args: &Vector<NodeId>, sp: tok::Span) NodeId {
    let hdef = p.soa_helper(hname);
    let callee = soa_mk_ref_ident(p, m, hname, hdef);
    return soa_mk_call(p, m, callee, args, sp);
}

fn soa_mk_method_call(
    p: &mut loader::Package,
    m: ModuleId,
    obj: NodeId,
    mname: str,
    args: &Vector<NodeId>,
    sp: tok::Span,
) NodeId {
    let callee = soa_mk_member(p, m, obj, mname, sp);
    return soa_mk_call(p, m, callee, args, sp);
}

fn soa_mk_let(p: &mut loader::Package, m: ModuleId, name: str, val: NodeId, is_mut: bool, sp: tok::Span) NodeId {
    let nm = mk_ident(p, m, name);
    let ast = p.modules[m as usize].ast.get_mut();
    let ln = ast.add(
        Node {
            kind: NODE_LET,
            span: sp,
            as_data: NodeAs { let_stmt: LetData { name: nm, ty: NODE_NONE, value: val, is_mutable: is_mut } },
        },
    );
    ast.grow_sidetables();
    return ln;
}

fn soa_mk_expr_stmt(p: &mut loader::Package, m: ModuleId, val: NodeId, semi: bool, sp: tok::Span) NodeId {
    return p.modules[m as usize].ast.get_mut().add(
        Node {
            kind: NODE_EXPRESSION_STATEMENT,
            span: sp,
            as_data: NodeAs { single: SingleData { value: val, semi: semi } },
        },
    );
}

fn soa_mk_block(p: &mut loader::Package, m: ModuleId, stmts: &Vector<NodeId>, sp: tok::Span) NodeId {
    let ast = p.modules[m as usize].ast.get_mut();
    let sl = commit_vec(ast, stmts);
    return ast.add(Node { kind: NODE_BLOCK, span: sp, as_data: NodeAs { block: BlockData { statements: sl } } });
}

fn soa_mk_range(p: &mut loader::Package, m: ModuleId, start: NodeId, end: NodeId, sp: tok::Span) NodeId {
    return p.modules[m as usize].ast.get_mut().add(
        Node {
            kind: NODE_RANGE,
            span: sp,
            as_data: NodeAs { pattern_range: PatternRangeData { start: start, end: end, inclusive: false } },
        },
    );
}

fn soa_mk_for(
    p: &mut loader::Package,
    m: ModuleId,
    var_name: str,
    iter: NodeId,
    body: NodeId,
    label: tok::Span,
    sp: tok::Span,
) NodeId {
    let bn = mk_ident(p, m, var_name);
    let ast = p.modules[m as usize].ast.get_mut();
    let fn_id = ast.add_ext(
        NodeKind::NODE_FOR,
        sp,
        NodeExt { for_stmt: ForData { binding: bn, iterable: iter, body: body, label: label, consumes: false } },
    );
    ast.grow_sidetables();
    return fn_id;
}

fn soa_build_col_slice(
    p: &mut loader::Package,
    m: ModuleId,
    s_expr: NodeId,
    kind: u8,
    is_mut: bool,
    fname: str,
    sp: tok::Span,
) NodeId {
    let pure = soa_is_pure_place(p.modules[m as usize].ast.get_ref(), s_expr);
    if pure {
        let p_ptr = p as *mut loader::Package;
        let mut cloner = GenCloner::new(p_ptr, m, m);
        let s2 = cloner.clone_node(s_expr);
        p.modules[m as usize].ast.get_mut().grow_sidetables();
        let cols_n = soa_mk_member(p, m, s_expr, "cols", sp);
        let col_f = soa_mk_member(p, m, cols_n, fname, sp);
        let arg0 = soa_mk_addr(p, m, col_f, is_mut && kind != loader::SOA_SLICE, sp);
        let arg1 = soa_mk_member(p, m, s2, "len", sp);
        let hname = if kind == loader::SOA_SLICE {
            "_soa_const_col_slice"
        } else if is_mut {
            "_soa_col_slice_mut"
        } else {
            "_soa_col_slice"
        };
        let mut args = Vector::<NodeId>::with_capacity(2);
        args.push(arg0);
        args.push(arg1);
        return soa_mk_helper_call(p, m, hname, &args, sp);
    }
    let s_ty = p.modules[m as usize].ast.get_ref().type_of(s_expr);
    let is_ref = s_ty != TYPE_NONE && tt_get(p, s_ty).kind == TypeKind::TYPE_REFERENCE;
    if !is_ref && (kind == loader::SOA_SLICE || kind == loader::SOA_SLICE_MUT) {
        let s_val = if is_mut && kind == loader::SOA_SLICE_MUT && p.modules[m as usize].ast.get_ref().at_const(
            p.modules[m as usize].ast.get_ref().peel(s_expr, false),
        ).kind == NodeKind::NODE_INDEX {
            soa_mk_addr(p, m, s_expr, true, sp)
        } else {
            s_expr
        };
        let s_let = soa_mk_let(p, m, "__soa_s", s_val, false, sp);
        let s_def = DefId { module: m, node: s_let };
        let r1 = soa_mk_ref_ident(p, m, "__soa_s", s_def);
        let c1 = soa_mk_member(p, m, r1, "cols", sp);
        let f1 = soa_mk_member(p, m, c1, fname, sp);
        let p_let = soa_mk_let(p, m, "__soa_p", f1, false, sp);
        let r2 = soa_mk_ref_ident(p, m, "__soa_s", s_def);
        let l1 = soa_mk_member(p, m, r2, "len", sp);
        let l_let = soa_mk_let(p, m, "__soa_l", l1, false, sp);
        let hname = if kind == loader::SOA_SLICE {
            "_soa_slice_col"
        } else if is_mut {
            "_soa_slice_col_mut"
        } else {
            "_soa_slice_mut_col"
        };
        let mut args = Vector::<NodeId>::with_capacity(3);
        args.push(soa_mk_ref_ident(p, m, "__soa_s", s_def));
        args.push(soa_mk_ref_ident(p, m, "__soa_p", DefId { module: m, node: p_let }));
        args.push(soa_mk_ref_ident(p, m, "__soa_l", DefId { module: m, node: l_let }));
        let call = soa_mk_helper_call(p, m, hname, &args, sp);
        let mut stmts = Vector::<NodeId>::with_capacity(4);
        stmts.push(s_let);
        stmts.push(p_let);
        stmts.push(l_let);
        stmts.push(soa_mk_expr_stmt(p, m, call, false, sp));
        return soa_mk_block(p, m, &stmts, sp);
    }
    let s_let = soa_mk_let(p, m, "__soa_s", s_expr, !is_ref && is_mut, sp);
    let s_def = DefId { module: m, node: s_let };
    let r1 = soa_mk_ref_ident(p, m, "__soa_s", s_def);
    let b1 = if is_ref {
        soa_mk_deref(p, m, r1, sp)
    } else {
        r1
    };
    let c1 = soa_mk_member(p, m, b1, "cols", sp);
    let f1 = soa_mk_member(p, m, c1, fname, sp);
    let arg0 = soa_mk_addr(p, m, f1, is_mut && kind != loader::SOA_SLICE, sp);
    let r2 = soa_mk_ref_ident(p, m, "__soa_s", s_def);
    let b2 = if is_ref {
        soa_mk_deref(p, m, r2, sp)
    } else {
        r2
    };
    let arg1 = soa_mk_member(p, m, b2, "len", sp);
    let hname = if kind == loader::SOA_SLICE {
        "_soa_const_col_slice"
    } else if is_mut {
        "_soa_col_slice_mut"
    } else {
        "_soa_col_slice"
    };
    let mut args = Vector::<NodeId>::with_capacity(2);
    args.push(arg0);
    args.push(arg1);
    let call = soa_mk_helper_call(p, m, hname, &args, sp);
    let mut stmts = Vector::<NodeId>::with_capacity(2);
    stmts.push(s_let);
    stmts.push(soa_mk_expr_stmt(p, m, call, false, sp));
    return soa_mk_block(p, m, &stmts, sp);
}

// Result of scanning an SoA `for` loop body to choose lowering mode: hoisted flat columns
// (`!uses_whole`), AoSoA tiled lanes, or whole-element `.get()`/`.set()` fallback.
struct SoaForScan {
    fields: Vector<String>, // Distinct element fields accessed on the loop variable
    uses_whole: bool, // True when the loop variable is used as a whole value or method receiver
    breaks_this: bool, // True if any `break` targets this `for` loop (needs AoSoA break flag)
    continues_this: bool, // True if any labeled `continue` targets this `for` loop
}

const fn soa_label_eq(src: str, a: tok::Span, b: tok::Span) bool {
    if a.end <= a.start || b.end <= b.start {
        return false;
    }
    return src.slice(a.start as usize, a.end as usize) == src.slice(b.start as usize, b.end as usize);
}

fn soa_push_unique_field(fs: &mut Vector<String>, name: str) {
    for i in 0..fs.len() {
        if fs.at(i).as_str() == name {
            return;
        }
    }
    fs.push(String::from(name));
}

// Walk an SoA `for` loop body (`nid`) to collect direct field projections on `for_node`, detect
// whole-element uses (`uses_whole`), and track `break`/`continue` targeting this loop (`loop_depth == 0`
// or matching `for_label`).
fn soa_scan_for_node(
    p: &loader::Package,
    m: ModuleId,
    nid: NodeId,
    for_node: NodeId,
    for_label: tok::Span,
    is_tup: bool,
    loop_depth: u32,
    out: &mut SoaForScan,
) {
    if nid == NODE_NONE {
        return;
    }
    let ast = p.modules[m as usize].ast.get_ref();
    if !ast.valid(nid) {
        return;
    }
    let nd = *ast.at_const(nid);
    let src = p.modules[m as usize].source.as_str();
    switch nd.kind {
        NODE_IDENTIFIER => {
            let d = ast.resolution_def(nid);
            if d.module == m && d.node == for_node {
                out.uses_whole = true;
            }
        },
        NODE_MEMBER => {
            let md = nd.as_member();
            if !md.path && md.targs.len == 0 {
                let obj = ast.peel(md.object, false);
                let od = ast.resolution_def(obj);
                if ast.at_const(obj).kind == NodeKind::NODE_IDENTIFIER && od.module == m && od.node == for_node {
                    let rd = ast.resolution_def(md.member);
                    if !soa_is_fn_def(p, rd) {
                        let fnm = soa_field_name(p, m, md.member, is_tup);
                        soa_push_unique_field(&mut out.fields, &fnm);
                        return;
                    }
                    out.uses_whole = true;
                    return;
                }
            }
            if !md.path {
                soa_scan_for_node(p, m, md.object, for_node, for_label, is_tup, loop_depth, out);
            }
        },
        NODE_BREAK => {
            let fl = nd.as_data.flow;
            if fl.label.end > fl.label.start {
                if soa_label_eq(src, fl.label, for_label) {
                    out.breaks_this = true;
                }
            } else if loop_depth == 0 {
                out.breaks_this = true;
            }
            soa_scan_for_node(p, m, fl.value, for_node, for_label, is_tup, loop_depth, out);
        },
        NODE_CONTINUE => {
            let fl = nd.as_data.flow;
            if fl.label.end > fl.label.start {
                if soa_label_eq(src, fl.label, for_label) {
                    out.continues_this = true;
                }
            } else if loop_depth == 0 {
                out.continues_this = true;
            }
        },
        NODE_BLOCK => {
            let st = nd.as_data.block.statements;
            for i in 0..st.len {
                soa_scan_for_node(p, m, ast.list(st)[i as usize], for_node, for_label, is_tup, loop_depth, out);
            }
        },
        NODE_LET => {
            soa_scan_for_node(p, m, nd.as_data.let_stmt.value, for_node, for_label, is_tup, loop_depth, out);
        },
        NODE_EXPRESSION_STATEMENT | NODE_RETURN | NODE_DEFER => {
            soa_scan_for_node(p, m, nd.as_data.single.value, for_node, for_label, is_tup, loop_depth, out);
        },
        NODE_UNARY => {
            soa_scan_for_node(p, m, nd.as_data.unary.operand, for_node, for_label, is_tup, loop_depth, out);
        },
        NODE_BINARY | NODE_ASSIGNMENT => {
            soa_scan_for_node(p, m, nd.as_data.binary.left, for_node, for_label, is_tup, loop_depth, out);
            soa_scan_for_node(p, m, nd.as_data.binary.right, for_node, for_label, is_tup, loop_depth, out);
        },
        NODE_CALL => {
            soa_scan_for_node(p, m, nd.as_data.call.callee, for_node, for_label, is_tup, loop_depth, out);
            let al = nd.as_data.call.args;
            for i in 0..al.len {
                soa_scan_for_node(p, m, ast.list(al)[i as usize], for_node, for_label, is_tup, loop_depth, out);
            }
        },
        NODE_INDEX => {
            soa_scan_for_node(p, m, nd.as_data.index.object, for_node, for_label, is_tup, loop_depth, out);
            soa_scan_for_node(p, m, nd.as_data.index.index, for_node, for_label, is_tup, loop_depth, out);
        },
        NODE_CAST => {
            soa_scan_for_node(p, m, nd.as_data.cast.expression, for_node, for_label, is_tup, loop_depth, out);
        },
        NODE_IF => {
            soa_scan_for_node(p, m, nd.as_data.if_stmt.condition, for_node, for_label, is_tup, loop_depth, out);
            soa_scan_for_node(p, m, nd.as_data.if_stmt.then_branch, for_node, for_label, is_tup, loop_depth, out);
            soa_scan_for_node(p, m, nd.as_data.if_stmt.else_branch, for_node, for_label, is_tup, loop_depth, out);
        },
        NODE_WHILE => {
            soa_scan_for_node(p, m, nd.as_data.while_stmt.condition, for_node, for_label, is_tup, loop_depth, out);
            soa_scan_for_node(p, m, nd.as_data.while_stmt.body, for_node, for_label, is_tup, loop_depth + 1, out);
        },
        NODE_FOR | NODE_INLINE_FOR | NODE_PARALLEL_FOR => {
            let fd = ast.ext_for(nid);
            soa_scan_for_node(p, m, fd.iterable, for_node, for_label, is_tup, loop_depth, out);
            soa_scan_for_node(p, m, fd.body, for_node, for_label, is_tup, loop_depth + 1, out);
        },
        NODE_MATCH => {
            soa_scan_for_node(p, m, nd.as_data.match_expr.value, for_node, for_label, is_tup, loop_depth, out);
            let arms = nd.as_data.match_expr.arms;
            for i in 0..arms.len {
                let arm = ast.list(arms)[i as usize];
                let ad = ast.at_const(arm).as_data.match_arm;
                soa_scan_for_node(p, m, ad.guard, for_node, for_label, is_tup, loop_depth, out);
                soa_scan_for_node(p, m, ad.body, for_node, for_label, is_tup, loop_depth, out);
            }
        },
        NODE_ARRAY_LITERAL | NODE_TUPLE | NODE_INTERP => {
            let el = nd.as_data.array_literal.elements;
            for i in 0..el.len {
                soa_scan_for_node(p, m, ast.list(el)[i as usize], for_node, for_label, is_tup, loop_depth, out);
            }
        },
        NODE_STRUCT_INITIALIZER => {
            let fs = nd.as_data.struct_initializer.fields;
            for i in 0..fs.len {
                let fi = ast.list(fs)[i as usize];
                let fk = ast.at_const(fi).kind;
                if fk == NodeKind::NODE_FIELD_INITIALIZER {
                    soa_scan_for_node(
                        p,
                        m,
                        ast.at_const(fi).as_data.field_initializer.value,
                        for_node,
                        for_label,
                        is_tup,
                        loop_depth,
                        out,
                    );
                } else {
                    soa_scan_for_node(p, m, fi, for_node, for_label, is_tup, loop_depth, out);
                }
            }
        },
        NODE_RANGE => {
            soa_scan_for_node(p, m, nd.as_data.pattern_range.start, for_node, for_label, is_tup, loop_depth, out);
            soa_scan_for_node(p, m, nd.as_data.pattern_range.end, for_node, for_label, is_tup, loop_depth, out);
        },
        NODE_CLOSURE => {
            soa_scan_for_node(p, m, ast.ext(nid).closure.body, for_node, for_label, is_tup, loop_depth + 1, out);
        },
        NODE_GENERIC_SPECIALIZATION => {
            soa_scan_for_node(p, m, nd.as_data.specialization.expression, for_node, for_label, is_tup, loop_depth, out);
        },
        NODE_LAUNCH => {
            soa_scan_for_node(p, m, nd.as_data.single.value, for_node, for_label, is_tup, loop_depth + 1, out);
        },
        _ => {},
    }
}

// Rewriting state for transforming an SoA `for` loop body in place (`soa_rewrite_body`).
// `mode`: 0 = hoisted flat column slices, 1 = AoSoA tile-lane indexing, 2 = whole-element `.get`/`.set`.
struct SoaBodyRewriter {
    m: ModuleId,
    for_node: NodeId,
    for_label: tok::Span,
    is_tup: bool,
    mode: u8, // 0: hoisted flat columns, 1: AoSoA tile lane, 2: whole-element fallback
    kind: u8,
    is_mut: bool,
    w_ty: TypeId,
    idx_for: NodeId, // Synthetic index `for __soa_i in 0..len` binding
    soa_let: NodeId, // Hoisted `__soa` receiver local
    tile_let: NodeId, // Current AoSoA `__tile` local (`NODE_NONE` outside mode 1)
    col_names: Vector<String>, // Hoisted field names (mode 0)
    col_lets: Vector<NodeId>, // Parallel hoisted column slice locals (mode 0)
    rewrite_ctrl: bool, // True in AoSoA full-tile inner loop when `break`/`continue` must bridge tiles
    broke_let: NodeId, // `__soa_broke` guard skipping the AoSoA remainder tail after `break`
    outer_label: tok::Span,
}

// Rewrite all references to `rw.for_node` inside `nid` according to `rw.mode`.
// Rewrites field projections (`e.f`) into column/tile indexing, whole-element assignments/reads
// into `.set()`/`.get()`, and AoSoA `break`/`continue` to coordinate the full-tile and tail loops.
fn soa_rewrite_body(p: &mut loader::Package, rw: &SoaBodyRewriter, nid: NodeId, loop_depth: u32) {
    if nid == NODE_NONE {
        return;
    }
    let m = rw.m;
    if !p.modules[m as usize].ast.get_ref().valid(nid) {
        return;
    }
    let nd = *p.modules[m as usize].ast.get_ref().at_const(nid);
    let sp = nd.span;
    switch nd.kind {
        NODE_ASSIGNMENT => {
            let bd = nd.as_binary();
            if rw.mode == 2 && bd.op == tt::TokenType::Equal {
                let lhs = p.modules[m as usize].ast.get_ref().peel(bd.left, false);
                let ld = p.modules[m as usize].ast.get_ref().resolution_def(lhs);
                if p.modules[m as usize].ast.get_ref().at_const(lhs).kind == NodeKind::NODE_IDENTIFIER && ld.module == m && ld.node == rw.for_node {
                    soa_rewrite_body(p, rw, bd.right, loop_depth);
                    let sref = soa_mk_ref_ident(p, m, "__soa", DefId { module: m, node: rw.soa_let });
                    let iref = soa_mk_ref_ident(p, m, "__soa_i", DefId { module: m, node: rw.idx_for });
                    let mut args = Vector::<NodeId>::with_capacity(2);
                    args.push(iref);
                    args.push(bd.right);
                    let callee = soa_mk_member(p, m, sref, "set", sp);
                    let ast = p.modules[m as usize].ast.get_mut();
                    let al = commit_vec(ast, &args);
                    *ast.at(nid) = Node {
                        kind: NODE_CALL,
                        span: sp,
                        as_data: NodeAs { call: CallData { callee: callee, args: al } },
                    };
                    return;
                }
            }
            soa_rewrite_body(p, rw, bd.left, loop_depth);
            soa_rewrite_body(p, rw, bd.right, loop_depth);
        },
        NODE_MEMBER => {
            let md = nd.as_member();
            if !md.path && md.targs.len == 0 {
                let obj = p.modules[m as usize].ast.get_ref().peel(md.object, false);
                let od = p.modules[m as usize].ast.get_ref().resolution_def(obj);
                if p.modules[m as usize].ast.get_ref().at_const(obj).kind == NodeKind::NODE_IDENTIFIER && od.module == m && od.node == rw.for_node {
                    let rd = p.modules[m as usize].ast.get_ref().resolution_def(md.member);
                    if !soa_is_fn_def(p, rd) {
                        let fnm = soa_field_name(p, m, md.member, rw.is_tup);
                        let iref = soa_mk_ref_ident(p, m, "__soa_i", DefId { module: m, node: rw.idx_for });
                        if rw.mode == 0 {
                            let mut clet = NODE_NONE;
                            for ci in 0..rw.col_names.len() {
                                if rw.col_names.at(ci).as_str() == fnm.as_str() {
                                    clet = rw.col_lets[ci];
                                    break;
                                }
                            }
                            let cref = soa_mk_ref_ident(p, m, "__col", DefId { module: m, node: clet });
                            *p.modules[m as usize].ast.get_mut().at(nid) = Node {
                                kind: NODE_INDEX,
                                span: sp,
                                as_data: NodeAs { index: IndexData { object: cref, index: iref } },
                            };
                            return;
                        } else if rw.mode == 1 {
                            let tref = soa_mk_ref_ident(p, m, "__tile", DefId { module: m, node: rw.tile_let });
                            let tf = soa_mk_member(p, m, tref, &fnm, sp);
                            *p.modules[m as usize].ast.get_mut().at(nid) = Node {
                                kind: NODE_INDEX,
                                span: sp,
                                as_data: NodeAs { index: IndexData { object: tf, index: iref } },
                            };
                            return;
                        } else {
                            let sref = soa_mk_ref_ident(p, m, "__soa", DefId { module: m, node: rw.soa_let });
                            if rw.kind == loader::SOA_ARRAY {
                                let sf = soa_mk_member(p, m, sref, &fnm, sp);
                                *p.modules[m as usize].ast.get_mut().at(nid) = Node {
                                    kind: NODE_INDEX,
                                    span: sp,
                                    as_data: NodeAs { index: IndexData { object: sf, index: iref } },
                                };
                                return;
                            }
                            if rw.kind == loader::SOA_AOSOA {
                                let w_expr1 = soa_mk_const_expr(p, m, rw.w_ty);
                                let w_expr2 = soa_mk_const_expr(p, m, rw.w_ty);
                                let one = soa_mk_usize_lit(p, m, 1);
                                let mask = soa_mk_bin(p, m, tt::TokenType::Minus, w_expr2, one, sp);
                                let iref2 = soa_mk_ref_ident(p, m, "__soa_i", DefId { module: m, node: rw.idx_for });
                                let tidx = soa_mk_bin(p, m, tt::TokenType::Slash, iref, w_expr1, sp);
                                let lidx = soa_mk_bin(p, m, tt::TokenType::Ampersand, iref2, mask, sp);
                                let tiles_f = soa_mk_member(p, m, sref, "tiles", sp);
                                let tiles_a = soa_mk_addr(p, m, tiles_f, rw.is_mut, sp);
                                let mut targs = Vector::<NodeId>::with_capacity(2);
                                targs.push(tiles_a);
                                targs.push(tidx);
                                let th = pick(rw.is_mut, "_aosoa_tile_mut", "_aosoa_tile_ref");
                                let tcall = soa_mk_helper_call(p, m, th, &targs, sp);
                                let tf = soa_mk_member(p, m, tcall, &fnm, sp);
                                *p.modules[m as usize].ast.get_mut().at(nid) = Node {
                                    kind: NODE_INDEX,
                                    span: sp,
                                    as_data: NodeAs { index: IndexData { object: tf, index: lidx } },
                                };
                                return;
                            }
                            let cslice = soa_build_col_slice(p, m, sref, rw.kind, rw.is_mut, &fnm, sp);
                            *p.modules[m as usize].ast.get_mut().at(nid) = Node {
                                kind: NODE_INDEX,
                                span: sp,
                                as_data: NodeAs { index: IndexData { object: cslice, index: iref } },
                            };
                            return;
                        }
                    }
                }
            }
            if !md.path {
                soa_rewrite_body(p, rw, md.object, loop_depth);
            }
        },
        NODE_IDENTIFIER => {
            if rw.mode == 2 {
                let d = p.modules[m as usize].ast.get_ref().resolution_def(nid);
                if d.module == m && d.node == rw.for_node {
                    let sref = soa_mk_ref_ident(p, m, "__soa", DefId { module: m, node: rw.soa_let });
                    let iref = soa_mk_ref_ident(p, m, "__soa_i", DefId { module: m, node: rw.idx_for });
                    let mut args = Vector::<NodeId>::with_capacity(1);
                    args.push(iref);
                    let callee = soa_mk_member(p, m, sref, "get", sp);
                    let ast = p.modules[m as usize].ast.get_mut();
                    let al = commit_vec(ast, &args);
                    *ast.at(nid) = Node {
                        kind: NODE_CALL,
                        span: sp,
                        as_data: NodeAs { call: CallData { callee: callee, args: al } },
                    };
                }
            }
        },
        NODE_BREAK => {
            let fl = nd.as_data.flow;
            soa_rewrite_body(p, rw, fl.value, loop_depth);
            if rw.rewrite_ctrl {
                let src = p.modules[m as usize].source.as_str();
                let hits = if fl.label.end > fl.label.start {
                    soa_label_eq(src, fl.label, rw.for_label)
                } else {
                    loop_depth == 0
                };
                if hits {
                    let bref = soa_mk_ref_ident(p, m, "__soa_broke", DefId { module: m, node: rw.broke_let });
                    let tlit = mk_bool_lit(p, m, true);
                    let set_b = p.modules[m as usize].ast.get_mut().add(
                        Node {
                            kind: NODE_ASSIGNMENT,
                            span: sp,
                            as_data: NodeAs { binary: BinaryData { op: tt::TokenType::Equal, left: bref, right: tlit } },
                        },
                    );
                    let set_st = soa_mk_expr_stmt(p, m, set_b, true, sp);
                    let brk = p.modules[m as usize].ast.get_mut().add(
                        Node {
                            kind: NODE_BREAK,
                            span: sp,
                            as_data: NodeAs { flow: FlowData { value: fl.value, label: rw.outer_label } },
                        },
                    );
                    let mut stmts = Vector::<NodeId>::with_capacity(2);
                    stmts.push(set_st);
                    stmts.push(brk);
                    let ast = p.modules[m as usize].ast.get_mut();
                    let sl = commit_vec(ast, &stmts);
                    *ast.at(nid) = Node {
                        kind: NODE_BLOCK,
                        span: sp,
                        as_data: NodeAs { block: BlockData { statements: sl } },
                    };
                }
            }
        },
        NODE_CONTINUE => {
            let fl = nd.as_data.flow;
            if rw.rewrite_ctrl && fl.label.end > fl.label.start {
                let src = p.modules[m as usize].source.as_str();
                if soa_label_eq(src, fl.label, rw.for_label) {
                    // Labeled `continue` to the outer AoSoA loop advances the lane inside the full-tile inner loop.
                    p.modules[m as usize].ast.get_mut().at(nid).as_data.flow.label = tok::Span::empty();
                }
            }
        },
        NODE_BLOCK => {
            let st = nd.as_data.block.statements;
            let mut ids = Vector::<NodeId>::with_capacity(st.len as usize);
            for i in 0..st.len {
                ids.push(p.modules[m as usize].ast.get_ref().list(st)[i as usize]);
            }
            for i in 0..ids.len() {
                soa_rewrite_body(p, rw, ids[i], loop_depth);
            }
        },
        NODE_LET => {
            soa_rewrite_body(p, rw, nd.as_data.let_stmt.value, loop_depth);
        },
        NODE_EXPRESSION_STATEMENT | NODE_RETURN | NODE_DEFER => {
            soa_rewrite_body(p, rw, nd.as_data.single.value, loop_depth);
        },
        NODE_UNARY => {
            soa_rewrite_body(p, rw, nd.as_data.unary.operand, loop_depth);
        },
        NODE_BINARY => {
            soa_rewrite_body(p, rw, nd.as_data.binary.left, loop_depth);
            soa_rewrite_body(p, rw, nd.as_data.binary.right, loop_depth);
        },
        NODE_CALL => {
            soa_rewrite_body(p, rw, nd.as_data.call.callee, loop_depth);
            let al = nd.as_data.call.args;
            let mut ids = Vector::<NodeId>::with_capacity(al.len as usize);
            for i in 0..al.len {
                ids.push(p.modules[m as usize].ast.get_ref().list(al)[i as usize]);
            }
            for i in 0..ids.len() {
                soa_rewrite_body(p, rw, ids[i], loop_depth);
            }
        },
        NODE_INDEX => {
            soa_rewrite_body(p, rw, nd.as_data.index.object, loop_depth);
            soa_rewrite_body(p, rw, nd.as_data.index.index, loop_depth);
        },
        NODE_CAST => {
            soa_rewrite_body(p, rw, nd.as_data.cast.expression, loop_depth);
        },
        NODE_IF => {
            soa_rewrite_body(p, rw, nd.as_data.if_stmt.condition, loop_depth);
            soa_rewrite_body(p, rw, nd.as_data.if_stmt.then_branch, loop_depth);
            soa_rewrite_body(p, rw, nd.as_data.if_stmt.else_branch, loop_depth);
        },
        NODE_WHILE => {
            soa_rewrite_body(p, rw, nd.as_data.while_stmt.condition, loop_depth);
            soa_rewrite_body(p, rw, nd.as_data.while_stmt.body, loop_depth + 1);
        },
        NODE_FOR | NODE_INLINE_FOR | NODE_PARALLEL_FOR => {
            let fd = p.modules[m as usize].ast.get_ref().ext_for(nid);
            soa_rewrite_body(p, rw, fd.iterable, loop_depth);
            soa_rewrite_body(p, rw, fd.body, loop_depth + 1);
        },
        NODE_MATCH => {
            soa_rewrite_body(p, rw, nd.as_data.match_expr.value, loop_depth);
            let arms = nd.as_data.match_expr.arms;
            let mut ids = Vector::<NodeId>::with_capacity(arms.len as usize);
            for i in 0..arms.len {
                ids.push(p.modules[m as usize].ast.get_ref().list(arms)[i as usize]);
            }
            for i in 0..ids.len() {
                let ad = p.modules[m as usize].ast.get_ref().at_const(ids[i]).as_data.match_arm;
                soa_rewrite_body(p, rw, ad.guard, loop_depth);
                soa_rewrite_body(p, rw, ad.body, loop_depth);
            }
        },
        NODE_ARRAY_LITERAL | NODE_TUPLE | NODE_INTERP => {
            let el = nd.as_data.array_literal.elements;
            let mut ids = Vector::<NodeId>::with_capacity(el.len as usize);
            for i in 0..el.len {
                ids.push(p.modules[m as usize].ast.get_ref().list(el)[i as usize]);
            }
            for i in 0..ids.len() {
                soa_rewrite_body(p, rw, ids[i], loop_depth);
            }
        },
        NODE_STRUCT_INITIALIZER => {
            let fs = nd.as_data.struct_initializer.fields;
            let mut ids = Vector::<NodeId>::with_capacity(fs.len as usize);
            for i in 0..fs.len {
                ids.push(p.modules[m as usize].ast.get_ref().list(fs)[i as usize]);
            }
            for i in 0..ids.len() {
                let fk = p.modules[m as usize].ast.get_ref().at_const(ids[i]).kind;
                if fk == NodeKind::NODE_FIELD_INITIALIZER {
                    let fv = p.modules[m as usize].ast.get_ref().at_const(ids[i]).as_data.field_initializer.value;
                    soa_rewrite_body(p, rw, fv, loop_depth);
                } else {
                    soa_rewrite_body(p, rw, ids[i], loop_depth);
                }
            }
        },
        NODE_RANGE => {
            soa_rewrite_body(p, rw, nd.as_data.pattern_range.start, loop_depth);
            soa_rewrite_body(p, rw, nd.as_data.pattern_range.end, loop_depth);
        },
        NODE_CLOSURE => {
            let cb = p.modules[m as usize].ast.get_ref().ext(nid).closure.body;
            soa_rewrite_body(p, rw, cb, loop_depth + 1);
        },
        NODE_GENERIC_SPECIALIZATION => {
            soa_rewrite_body(p, rw, nd.as_data.specialization.expression, loop_depth);
        },
        NODE_LAUNCH => {
            soa_rewrite_body(p, rw, nd.as_data.single.value, loop_depth + 1);
        },
        _ => {},
    }
}

fn soa_span_len(ast: &Ast, nid: NodeId) u32 {
    let sp = ast.at_const(nid).span;
    return if sp.end >= sp.start {
        sp.end - sp.start
    } else {
        0
    };
}

// Desugar one `for` loop over an SoA/AoSoA container (`sf`) in place into a `NODE_BLOCK`.
// Selects among three lowerings based on `SoaForScan`: (1) AoSoA tiled full-tile + remainder-tail
// loops with `W`-wide lane indexing, (2) hoisted flat column slices for scalar SoA containers, or
// (3) whole-element `.get(i)`/`.set(i, v)` fallback when patterns or whole-element uses occur.
fn soa_desugar_for_one(p: &mut loader::Package, m: ModuleId, sf: SoaForLoop, label_seq: &mut u32) {
    let for_node = sf.node;
    let fd = p.modules[m as usize].ast.get_ref().ext_for(for_node);
    let sp = p.modules[m as usize].ast.get_ref().at_const(for_node).span;
    let saved_sink = p.modules[m as usize].ast.get_ref().sink_body;
    p.modules[m as usize].ast.get_mut().sink_body = Ast::in_body(for_node);
    let is_tup = soa_is_tuple_struct(p, sf.elem_ty);
    let bind_is_ident = p.modules[m as usize].ast.get_ref().at_const(fd.binding).kind == NodeKind::NODE_IDENTIFIER;

    // Scan loop body for accessed fields, whole-element uses, and `break`/`continue` targets.
    let mut scan = SoaForScan {
        fields: Vector::<String>::new(),
        uses_whole: !bind_is_ident,
        breaks_this: false,
        continues_this: false,
    };
    if bind_is_ident {
        soa_scan_for_node(p, m, fd.body, for_node, fd.label, is_tup, 0, &mut scan);
    }

    let iter_pure = soa_is_pure_place(p.modules[m as usize].ast.get_ref(), fd.iterable);
    let need_borrow = !sf.by_ref && (sf.kind == loader::SOA_DYN || sf.kind == loader::SOA_ARRAY || sf.kind == loader::SOA_AOSOA) && iter_pure;
    let soa_init = if need_borrow {
        soa_mk_addr(p, m, fd.iterable, false, sp)
    } else {
        fd.iterable
    };
    let soa_mut_local = !sf.by_ref && sf.kind == loader::SOA_SLICE_MUT;
    let soa_let = soa_mk_let(p, m, "__soa", soa_init, soa_mut_local, sp);
    let soa_def = DefId { module: m, node: soa_let };

    let w_is_const = sf.w_ty != TYPE_NONE && tt_get(p, sf.w_ty).kind == TypeKind::TYPE_CONST;
    let mut top_stmts = Vector::<NodeId>::new();
    top_stmts.push(soa_let);

    // Branch 1: AoSoA tiled lowering (outer full tiles `0..len/W` + guarded remainder `0..len%W`).
    if sf.kind == loader::SOA_AOSOA && !scan.uses_whole && w_is_const {
        let w_val = tt_get(p, sf.w_ty).as_data.value;
        let len_e = soa_mk_member(p, m, soa_mk_ref_ident(p, m, "__soa", soa_def), "len", sp);
        let len_let = soa_mk_let(p, m, "__soa_len", len_e, false, sp);
        let len_def = DefId { module: m, node: len_let };
        let full_e = soa_mk_bin(
            p,
            m,
            tt::TokenType::Slash,
            soa_mk_ref_ident(p, m, "__soa_len", len_def),
            soa_mk_usize_lit(p, m, w_val),
            sp,
        );
        let full_let = soa_mk_let(p, m, "__soa_full", full_e, false, sp);
        let full_def = DefId { module: m, node: full_let };
        let rem_e = soa_mk_bin(
            p,
            m,
            tt::TokenType::Ampersand,
            soa_mk_ref_ident(p, m, "__soa_len", len_def),
            soa_mk_usize_lit(p, m, w_val - 1),
            sp,
        );
        let rem_let = soa_mk_let(p, m, "__soa_rem", rem_e, false, sp);
        let rem_def = DefId { module: m, node: rem_let };
        top_stmts.push(len_let);
        top_stmts.push(full_let);
        top_stmts.push(rem_let);

        let body_tail = {
            let p_ptr = p as *mut loader::Package;
            let mut cloner = GenCloner::new(p_ptr, m, m);
            let bt = cloner.clone_node(fd.body);
            p.modules[m as usize].ast.get_mut().grow_sidetables();
            bt
        };

        let mut broke_let = NODE_NONE;
        let mut outer_label = fd.label;
        if scan.breaks_this {
            broke_let = soa_mk_let(p, m, "__soa_broke", mk_bool_lit(p, m, false), true, sp);
            top_stmts.push(broke_let);
            if outer_label.end <= outer_label.start {
                *label_seq += 1;
                let lname = format("'__soa_t_{}", *label_seq);
                outer_label = append_src(p, m, &lname);
            }
        }

        let outer_rng = soa_mk_range(
            p,
            m,
            soa_mk_usize_lit(p, m, 0),
            soa_mk_ref_ident(p, m, "__soa_full", full_def),
            sp,
        );
        let empty_v = Vector::<NodeId>::new();
        let outer_body_placeholder = soa_mk_block(p, m, &empty_v, sp);
        let outer_for = soa_mk_for(p, m, "__soa_t", outer_rng, outer_body_placeholder, outer_label, sp);
        let t_def = DefId { module: m, node: outer_for };

        let tiles_f = soa_mk_member(p, m, soa_mk_ref_ident(p, m, "__soa", soa_def), "tiles", sp);
        let mut targs = Vector::<NodeId>::with_capacity(2);
        targs.push(soa_mk_addr(p, m, tiles_f, sf.is_mut, sp));
        targs.push(soa_mk_ref_ident(p, m, "__soa_t", t_def));
        let th = pick(sf.is_mut, "_aosoa_tile_mut", "_aosoa_tile_ref");
        let tile_let = soa_mk_let(p, m, "__tile", soa_mk_helper_call(p, m, th, &targs, sp), false, sp);

        let inner_rng = soa_mk_range(p, m, soa_mk_usize_lit(p, m, 0), soa_mk_usize_lit(p, m, w_val), sp);
        let inner_for = soa_mk_for(p, m, "__soa_i", inner_rng, fd.body, tok::Span::empty(), sp);
        let rw_full = SoaBodyRewriter {
            m: m,
            for_node: for_node,
            for_label: fd.label,
            is_tup: is_tup,
            mode: 1,
            kind: sf.kind,
            is_mut: sf.is_mut,
            w_ty: sf.w_ty,
            idx_for: inner_for,
            soa_let: soa_let,
            tile_let: tile_let,
            col_names: Vector::<String>::new(),
            col_lets: Vector::<NodeId>::new(),
            rewrite_ctrl: scan.breaks_this || scan.continues_this,
            broke_let: broke_let,
            outer_label: outer_label,
        };
        soa_rewrite_body(p, &rw_full, fd.body, 0);

        let mut ob_stmts = Vector::<NodeId>::with_capacity(2);
        ob_stmts.push(tile_let);
        ob_stmts.push(inner_for);
        let ob_list = commit_vec(p.modules[m as usize].ast.get_mut(), &ob_stmts);
        p.modules[m as usize].ast.get_mut().at(outer_body_placeholder).as_data.block.statements = ob_list;
        top_stmts.push(outer_for);

        let rem_nz = soa_mk_bin(
            p,
            m,
            tt::TokenType::BangEqual,
            soa_mk_ref_ident(p, m, "__soa_rem", rem_def),
            soa_mk_usize_lit(p, m, 0),
            sp,
        );
        let rem_lt = soa_mk_bin(
            p,
            m,
            tt::TokenType::LessThan,
            soa_mk_ref_ident(p, m, "__soa_rem", rem_def),
            soa_mk_usize_lit(p, m, w_val),
            sp,
        );
        let mut cond = soa_mk_bin(p, m, tt::TokenType::AmpersandAmpersand, rem_nz, rem_lt, sp);
        if scan.breaks_this {
            let nb = p.modules[m as usize].ast.get_mut().add(
                Node {
                    kind: NODE_UNARY,
                    span: sp,
                    as_data: NodeAs {
                        unary: UnaryData {
                            op: tt::TokenType::Bang,
                            operand: soa_mk_ref_ident(p, m, "__soa_broke", DefId { module: m, node: broke_let }),
                            qualifier: TYPE_QUAL_NONE,
                        },
                    },
                },
            );
            cond = soa_mk_bin(p, m, tt::TokenType::AmpersandAmpersand, nb, cond, sp);
        }
        let tiles_f2 = soa_mk_member(p, m, soa_mk_ref_ident(p, m, "__soa", soa_def), "tiles", sp);
        let mut targs2 = Vector::<NodeId>::with_capacity(2);
        targs2.push(soa_mk_addr(p, m, tiles_f2, sf.is_mut, sp));
        targs2.push(soa_mk_ref_ident(p, m, "__soa_full", full_def));
        let tile_rem = soa_mk_let(p, m, "__tile", soa_mk_helper_call(p, m, th, &targs2, sp), false, sp);
        let tail_rng = soa_mk_range(p, m, soa_mk_usize_lit(p, m, 0), soa_mk_ref_ident(p, m, "__soa_rem", rem_def), sp);
        let tail_for = soa_mk_for(p, m, "__soa_i", tail_rng, body_tail, fd.label, sp);
        let rw_tail = SoaBodyRewriter {
            m: m,
            for_node: for_node,
            for_label: fd.label,
            is_tup: is_tup,
            mode: 1,
            kind: sf.kind,
            is_mut: sf.is_mut,
            w_ty: sf.w_ty,
            idx_for: tail_for,
            soa_let: soa_let,
            tile_let: tile_rem,
            col_names: Vector::<String>::new(),
            col_lets: Vector::<NodeId>::new(),
            rewrite_ctrl: false,
            broke_let: NODE_NONE,
            outer_label: tok::Span::empty(),
        };
        soa_rewrite_body(p, &rw_tail, body_tail, 0);
        let mut tb_stmts = Vector::<NodeId>::with_capacity(2);
        tb_stmts.push(tile_rem);
        tb_stmts.push(tail_for);
        let tail_blk = soa_mk_block(p, m, &tb_stmts, sp);
        let tail_if = p.modules[m as usize].ast.get_mut().add(
            Node {
                kind: NODE_IF,
                span: sp,
                as_data: NodeAs { if_stmt: IfData { condition: cond, then_branch: tail_blk, else_branch: NODE_NONE } },
            },
        );
        top_stmts.push(tail_if);
        // Branch 2: flat SoA lowering hoisting each accessed column slice outside the index loop.
    } else if !scan.uses_whole && sf.kind != loader::SOA_AOSOA {
        let len_e = if sf.kind == loader::SOA_ARRAY {
            soa_mk_const_expr(p, m, sf.w_ty)
        } else {
            soa_mk_member(p, m, soa_mk_ref_ident(p, m, "__soa", soa_def), "len", sp)
        };
        let len_let = soa_mk_let(p, m, "__soa_len", len_e, false, sp);
        let len_def = DefId { module: m, node: len_let };
        top_stmts.push(len_let);

        let mut col_lets = Vector::<NodeId>::with_capacity(scan.fields.len());
        for fi in 0..scan.fields.len() {
            let fnm = scan.fields.at(fi).as_str();
            let sref = soa_mk_ref_ident(p, m, "__soa", soa_def);
            let col_init = if sf.kind == loader::SOA_ARRAY {
                soa_mk_addr(p, m, soa_mk_member(p, m, sref, fnm, sp), sf.is_mut, sp)
            } else {
                let cols_n = soa_mk_member(p, m, sref, "cols", sp);
                let col_f = soa_mk_member(p, m, cols_n, fnm, sp);
                let a0 = soa_mk_addr(p, m, col_f, sf.is_mut && sf.kind != loader::SOA_SLICE, sp);
                let a1 = soa_mk_ref_ident(p, m, "__soa_len", len_def);
                let hname = if sf.kind == loader::SOA_SLICE {
                    "_soa_const_col_slice"
                } else if sf.is_mut {
                    "_soa_col_slice_mut"
                } else {
                    "_soa_col_slice"
                };
                let mut hargs = Vector::<NodeId>::with_capacity(2);
                hargs.push(a0);
                hargs.push(a1);
                soa_mk_helper_call(p, m, hname, &hargs, sp)
            };
            let cname = format("__col_{}", fnm);
            let clet = soa_mk_let(p, m, &cname, col_init, false, sp);
            top_stmts.push(clet);
            col_lets.push(clet);
        }
        let rng = soa_mk_range(p, m, soa_mk_usize_lit(p, m, 0), soa_mk_ref_ident(p, m, "__soa_len", len_def), sp);
        let idx_for = soa_mk_for(p, m, "__soa_i", rng, fd.body, fd.label, sp);
        let rw_flat = SoaBodyRewriter {
            m: m,
            for_node: for_node,
            for_label: fd.label,
            is_tup: is_tup,
            mode: 0,
            kind: sf.kind,
            is_mut: sf.is_mut,
            w_ty: sf.w_ty,
            idx_for: idx_for,
            soa_let: soa_let,
            tile_let: NODE_NONE,
            col_names: replace(&mut scan.fields, Vector::<String>::new()),
            col_lets: col_lets,
            rewrite_ctrl: false,
            broke_let: NODE_NONE,
            outer_label: tok::Span::empty(),
        };
        soa_rewrite_body(p, &rw_flat, fd.body, 0);
        top_stmts.push(idx_for);
        // Branch 3: whole-element fallback via `.len()`, `.get(i)`, and `.set(i, v)`.
    } else {
        let empty_args = Vector::<NodeId>::new();
        let len_e = soa_mk_method_call(p, m, soa_mk_ref_ident(p, m, "__soa", soa_def), "len", &empty_args, sp);
        let len_let = soa_mk_let(p, m, "__soa_len", len_e, false, sp);
        let len_def = DefId { module: m, node: len_let };
        top_stmts.push(len_let);
        let rng = soa_mk_range(p, m, soa_mk_usize_lit(p, m, 0), soa_mk_ref_ident(p, m, "__soa_len", len_def), sp);
        let idx_for = soa_mk_for(p, m, "__soa_i", rng, fd.body, fd.label, sp);
        if !bind_is_ident {
            let mut gargs = Vector::<NodeId>::with_capacity(1);
            gargs.push(soa_mk_ref_ident(p, m, "__soa_i", DefId { module: m, node: idx_for }));
            let gcall = soa_mk_method_call(p, m, soa_mk_ref_ident(p, m, "__soa", soa_def), "get", &gargs, sp);
            let bind_let = p.modules[m as usize].ast.get_mut().add(
                Node {
                    kind: NODE_LET,
                    span: sp,
                    as_data: NodeAs {
                        let_stmt: LetData { name: fd.binding, ty: NODE_NONE, value: gcall, is_mutable: false },
                    },
                },
            );
            let old_st = p.modules[m as usize].ast.get_ref().at_const(fd.body).as_data.block.statements;
            let mut nst = Vector::<NodeId>::with_capacity(old_st.len as usize + 1);
            nst.push(bind_let);
            for i in 0..old_st.len {
                nst.push(p.modules[m as usize].ast.get_ref().list(old_st)[i as usize]);
            }
            let nl = commit_vec(p.modules[m as usize].ast.get_mut(), &nst);
            p.modules[m as usize].ast.get_mut().at(fd.body).as_data.block.statements = nl;
        } else {
            let rw_whole = SoaBodyRewriter {
                m: m,
                for_node: for_node,
                for_label: fd.label,
                is_tup: is_tup,
                mode: 2,
                kind: sf.kind,
                is_mut: sf.is_mut,
                w_ty: sf.w_ty,
                idx_for: idx_for,
                soa_let: soa_let,
                tile_let: NODE_NONE,
                col_names: Vector::<String>::new(),
                col_lets: Vector::<NodeId>::new(),
                rewrite_ctrl: false,
                broke_let: NODE_NONE,
                outer_label: tok::Span::empty(),
            };
            soa_rewrite_body(p, &rw_whole, fd.body, 0);
        }
        top_stmts.push(idx_for);
    }

    let ast = p.modules[m as usize].ast.get_mut();
    let sl = commit_vec(ast, &top_stmts);
    *ast.at(for_node) = Node { kind: NODE_BLOCK, span: sp, as_data: NodeAs { block: BlockData { statements: sl } } };
    ast.sink_body = saved_sink;
    ast.grow_sidetables();
}

// Lower all recorded SoA/AoSoA column projections (`soa_col_projs`), element indexing sites
// (`soa_elems`), and `for` loops (`soa_fors`) across user modules, queueing affected top-level
// items into `recheck_items`. Processes sites innermost-first by span length so nested SoA
// expressions rewrite cleanly before enclosing ones.
pub(module) fn desugar_soa_syntax(
    p: &mut loader::Package,
    modified_mods: &mut Set<ModuleId>,
    recheck_items: &mut Vector<PendingCheck>,
) bool {
    let sm = p.soa_mod();
    if sm == 0xFFFF {
        return false;
    }
    let mut any = false;
    let mut label_seq: u32 = 0;
    for mi in 0..p.modules.len() {
        let m = mi as ModuleId;
        if !p.modules[mi].has_ast || m == sm || !p.modules[mi].ast.get_ref().has_soa_syntax() {
            continue;
        }
        any = true;
        modified_mods.insert(m);

        // Snapshot module SoA sites, match enclosing unary/member/assignment parents, and queue rechecks.
        let mut cols = Vector::<SoaColProj>::new();
        let mut elems = Vector::<SoaElemUse>::new();
        let mut fors = Vector::<SoaForLoop>::new();
        let mut unary_of_col = Map::<NodeId, NodeId>::new();
        let mut member_of_elem = Map::<NodeId, NodeId>::new();
        let mut assign_of_elem = Map::<NodeId, NodeId>::new();
        let mut touch_spans = Vector::<tok::Span>::new();
        {
            let a = p.modules[mi].ast.get_ref();
            for i in 0..a.soa_col_projs.len() {
                let c = a.soa_col_projs[i];
                cols.push(c);
                touch_spans.push(a.at_const(c.node).span);
            }
            for i in 0..a.soa_elems.len() {
                let e = a.soa_elems[i];
                elems.push(e);
                touch_spans.push(a.at_const(e.node).span);
            }
            for i in 0..a.soa_fors.len() {
                let f = a.soa_fors[i];
                fors.push(f);
                touch_spans.push(a.at_const(f.node).span);
            }
            let nb = a.nodes.len();
            let nn = a.nnodes();
            for k in 0..nn {
                let nid = Ast::nth_id_n(nb, k);
                let nd = *a.at_const(nid);
                if nd.kind == NodeKind::NODE_UNARY && nd.as_unary().op == tt::TokenType::Ampersand {
                    let opw = a.peel(nd.as_data.unary.operand, false);
                    if a.soa_col_proj_idx(opw) >= 0 {
                        unary_of_col.insert(opw, nid);
                    }
                } else if nd.kind == NodeKind::NODE_MEMBER && !nd.as_member().path && nd.as_data.member.targs.len == 0 {
                    let objw = a.peel(nd.as_data.member.object, false);
                    if a.soa_elem_idx(objw) >= 0 && !soa_is_fn_def(p, a.resolution_def(nd.as_data.member.member)) {
                        member_of_elem.insert(objw, nid);
                    }
                } else if nd.kind == NodeKind::NODE_ASSIGNMENT && nd.as_binary().op == tt::TokenType::Equal {
                    let lw = a.peel(nd.as_data.binary.left, false);
                    if a.soa_elem_idx(lw) >= 0 {
                        assign_of_elem.insert(lw, nid);
                    }
                }
            }
            let top = a.at_const(a.root).as_data.program.items;
            let mut seen_top = Set::<NodeId>::new();
            for i in 0..top.len {
                let it = a.list(top)[i as usize];
                let ik = a.at_const(it).kind;
                if ik != NodeKind::NODE_FUNCTION && ik != NodeKind::NODE_EXTEND && ik != NodeKind::NODE_CONST {
                    continue;
                }
                if ik == NodeKind::NODE_EXTEND && p.is_gen_tmpl_ext(m, it) {
                    continue;
                }
                let isp = a.at_const(it).span;
                for ti in 0..touch_spans.len() {
                    let tsp = touch_spans[ti];
                    if tsp.start >= isp.start && tsp.end <= isp.end && !seen_top.contains(&it) {
                        seen_top.insert(it);
                        recheck_items.push(
                            PendingCheck { home_mod: m, node: it, origin_mod: sm, inst_label: String::new() },
                        );
                        break;
                    }
                }
            }
        }

        {
            let am = p.modules[mi].ast.get_mut();
            am.soa_col_projs.clear();
            am.soa_elems.clear();
            am.soa_fors.clear();
        }

        // Sort innermost-first (ascending span length) so nested SoA expressions lower before enclosing ones.
        for i in 1..cols.len() {
            let mut j = i;
            while j > 0 && soa_span_len(p.modules[mi].ast.get_ref(), cols[j].node) < soa_span_len(
                p.modules[mi].ast.get_ref(),
                cols[j - 1].node,
            ) {
                let tmp = cols[j];
                cols[j] = cols[j - 1];
                cols[j - 1] = tmp;
                j -= 1;
            }
        }
        for i in 1..elems.len() {
            let mut j = i;
            while j > 0 && soa_span_len(p.modules[mi].ast.get_ref(), elems[j].node) < soa_span_len(
                p.modules[mi].ast.get_ref(),
                elems[j - 1].node,
            ) {
                let tmp = elems[j];
                elems[j] = elems[j - 1];
                elems[j - 1] = tmp;
                j -= 1;
            }
        }
        for i in 1..fors.len() {
            let mut j = i;
            while j > 0 && soa_span_len(p.modules[mi].ast.get_ref(), fors[j].node) < soa_span_len(
                p.modules[mi].ast.get_ref(),
                fors[j - 1].node,
            ) {
                let tmp = fors[j];
                fors[j] = fors[j - 1];
                fors[j - 1] = tmp;
                j -= 1;
            }
        }

        // Lower column projections (`xs.col` -> column slice), then element indexing, then `for` loops.
        for ci in 0..cols.len() {
            let cp = cols[ci];
            let nid = cp.node;
            let md = p.modules[mi].ast.get_ref().at_const(nid).as_member();
            let sp = p.modules[mi].ast.get_ref().at_const(nid).span;
            let target = switch unary_of_col.get(&nid) {
                Some(u) => *u,
                None => nid,
            };
            let fname = soa_field_name(p, m, md.member, cp.is_tuple);
            let saved_sink = p.modules[mi].ast.get_ref().sink_body;
            p.modules[mi].ast.get_mut().sink_body = Ast::in_body(target);
            let repl = soa_build_col_slice(p, m, md.object, cp.kind, cp.is_mut, &fname, sp);
            let rnode = *p.modules[mi].ast.get_ref().at_const(repl);
            let ast = p.modules[mi].ast.get_mut();
            *ast.at(target) = rnode;
            ast.sink_body = saved_sink;
            ast.grow_sidetables();
        }

        for ei in 0..elems.len() {
            let eu = elems[ei];
            let nid = eu.node;
            let idata = p.modules[mi].ast.get_ref().at_const(nid).as_data.index;
            let sp = p.modules[mi].ast.get_ref().at_const(nid).span;
            if let Some(mem_p) = member_of_elem.get(&nid) {
                let mem_node = *mem_p;
                let md = p.modules[mi].ast.get_ref().at_const(mem_node).as_member();
                let msp = p.modules[mi].ast.get_ref().at_const(mem_node).span;
                let is_tup = soa_is_tuple_struct(p, eu.elem_ty);
                let fname = soa_field_name(p, m, md.member, is_tup);
                let saved_sink = p.modules[mi].ast.get_ref().sink_body;
                p.modules[mi].ast.get_mut().sink_body = Ast::in_body(mem_node);
                if eu.kind == loader::SOA_ARRAY {
                    let sf = soa_mk_member(p, m, idata.object, &fname, msp);
                    let ast = p.modules[mi].ast.get_mut();
                    *ast.at(mem_node) = Node {
                        kind: NODE_INDEX,
                        span: msp,
                        as_data: NodeAs { index: IndexData { object: sf, index: idata.index } },
                    };
                    ast.sink_body = saved_sink;
                    ast.grow_sidetables();
                } else if eu.kind == loader::SOA_AOSOA {
                    let pure = soa_is_pure_place(p.modules[mi].ast.get_ref(), idata.object);
                    let s_ty = p.modules[mi].ast.get_ref().type_of(idata.object);
                    let is_ref = s_ty != TYPE_NONE && tt_get(p, s_ty).kind == TypeKind::TYPE_REFERENCE;
                    let mut stmts = Vector::<NodeId>::with_capacity(4);
                    let s_for_len: NodeId;
                    let s_for_tiles: NodeId;
                    if pure {
                        let p_ptr = p as *mut loader::Package;
                        let mut cloner = GenCloner::new(p_ptr, m, m);
                        s_for_len = cloner.clone_node(idata.object);
                        p.modules[mi].ast.get_mut().grow_sidetables();
                        s_for_tiles = idata.object;
                    } else {
                        let s_let = soa_mk_let(p, m, "__aosoa_s", idata.object, !is_ref && eu.is_mut, msp);
                        stmts.push(s_let);
                        let sdef = DefId { module: m, node: s_let };
                        let r1 = soa_mk_ref_ident(p, m, "__aosoa_s", sdef);
                        let r2 = soa_mk_ref_ident(p, m, "__aosoa_s", sdef);
                        s_for_len = if is_ref {
                            soa_mk_deref(p, m, r1, msp)
                        } else {
                            r1
                        };
                        s_for_tiles = if is_ref {
                            soa_mk_deref(p, m, r2, msp)
                        } else {
                            r2
                        };
                    }
                    let usize_ty = build_type_ast(p, m, Ast::builtin(BuiltinType::BT_USIZE), 0);
                    let idx_nm = mk_ident(p, m, "__aosoa_i");
                    let idx_let = {
                        let ast = p.modules[mi].ast.get_mut();
                        let ln = ast.add(
                            Node {
                                kind: NODE_LET,
                                span: msp,
                                as_data: NodeAs {
                                    let_stmt: LetData {
                                        name: idx_nm,
                                        ty: usize_ty,
                                        value: idata.index,
                                        is_mutable: false,
                                    },
                                },
                            },
                        );
                        ast.grow_sidetables();
                        ln
                    };
                    let idef = DefId { module: m, node: idx_let };
                    stmts.push(idx_let);
                    let mut bargs = Vector::<NodeId>::with_capacity(2);
                    bargs.push(soa_mk_ref_ident(p, m, "__aosoa_i", idef));
                    bargs.push(soa_mk_member(p, m, s_for_len, "len", msp));
                    let bcall = soa_mk_helper_call(p, m, "_aosoa_check_bounds", &bargs, msp);
                    stmts.push(soa_mk_expr_stmt(p, m, bcall, true, msp));
                    let w1 = soa_mk_const_expr(p, m, eu.w_ty);
                    let w2 = soa_mk_const_expr(p, m, eu.w_ty);
                    let mask = soa_mk_bin(p, m, tt::TokenType::Minus, w2, soa_mk_usize_lit(p, m, 1), msp);
                    let tidx = soa_mk_bin(
                        p,
                        m,
                        tt::TokenType::Slash,
                        soa_mk_ref_ident(p, m, "__aosoa_i", idef),
                        w1,
                        msp,
                    );
                    let lidx = soa_mk_bin(
                        p,
                        m,
                        tt::TokenType::Ampersand,
                        soa_mk_ref_ident(p, m, "__aosoa_i", idef),
                        mask,
                        msp,
                    );
                    let tiles_f = soa_mk_member(p, m, s_for_tiles, "tiles", msp);
                    let mut targs = Vector::<NodeId>::with_capacity(2);
                    targs.push(soa_mk_addr(p, m, tiles_f, eu.is_mut, msp));
                    targs.push(tidx);
                    let th = pick(eu.is_mut, "_aosoa_tile_mut", "_aosoa_tile_ref");
                    let tcall = soa_mk_helper_call(p, m, th, &targs, msp);
                    let tf = soa_mk_member(p, m, tcall, &fname, msp);
                    let lane_idx = soa_mk_index(p, m, tf, lidx, msp);
                    let lane_ref = soa_mk_addr(p, m, lane_idx, eu.is_mut, msp);
                    stmts.push(soa_mk_expr_stmt(p, m, lane_ref, false, msp));
                    let blk = soa_mk_block(p, m, &stmts, msp);
                    let ast = p.modules[mi].ast.get_mut();
                    *ast.at(mem_node) = Node {
                        kind: NODE_UNARY,
                        span: msp,
                        as_data: NodeAs {
                            unary: UnaryData { op: tt::TokenType::Star, operand: blk, qualifier: TYPE_QUAL_NONE },
                        },
                    };
                    ast.sink_body = saved_sink;
                    ast.grow_sidetables();
                } else {
                    let cslice = soa_build_col_slice(p, m, idata.object, eu.kind, eu.is_mut, &fname, msp);
                    let ast = p.modules[mi].ast.get_mut();
                    *ast.at(mem_node) = Node {
                        kind: NODE_INDEX,
                        span: msp,
                        as_data: NodeAs { index: IndexData { object: cslice, index: idata.index } },
                    };
                    ast.sink_body = saved_sink;
                    ast.grow_sidetables();
                }
            } else if let Some(asgn_p) = assign_of_elem.get(&nid) {
                let asgn_node = *asgn_p;
                let rhs = p.modules[mi].ast.get_ref().at_const(asgn_node).as_data.binary.right;
                let asp = p.modules[mi].ast.get_ref().at_const(asgn_node).span;
                let saved_sink = p.modules[mi].ast.get_ref().sink_body;
                p.modules[mi].ast.get_mut().sink_body = Ast::in_body(asgn_node);
                let callee = soa_mk_member(p, m, idata.object, "set", asp);
                let mut args = Vector::<NodeId>::with_capacity(2);
                args.push(idata.index);
                args.push(rhs);
                let ast = p.modules[mi].ast.get_mut();
                let al = commit_vec(ast, &args);
                *ast.at(asgn_node) = Node {
                    kind: NODE_CALL,
                    span: asp,
                    as_data: NodeAs { call: CallData { callee: callee, args: al } },
                };
                ast.sink_body = saved_sink;
                ast.grow_sidetables();
            } else {
                let saved_sink = p.modules[mi].ast.get_ref().sink_body;
                p.modules[mi].ast.get_mut().sink_body = Ast::in_body(nid);
                let callee = soa_mk_member(p, m, idata.object, "get", sp);
                let mut args = Vector::<NodeId>::with_capacity(1);
                args.push(idata.index);
                let ast = p.modules[mi].ast.get_mut();
                let al = commit_vec(ast, &args);
                *ast.at(nid) = Node {
                    kind: NODE_CALL,
                    span: sp,
                    as_data: NodeAs { call: CallData { callee: callee, args: al } },
                };
                ast.sink_body = saved_sink;
                ast.grow_sidetables();
            }
        }

        for fi in 0..fors.len() {
            soa_desugar_for_one(p, m, fors[fi], &mut label_seq);
        }
    }
    return any;
}
