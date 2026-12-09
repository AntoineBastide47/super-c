// Post-typecheck fixpoint desugar pass for generative structs (`struct S<T> { inline for ... }`)
// and struct-literal `inline for` blocks (`Self { inline for f in ... }`).
//
// Runs serially right after `typecheck_stage` (after `p.publish_types()`), before `check_package_wide`,
// `facts_snapshot`, and `borrowck_all`. Synthesizes plain concrete `NODE_STRUCT` declarations and
// concrete `NODE_EXTEND` methods homed in each instance's owner user module, unrolls `inline for`
// loops into ordinary AST nodes, typechecks the synthesized items to a fixpoint, and deep-remaps
// all concrete generative `TypeId`s, field `DefId`s, and method calls across the package.

import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import module::loader as loader;
import graph::items as gitems;
import typechecker::typechecker as tc;
import typechecker::render as rt;
import utils::errors as diag;
import ir::layout as lay;
import ir::interp as iri;

fn sync_publish(p: &mut loader::Package) {
    if p.tt.deref().get_ref().len() == 0 {
        return;
    }
    p.publish_types();
    if p.cir != null {
        let ci = unsafe &mut *(p.cir as *mut iri::Interp);
        ci.remap_types(p);
    }
}

fn append_src(p: &mut loader::Package, m: ModuleId, text: str) tok::Span {
    let s = &mut p.modules[m as usize].source;
    if s.len() == 0 || s.as_str()[s.len() - 1] != b'\n' {
        s.push_str("\n");
    }
    let start = s.len() as u32;
    s.push_str(text);
    return tok::Span::new(start, s.len() as u32);
}

fn commit_vec(ast: &mut Ast, ids: &Vector<NodeId>) NodeList {
    if ids.len() == 0 {
        return NodeList { start: 0, len: 0 };
    }
    let mk = ast.mark();
    for i in 0..ids.len() {
        ast.push(ids[i]);
    }
    return ast.commit(mk);
}

fn def_name_str(p: &loader::Package, dm: ModuleId, dn: NodeId) String {
    let da = p.module_ast_const(dm);
    let nsp = unsafe (*da).at_const((*da).ext_name(dn)).as_data.name.text;
    return String::from(p.modules[dm as usize].source.as_str().slice(nsp.start as usize, nsp.end as usize));
}

fn mk_ident(p: &mut loader::Package, dst_mod: ModuleId, name: str) NodeId {
    let sp = append_src(p, dst_mod, name);
    return p.modules[dst_mod as usize].ast.get_mut().add(
        Node { kind: NODE_IDENTIFIER, span: sp, as_data: NodeAs { name: NameData { text: sp } } },
    );
}

fn mk_lit(p: &mut loader::Package, dst_mod: ModuleId, text: str, tok_t: tt::TokenType) NodeId {
    let sp = append_src(p, dst_mod, text);
    return p.modules[dst_mod as usize].ast.get_mut().add(
        Node { kind: NODE_LITERAL, span: sp, as_data: NodeAs { literal: LiteralData { token_type: tok_t, raw: sp } } },
    );
}

fn mk_int_lit(p: &mut loader::Package, dst_mod: ModuleId, val: i64) NodeId {
    let s = format("{}", val);
    return mk_lit(p, dst_mod, &s, tt::TokenType::IntegerLiteral);
}

fn mk_bool_lit(p: &mut loader::Package, dst_mod: ModuleId, val: bool) NodeId {
    return mk_lit(p, dst_mod, pick(val, "true", "false"), pick(val, tt::TokenType::True, tt::TokenType::False));
}

fn mk_str_lit(p: &mut loader::Package, dst_mod: ModuleId, val: str) NodeId {
    let q = format("\"{}\"", val);
    return mk_lit(p, dst_mod, &q, tt::TokenType::RawStringLiteral);
}

fn mk_type_path(p: &mut loader::Package, dst_mod: ModuleId, name: str, args: &Vector<NodeId>, def: DefId) NodeId {
    let id = mk_ident(p, dst_mod, name);
    let ast = p.modules[dst_mod as usize].ast.get_mut();
    let sp = ast.at_const(id).span;
    let mkp = ast.mark();
    ast.push(id);
    let parts = ast.commit(mkp);
    let alist = commit_vec(ast, args);
    let tp = ast.add(
        Node {
            kind: NODE_TYPE_PATH,
            span: sp,
            as_data: NodeAs { type_path: TypePathData { parts: parts, args: alist, head: 0 } },
        },
    );
    if def.node != NODE_NONE {
        ast.grow_sidetables();
        ast.set_resolution_def(tp, def);
        ast.set_resolution_def(id, def);
    }
    return tp;
}

fn sanitize_ident(s: str) String {
    let mut out = String::new();
    let mut prev_us = true;
    for i in 0..s.len() {
        let c = s[i];
        if c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' {
            let buf: [u8; 1] = [c];
            out.push_str(unsafe str::from_raw(&buf[0], 1));
            prev_us = false;
        } else if !prev_us {
            out.push_str("_");
            prev_us = true;
        }
    }
    while out.len() > 0 && out.as_str()[out.len() - 1] == b'_' {
        out.pop();
    }
    if out.len() > 64 {
        let mut h: u64 = 14695981039346656037u64;
        for i in 0..s.len() {
            h = (h ^ s[i] as u64).wrapping_mul(1099511628211u64);
        }
        let mut cut: usize = 48;
        while cut > 0 && out.as_str()[cut - 1] == b'_' {
            cut -= 1;
        }
        let pfx = String::from(out.as_str().slice(0, cut));
        return format("{}_{}", pfx.as_str(), h);
    }
    if out.len() == 0 {
        return String::from("T");
    }
    return out;
}

const fn is_user_mod(p: &loader::Package, m: ModuleId) bool {
    return m as usize < p.modules.len() && p.modules[m as usize].has_ast && !p.modules[m as usize].prelude;
}

fn canon_ty_str(p: &loader::Package, t: TypeId) String {
    let rm = p.root_module as ModuleId;
    let mut out = String::new();
    rt::render_type_str(p, p.module_ast_const(rm), &p.modules[rm as usize].source, t, &mut out);
    return out;
}

const fn tt_get(p: &loader::Package, t: TypeId) Ty {
    return *p.tt.deref().get_ref().at(t as usize);
}

const fn tt_inst(p: &loader::Package, ix: u32) TyInstance {
    return *p.tt.deref().get_ref().instance(ix as usize);
}

// Build a resolved AST type node in `dst_mod` representing published TypeId `t0` (remapping any
// already-synthesized generative type through `p.gen_ty_of`).
fn build_type_ast(p: &mut loader::Package, dst_mod: ModuleId, t0: TypeId, depth: u32) NodeId {
    if t0 == TYPE_NONE || t0 == TYPE_ERROR || depth > 32 {
        return mk_ident(p, dst_mod, "void");
    }
    let remapped = p.gen_ty_of(t0);
    let t = pick(remapped != TYPE_NONE, remapped, t0);
    let y = tt_get(p, t);
    let empty = Vector::<NodeId>::new();
    let no_def = DefId { module: 0, node: NODE_NONE };
    switch y.kind {
        TYPE_BUILTIN => {
            return mk_type_path(p, dst_mod, bt_name(unsafe y.as_data.builtin), &empty, no_def);
        },
        TYPE_CONST => {
            return mk_int_lit(p, dst_mod, y.as_data.value);
        },
        TYPE_STRUCT | TYPE_ENUM | TYPE_OPAQUE | TYPE_GENERIC => {
            let nm = def_name_str(p, y.module, y.as_data.decl);
            return mk_type_path(p, dst_mod, &nm, &empty, DefId { module: y.module, node: y.as_data.decl });
        },
        TYPE_INSTANCE | TYPE_DYN => {
            let it = tt_inst(p, y.as_data.inst);
            let nm = def_name_str(p, it.module, it.decl);
            let mut cargs = Vector::<NodeId>::with_capacity(it.n as usize);
            for k in 0..it.n {
                cargs.push(build_type_ast(p, dst_mod, unsafe it.args[k as usize], depth + 1));
            }
            let tp = mk_type_path(p, dst_mod, &nm, &cargs, DefId { module: it.module, node: it.decl });
            if y.kind == TypeKind::TYPE_INSTANCE {
                return tp;
            }
            let ast = p.modules[dst_mod as usize].ast.get_mut();
            let q = if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                TypeQualifier::TYPE_QUAL_MUT
            } else if y.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8 {
                TypeQualifier::TYPE_QUAL_CONST
            } else {
                TypeQualifier::TYPE_QUAL_NONE
            };
            return ast.add(
                Node {
                    kind: NODE_DYN_TYPE,
                    span: ast.at_const(tp).span,
                    as_data: NodeAs { indirect_type: IndirectTypeData { ty: tp, qualifier: q, lifetime: NODE_NONE } },
                },
            );
        },
        TYPE_POINTER | TYPE_REFERENCE | TYPE_SLICE => {
            let inner = build_type_ast(p, dst_mod, y.as_data.elem, depth + 1);
            let ast = p.modules[dst_mod as usize].ast.get_mut();
            let nk = if y.kind == TypeKind::TYPE_POINTER {
                NodeKind::NODE_POINTER_TYPE
            } else if y.kind == TypeKind::TYPE_REFERENCE {
                NodeKind::NODE_REFERENCE_TYPE
            } else {
                NodeKind::NODE_SLICE_TYPE
            };
            let q = if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                TypeQualifier::TYPE_QUAL_MUT
            } else if y.kind == TypeKind::TYPE_POINTER {
                TypeQualifier::TYPE_QUAL_CONST
            } else {
                TypeQualifier::TYPE_QUAL_NONE
            };
            return ast.add(
                Node {
                    kind: nk,
                    span: ast.at_const(inner).span,
                    as_data: NodeAs { indirect_type: IndirectTypeData { ty: inner, qualifier: q, lifetime: NODE_NONE } },
                },
            );
        },
        TYPE_ARRAY => {
            let elem = build_type_ast(p, dst_mod, y.as_data.arr.elem, depth + 1);
            let len_node = if y.arr_sym() {
                build_type_ast(p, dst_mod, y.as_data.arr.len, depth + 1)
            } else {
                mk_int_lit(p, dst_mod, y.as_data.arr.len)
            };
            let ast = p.modules[dst_mod as usize].ast.get_mut();
            return ast.add(
                Node {
                    kind: NODE_ARRAY_TYPE,
                    span: ast.at_const(elem).span,
                    as_data: NodeAs { array_type: ArrayTypeData { element: elem, length: len_node } },
                },
            );
        },
        TYPE_FUNCTION => {
            if !y.fn_sig() {
                return mk_ident(p, dst_mod, "void");
            }
            let it = tt_inst(p, y.as_data.inst);
            let np = it.module as usize;
            let mut ps = Vector::<NodeId>::new();
            let mut rs = Vector::<NodeId>::new();
            for k in 0..it.n as usize {
                let tn = build_type_ast(p, dst_mod, unsafe it.args[k], depth + 1);
                if k < np {
                    ps.push(tn);
                } else {
                    rs.push(tn);
                }
            }
            let sp = append_src(p, dst_mod, "fn");
            let ast = p.modules[dst_mod as usize].ast.get_mut();
            let plist = commit_vec(ast, &ps);
            let rlist = commit_vec(ast, &rs);
            return ast.add(
                Node {
                    kind: NODE_FUNCTION_TYPE,
                    span: sp,
                    as_data: NodeAs {
                        function_type: FunctionTypeData { params: plist, returns: rlist, is_move: false },
                    },
                },
            );
        },
        _ => {
            return mk_ident(p, dst_mod, "void");
        },
    }
}

struct UnrollBinder {
    base: tc::GenBinder,
    sub0_src_node: NodeId,
    sub1_src_node: NodeId,
    has_sub1: bool,
}

struct GenCloner {
    p: *mut loader::Package,
    src_mod: ModuleId,
    dst_mod: ModuleId,
    gp: [DefId; 8],
    ga: [TypeId; 8],
    gn: i32,
    self_src: DefId,
    self_dst: DefId,
    locals: Map<NodeId, NodeId>,
    local_tys: Map<NodeId, TypeId>,
    binders: Vector<UnrollBinder>,
    field_for_node: NodeId,
    field_src_ty: TypeId,
}

extend GenCloner {
    fn new(p: *mut loader::Package, src_mod: ModuleId, dst_mod: ModuleId) GenCloner {
        return GenCloner {
            p: p,
            src_mod: src_mod,
            dst_mod: dst_mod,
            gp: [DefId { module: 0, node: NODE_NONE }; 8],
            ga: [TYPE_NONE; 8],
            gn: 0,
            self_src: DefId { module: 0, node: NODE_NONE },
            self_dst: DefId { module: 0, node: NODE_NONE },
            locals: Map::<NodeId, NodeId>::new(),
            local_tys: Map::<NodeId, TypeId>::new(),
            binders: Vector::<UnrollBinder>::new(),
            field_for_node: NODE_NONE,
            field_src_ty: TYPE_NONE,
        };
    }

    const fn pkg(self: &Self) &mut loader::Package {
        return unsafe &mut *self.p;
    }

    const fn src_ast(self: &Self) &Ast {
        return (unsafe &*self.p).modules[self.src_mod as usize].ast.get_ref();
    }

    const fn dst_ast(self: &Self) &mut Ast {
        return self.pkg().modules[self.dst_mod as usize].ast.get_mut();
    }

    fn add(self: &Self, kind: NodeKind, sp: tok::Span, data: NodeAs) NodeId {
        return self.dst_ast().add(Node { kind: kind, span: sp, as_data: data });
    }

    fn add_ext(self: &Self, kind: NodeKind, sp: tok::Span, data: NodeExt) NodeId {
        return self.dst_ast().add_ext(kind, sp, data);
    }

    fn copy_span(self: &mut Self, sp: tok::Span) tok::Span {
        if sp.end <= sp.start {
            return tok::Span::empty();
        }
        if self.src_mod == self.dst_mod {
            return sp;
        }
        let p = self.pkg();
        let txt = String::from(
            p.modules[self.src_mod as usize].source.as_str().slice(sp.start as usize, sp.end as usize),
        );
        return append_src(p, self.dst_mod, &txt);
    }

    fn src_text(self: &Self, sp: tok::Span) String {
        if sp.end <= sp.start {
            return String::new();
        }
        return String::from(
            (unsafe &*self.p).modules[self.src_mod as usize].source.as_str().slice(sp.start as usize, sp.end as usize),
        );
    }

    const fn lookup_gp(self: &Self, d: DefId) TypeId {
        if d.node == NODE_NONE {
            return TYPE_NONE;
        }
        for k in 0..self.gn {
            if self.gp[k as usize].module == d.module && self.gp[k as usize].node == d.node {
                return self.ga[k as usize];
            }
        }
        return TYPE_NONE;
    }

    fn map_def(self: &Self, d: DefId) DefId {
        if d.node == NODE_NONE {
            return d;
        }
        if d.module == self.src_mod {
            if let Some(n) = self.locals.get(&d.node) {
                return DefId { module: self.dst_mod, node: *n };
            }
        }
        if self.self_src.node != NODE_NONE && d.module == self.self_src.module && d.node == self.self_src.node {
            return self.self_dst;
        }
        return d;
    }

    fn copy_res(self: &mut Self, src_id: NodeId, dst_id: NodeId) {
        let d = self.src_ast().resolution_def(src_id);
        if d.node != NODE_NONE {
            let md = self.map_def(d);
            let da = self.dst_ast();
            da.grow_sidetables();
            da.set_resolution_def(dst_id, md);
        }
    }

    fn binder_idx(self: &Self, ident: NodeId) i32 {
        if ident == NODE_NONE || self.binders.len() == 0 {
            return -1;
        }
        let d = self.src_ast().resolution_def(ident);
        let mut i = self.binders.len();
        while i > 0 {
            i -= 1;
            let b = &self.binders.at(i).base;
            if d.node != NODE_NONE && b.module == d.module && b.for_node == d.node {
                return i as i32;
            }
        }
        return -1;
    }

    fn copy_attrs_of(self: &mut Self, src_node: NodeId, dst_node: NodeId) {
        let mut found = Vector::<Attr>::new();
        let sa = self.src_ast();
        for i in 0..sa.attrs.len() {
            let at = *sa.attrs.at(i);
            if at.owner == src_node {
                found.push(at);
            }
        }
        for i in 0..found.len() {
            let mut at = *found.at(i);
            at.owner = dst_node;
            at.str_span = self.copy_span(at.str_span);
            self.dst_ast().add_attr(at);
        }
    }

    fn copy_metas_of(self: &mut Self, from_mod: ModuleId, from_node: NodeId, dst_node: NodeId) {
        if from_node == NODE_NONE {
            return;
        }
        let p = self.pkg();
        let mut found = Vector::<MetaAttr>::new();
        {
            let sa = p.modules[from_mod as usize].ast.get_ref();
            for i in 0..sa.metas.len() {
                let ma = *sa.metas.at(i);
                if ma.owner == from_node {
                    found.push(ma);
                }
            }
        }
        for i in 0..found.len() {
            let mut ma = *found.at(i);
            ma.owner = dst_node;
            if from_mod != self.dst_mod {
                let fsrc = p.modules[from_mod as usize].source.as_str();
                let ks = String::from(fsrc.slice(ma.key.start as usize, ma.key.end as usize));
                ma.key = append_src(p, self.dst_mod, &ks);
                if ma.vkind == 2 && ma.vspan.end > ma.vspan.start {
                    let vs = String::from(
                        p.modules[from_mod as usize].source.as_str().slice(
                            ma.vspan.start as usize,
                            ma.vspan.end as usize,
                        ),
                    );
                    ma.vspan = append_src(p, self.dst_mod, &vs);
                }
            }
            self.dst_ast().metas.push(ma);
        }
    }

    fn copy_list_ids(self: &Self, list: NodeList) Vector<NodeId> {
        let mut out = Vector::<NodeId>::with_capacity(list.len as usize);
        let sa = self.src_ast();
        for i in 0..list.len {
            out.push(unsafe sa.list(list)[i as usize]);
        }
        return out;
    }

    fn clone_list(self: &mut Self, list: NodeList) NodeList {
        if list.len == 0 {
            return NodeList { start: 0, len: 0 };
        }
        let src_ids = self.copy_list_ids(list);
        let mut dst_ids = Vector::<NodeId>::with_capacity(src_ids.len());
        for i in 0..src_ids.len() {
            dst_ids.push(self.clone_node(src_ids[i]));
        }
        return commit_vec(self.dst_ast(), &dst_ids);
    }

    // Collect concrete source fields of `ty0` by delegating to `TypeChecker::tc_gen_src_fields`.
    fn collect_src_fields(self: &mut Self, ty0: TypeId, out: &mut Vector<tc::GenBinder>) bool {
        if ty0 == TYPE_NONE || ty0 == TYPE_ERROR {
            return false;
        }
        let p = self.pkg();
        let hm = self.dst_mod;
        let hsrc = p.modules[hm as usize].source.as_str();
        let mut checker = tc::TypeChecker::new(
            p.modules[hm as usize].ast.get_mut(),
            unsafe str::from_raw(hsrc.ptr(), hsrc.len()),
            self.p,
        );
        let ok = checker.tc_gen_src_fields(ty0, tok::Span::empty(), false, out);
        sync_publish(p);
        return ok;
    }

    // Evaluate a compile-time expression against active `self.binders` using `TypeChecker::tc_gen_eval`.
    fn eval_binder_val(self: &mut Self, id: NodeId) tc::GenVal {
        let p = self.pkg();
        let hm = self.dst_mod;
        let hsrc = p.modules[hm as usize].source.as_str();
        let mut checker = tc::TypeChecker::new(
            p.modules[hm as usize].ast.get_mut(),
            unsafe str::from_raw(hsrc.ptr(), hsrc.len()),
            self.p,
        );
        for i in 0..self.binders.len() {
            let b = &self.binders.at(i).base;
            checker.gen_binders.push(
                tc::GenBinder {
                    module: b.module,
                    for_node: b.for_node,
                    name: b.name.clone(),
                    ty: b.ty,
                    vis: b.vis,
                    owner_mod: b.owner_mod,
                    src_node: b.src_node,
                    index: b.index,
                },
            );
        }
        return checker.tc_gen_eval(self.src_mod, id, &self.gp[0], &self.ga[0], self.gn, tok::Span::empty(), false);
    }

    fn eval_binder_cond(self: &mut Self, id: NodeId) i32 {
        let gv = self.eval_binder_val(id);
        return if gv.kind != 1 {
            -1
        } else {
            pick(gv.b, 1, 0)
        };
    }

    fn eval_type_node(self: &mut Self, tn: NodeId) TypeId {
        if tn == NODE_NONE {
            return TYPE_NONE;
        }
        let p = self.pkg();
        let sa = self.src_ast();
        let nd = *sa.at_const(tn);
        if nd.kind == NodeKind::NODE_FIELD_TYPE {
            let b = nd.as_data.single.value;
            let bi = self.binder_idx(b);
            if bi >= 0 {
                return self.binders.at(bi as usize).base.ty;
            }
            if self.field_for_node != NODE_NONE && sa.resolution_def(b).node == self.field_for_node {
                return self.field_src_ty;
            }
            return TYPE_NONE;
        }
        if nd.kind == NodeKind::NODE_TYPE_PATH {
            let d = sa.resolution_def(tn);
            if self.self_src.node != NODE_NONE && d.module == self.self_src.module && d.node == self.self_src.node {
                return p.tt.deref_mut().get_mut().intern_g(
                    Ty {
                        kind: TYPE_STRUCT,
                        qualifier: 0,
                        concrete: true,
                        module: self.self_dst.module,
                        as_data: TyAs { decl: self.self_dst.node },
                    },
                );
            }
            let sub = self.lookup_gp(d);
            if sub != TYPE_NONE {
                return sub;
            }
        }
        let t = sa.type_of(tn);
        if t != TYPE_NONE {
            return subst_pub_ty(p, t, &self.gp[0], &self.ga[0], self.gn);
        }
        let hm = self.dst_mod;
        let hsrc = p.modules[hm as usize].source.as_str();
        let mut checker = tc::TypeChecker::new(
            p.modules[hm as usize].ast.get_mut(),
            unsafe str::from_raw(hsrc.ptr(), hsrc.len()),
            self.p,
        );
        let lt = checker.lower_type_in(self.src_mod, tn);
        sync_publish(p);
        return subst_pub_ty(p, lt, &self.gp[0], &self.ga[0], self.gn);
    }

    fn eval_subject_ty(self: &mut Self, expr: NodeId) TypeId {
        if expr == NODE_NONE {
            return TYPE_NONE;
        }
        let p = self.pkg();
        let sa = self.src_ast();
        let nd = *sa.at_const(expr);
        if nd.kind == NodeKind::NODE_UNARY {
            let u = unsafe nd.as_data.unary;
            if u.op == tt::TokenType::Ampersand || u.op == tt::TokenType::Star {
                return self.eval_subject_ty(u.operand);
            }
        }
        if nd.kind == NodeKind::NODE_IDENTIFIER {
            let d = sa.resolution_def(expr);
            if d.module == self.src_mod {
                if let Some(dst_decl) = self.locals.get(&d.node) {
                    if let Some(ty) = self.local_tys.get(dst_decl) {
                        return *ty;
                    }
                }
            }
            if d.node != NODE_NONE {
                let da = p.module_ast_const(d.module);
                let dt = unsafe (*da).type_of(d.node);
                if dt != TYPE_NONE {
                    return subst_pub_ty(p, dt, &self.gp[0], &self.ga[0], self.gn);
                }
                let dn = *unsafe (*da).at_const(d.node);
                if dn.kind == NodeKind::NODE_PARAMETER {
                    return self.eval_type_node(dn.as_data.parameter.ty);
                }
            }
        }
        let et = sa.type_of(expr);
        if et != TYPE_NONE {
            return subst_pub_ty(p, et, &self.gp[0], &self.ga[0], self.gn);
        }
        return TYPE_NONE;
    }

    // Check if `iter` is a reflection call (`fields_of` -> 6, `fields` -> 3, other -> 0).
    fn reflect_iter_kind(self: &Self, iter: NodeId, out_targ: &mut NodeId, out_args: &mut NodeList) u8 {
        *out_targ = NODE_NONE;
        *out_args = NodeList { start: 0, len: 0 };
        if iter == NODE_NONE {
            return 0;
        }
        let p = unsafe &*self.p;
        let sa = self.src_ast();
        let nd = *sa.at_const(iter);
        if nd.kind != NodeKind::NODE_CALL {
            return 0;
        }
        let cd = nd.as_data.call;
        *out_args = cd.args;
        let mut c = cd.callee;
        if sa.at_const(c).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            let spx = sa.at_const(c).as_data.specialization;
            if spx.types.len == 1 {
                *out_targ = unsafe sa.list(spx.types)[0];
            }
            c = spx.expression;
        }
        let cn = *sa.at_const(c);
        let mut msp = tok::Span::empty();
        if cn.kind == NodeKind::NODE_MEMBER && unsafe cn.as_data.member.path {
            if *out_targ == NODE_NONE && cn.as_data.member.targs.len == 1 {
                *out_targ = unsafe sa.list(cn.as_data.member.targs)[0];
            }
            let od = sa.resolution_def(cn.as_data.member.object);
            if od.node != NODE_NONE && unsafe (*p.module_ast_const(od.module)).at_const(od.node).kind == NodeKind::NODE_STRUCT {
                if def_name_str(p, od.module, od.node).as_str() == "Reflect" {
                    msp = sa.at_const(cn.as_data.member.member).as_data.name.text;
                }
            }
        } else if cn.kind == NodeKind::NODE_IDENTIFIER && sa.resolution_def(c).node == NODE_NONE {
            msp = cn.as_data.name.text;
        }
        if msp.end <= msp.start {
            return 0;
        }
        let s = p.modules[self.src_mod as usize].source.as_str().slice(msp.start as usize, msp.end as usize);
        if s == "fields_of" {
            return 6;
        }
        if s == "fields" {
            return 3;
        }
        return 0;
    }

    // Resolve a reflection `inline for` iterable into source fields and optional subject expressions.
    fn resolve_reflect_for(
        self: &mut Self,
        iter: NodeId,
        out_fields: &mut Vector<tc::GenBinder>,
        sub0: &mut NodeId,
        sub1: &mut NodeId,
        has1: &mut bool,
    ) bool {
        let mut targ = NODE_NONE;
        let mut args = NodeList { start: 0, len: 0 };
        let rk = self.reflect_iter_kind(iter, &mut targ, &mut args);
        if rk != 3 && rk != 6 {
            return false;
        }
        let mut src_ty = TYPE_NONE;
        if rk == 6 && targ != NODE_NONE {
            src_ty = self.eval_type_node(targ);
        } else if rk == 3 && args.len >= 1 {
            let sa = self.src_ast();
            *sub0 = unsafe sa.list(args)[0];
            if args.len >= 2 {
                *sub1 = unsafe sa.list(args)[1];
                *has1 = true;
            }
            src_ty = self.eval_subject_ty(*sub0);
        }
        return self.collect_src_fields(src_ty, out_fields);
    }

    fn build_subject_member(self: &mut Self, sub_node: NodeId, field_name: str) NodeId {
        let sn = *self.src_ast().at_const(sub_node);
        let base_src = if sn.kind == NodeKind::NODE_UNARY && unsafe sn.as_data.unary.op == tt::TokenType::Ampersand {
            sn.as_data.unary.operand
        } else {
            sub_node
        };
        let obj = self.clone_node(base_src);
        let mem = mk_ident(self.pkg(), self.dst_mod, field_name);
        let sp = self.dst_ast().at_const(obj).span;
        return self.add(
            NodeKind::NODE_MEMBER,
            sp,
            NodeAs {
                member: MemberData { object: obj, member: mem, path: false, targs: NodeList { start: 0, len: 0 } },
            },
        );
    }

    fn push_binder(self: &mut Self, for_node: NodeId, sf: &tc::GenBinder, sub0: NodeId, sub1: NodeId, has1: bool) {
        self.binders.push(
            UnrollBinder {
                base: tc::GenBinder {
                    module: self.src_mod,
                    for_node: for_node,
                    name: sf.name.clone(),
                    ty: sf.ty,
                    vis: sf.vis,
                    owner_mod: sf.owner_mod,
                    src_node: sf.src_node,
                    index: sf.index,
                },
                sub0_src_node: sub0,
                sub1_src_node: sub1,
                has_sub1: has1,
            },
        );
    }

    fn unroll_init_items(self: &mut Self, list: NodeList, out: &mut Vector<NodeId>) {
        let src_ids = self.copy_list_ids(list);
        for i in 0..src_ids.len() {
            let sid = src_ids[i];
            let sk = self.src_ast().at_const(sid).kind;
            if sk == NodeKind::NODE_FIELD_INITIALIZER {
                out.push(self.clone_node(sid));
            } else if sk == NodeKind::NODE_FIELD_FOR {
                let fd = unsafe self.src_ast().ext(sid).for_stmt;
                let mut sfields = Vector::<tc::GenBinder>::new();
                let mut sub0 = NODE_NONE;
                let mut sub1 = NODE_NONE;
                let mut has1 = false;
                if self.resolve_reflect_for(fd.iterable, &mut sfields, &mut sub0, &mut sub1, &mut has1) && fd.body != NODE_NONE {
                    let body_stmts = self.src_ast().at_const(fd.body).as_data.block.statements;
                    for j in 0..sfields.len() {
                        self.push_binder(sid, sfields.at(j), sub0, sub1, has1);
                        self.unroll_init_items(body_stmts, out);
                        let _ = self.binders.pop();
                    }
                }
            } else if sk == NodeKind::NODE_FIELD_IF {
                self.unroll_init_if(sid, out);
            }
        }
    }

    fn unroll_init_if(self: &mut Self, sid: NodeId, out: &mut Vector<NodeId>) {
        let ifs = self.src_ast().at_const(sid).as_data.if_stmt;
        let cv = self.eval_binder_cond(ifs.condition);
        if cv == 1 && ifs.then_branch != NODE_NONE {
            let stmts = self.src_ast().at_const(ifs.then_branch).as_data.block.statements;
            self.unroll_init_items(stmts, out);
        } else if cv == 0 && ifs.else_branch != NODE_NONE {
            if self.src_ast().at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.unroll_init_if(ifs.else_branch, out);
            } else {
                let stmts = self.src_ast().at_const(ifs.else_branch).as_data.block.statements;
                self.unroll_init_items(stmts, out);
            }
        }
    }

    fn clone_stmts_into(self: &mut Self, stmts: NodeList, out: &mut Vector<NodeId>) {
        let src_ids = self.copy_list_ids(stmts);
        for i in 0..src_ids.len() {
            let sid = src_ids[i];
            let sk = self.src_ast().at_const(sid).kind;
            if sk == NodeKind::NODE_INLINE_FOR {
                let fd = unsafe self.src_ast().ext(sid).for_stmt;
                let mut sfields = Vector::<tc::GenBinder>::new();
                let mut sub0 = NODE_NONE;
                let mut sub1 = NODE_NONE;
                let mut has1 = false;
                if self.resolve_reflect_for(fd.iterable, &mut sfields, &mut sub0, &mut sub1, &mut has1) && fd.body != NODE_NONE {
                    let body_stmts = self.src_ast().at_const(fd.body).as_data.block.statements;
                    for j in 0..sfields.len() {
                        self.push_binder(sid, sfields.at(j), sub0, sub1, has1);
                        let mut iter_stmts = Vector::<NodeId>::new();
                        self.clone_stmts_into(body_stmts, &mut iter_stmts);
                        let _ = self.binders.pop();
                        if iter_stmts.len() != 0 {
                            let bsp = self.copy_span(self.src_ast().at_const(fd.body).span);
                            let il = commit_vec(self.dst_ast(), &iter_stmts);
                            out.push(
                                self.add(NodeKind::NODE_BLOCK, bsp, NodeAs { block: BlockData { statements: il } }),
                            );
                        }
                    }
                    continue;
                }
            } else if sk == NodeKind::NODE_IF && self.binders.len() != 0 {
                let ifs = self.src_ast().at_const(sid).as_data.if_stmt;
                let cv = self.eval_binder_cond(ifs.condition);
                if cv == 1 || cv == 0 {
                    let br = pick(cv == 1, ifs.then_branch, ifs.else_branch);
                    if br != NODE_NONE {
                        out.push(self.clone_node(br));
                    }
                    continue;
                }
            }
            out.push(self.clone_node(sid));
        }
    }

    fn clone_node(self: &mut Self, id: NodeId) NodeId {
        if id == NODE_NONE {
            return NODE_NONE;
        }
        let nd = *self.src_ast().at_const(id);
        let sp = self.copy_span(nd.span);
        switch nd.kind {
            NODE_IDENTIFIER => {
                let sub = self.lookup_gp(self.src_ast().resolution_def(id));
                if sub != TYPE_NONE && tt_get(self.pkg(), sub).kind == TypeKind::TYPE_CONST {
                    return mk_int_lit(self.pkg(), self.dst_mod, tt_get(self.pkg(), sub).as_data.value);
                }
                let nsp = self.copy_span(nd.as_data.name.text);
                let nid = self.add(
                    NodeKind::NODE_IDENTIFIER,
                    sp,
                    NodeAs { name: NameData { text: nsp, is_mutable: unsafe nd.as_data.name.is_mutable } },
                );
                self.copy_res(id, nid);
                return nid;
            },
            NODE_LIFETIME => {
                let nsp = self.copy_span(nd.as_data.name.text);
                let nid = self.add(
                    NodeKind::NODE_LIFETIME,
                    sp,
                    NodeAs { name: NameData { text: nsp, is_mutable: false } },
                );
                self.copy_res(id, nid);
                return nid;
            },
            NODE_LITERAL => {
                let raw = self.copy_span(nd.as_data.literal.raw);
                return self.add(
                    NodeKind::NODE_LITERAL,
                    sp,
                    NodeAs {
                        literal: LiteralData {
                            token_type: unsafe nd.as_data.literal.token_type,
                            raw: raw,
                            seg: unsafe nd.as_data.literal.seg,
                        },
                    },
                );
            },
            NODE_BOOL_TYPE => {
                return self.add(NodeKind::NODE_BOOL_TYPE, sp, NodeAs { single: SingleData { value: NODE_NONE } });
            },
            NODE_FIELD_TYPE => {
                let b = nd.as_data.single.value;
                let bi = self.binder_idx(b);
                if bi >= 0 {
                    return build_type_ast(self.pkg(), self.dst_mod, self.binders.at(bi as usize).base.ty, 0);
                }
                if self.field_for_node != NODE_NONE && self.src_ast().resolution_def(b).node == self.field_for_node {
                    return build_type_ast(self.pkg(), self.dst_mod, self.field_src_ty, 0);
                }
                return mk_ident(self.pkg(), self.dst_mod, "void");
            },
            NODE_FIELD_NAME => {
                let bi = self.binder_idx(nd.as_data.single.value);
                if bi >= 0 {
                    let nm = self.binders.at(bi as usize).base.name.clone();
                    return mk_ident(self.pkg(), self.dst_mod, &nm);
                }
                return mk_ident(self.pkg(), self.dst_mod, "_");
            },
            NODE_TYPE_PATH => {
                let tp = nd.as_data.type_path;
                let d = self.src_ast().resolution_def(id);
                let sub = self.lookup_gp(d);
                if sub != TYPE_NONE {
                    return build_type_ast(self.pkg(), self.dst_mod, sub, 0);
                }
                if self.self_src.node != NODE_NONE && d.module == self.self_src.module && d.node == self.self_src.node {
                    let mut is_self_inst = tp.args.len == 0;
                    if !is_self_inst && tp.args.len as i32 >= self.gn {
                        is_self_inst = true;
                        let sa = self.src_ast();
                        let mut k: i32 = 0;
                        for ai in 0..tp.args.len {
                            let an = unsafe sa.list(tp.args)[ai as usize];
                            if sa.at_const(an).kind == NodeKind::NODE_LIFETIME {
                                continue;
                            }
                            let ad = sa.resolution_def(an);
                            if k >= self.gn || ad.module != self.gp[k as usize].module || ad.node != self.gp[k as usize].node {
                                is_self_inst = false;
                                break;
                            }
                            k += 1;
                        }
                        if k != self.gn {
                            is_self_inst = false;
                        }
                    }
                    if is_self_inst {
                        let mut lts = Vector::<NodeId>::new();
                        let arg_ids = self.copy_list_ids(tp.args);
                        for ai in 0..arg_ids.len() {
                            if self.src_ast().at_const(arg_ids[ai]).kind == NodeKind::NODE_LIFETIME {
                                lts.push(self.clone_node(arg_ids[ai]));
                            }
                        }
                        let snm = def_name_str(self.pkg(), self.self_dst.module, self.self_dst.node);
                        return mk_type_path(self.pkg(), self.dst_mod, &snm, &lts, self.self_dst);
                    }
                }
                let parts = self.clone_list(tp.parts);
                let args = self.clone_list(tp.args);
                let nid = self.add(
                    NodeKind::NODE_TYPE_PATH,
                    sp,
                    NodeAs { type_path: TypePathData { parts: parts, args: args, head: tp.head } },
                );
                self.copy_res(id, nid);
                return nid;
            },
            NODE_POINTER_TYPE | NODE_REFERENCE_TYPE | NODE_SLICE_TYPE | NODE_DYN_TYPE => {
                let it = unsafe nd.as_data.indirect_type;
                let ty = self.clone_node(it.ty);
                let lt = self.clone_node(it.lifetime);
                return self.add(
                    nd.kind,
                    sp,
                    NodeAs { indirect_type: IndirectTypeData { ty: ty, qualifier: it.qualifier, lifetime: lt } },
                );
            },
            NODE_ARRAY_TYPE => {
                let at = nd.as_data.array_type;
                let elem = self.clone_node(at.element);
                let len = self.clone_node(at.length);
                return self.add(
                    NodeKind::NODE_ARRAY_TYPE,
                    sp,
                    NodeAs { array_type: ArrayTypeData { element: elem, length: len } },
                );
            },
            NODE_TUPLE_TYPE | NODE_TUPLE | NODE_ARRAY_LITERAL => {
                let al = unsafe nd.as_data.array_literal;
                let elems = self.clone_list(al.elements);
                return self.add(
                    nd.kind,
                    sp,
                    NodeAs { array_literal: ArrayLiteralData { elements: elems, repeat: al.repeat } },
                );
            },
            NODE_FUNCTION_TYPE => {
                let ft = unsafe nd.as_data.function_type;
                let ps = self.clone_list(ft.params);
                let rs = self.clone_list(ft.returns);
                return self.add(
                    NodeKind::NODE_FUNCTION_TYPE,
                    sp,
                    NodeAs { function_type: FunctionTypeData { params: ps, returns: rs, is_move: ft.is_move } },
                );
            },
            NODE_PATTERN_TYPE => {
                let pt = nd.as_data.pattern_type;
                let b = self.clone_node(pt.base);
                let pr = self.clone_node(pt.pattern);
                return self.add(
                    NodeKind::NODE_PATTERN_TYPE,
                    sp,
                    NodeAs { pattern_type: PatternTypeData { base: b, pattern: pr } },
                );
            },
            NODE_BLOCK => {
                let mut out_stmts = Vector::<NodeId>::new();
                self.clone_stmts_into(nd.as_data.block.statements, &mut out_stmts);
                let stmts = commit_vec(self.dst_ast(), &out_stmts);
                return self.add(NodeKind::NODE_BLOCK, sp, NodeAs { block: BlockData { statements: stmts } });
            },
            NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_SIZEOF | NODE_ALIGNOF | NODE_OLD => {
                let v = self.clone_node(nd.as_data.single.value);
                return self.add(
                    nd.kind,
                    sp,
                    NodeAs { single: SingleData { value: v, semi: unsafe nd.as_data.single.semi } },
                );
            },
            NODE_LET => {
                let ld = unsafe nd.as_data.let_stmt;
                let val = self.clone_node(ld.value);
                let ty = self.clone_node(ld.ty);
                let name = self.clone_node(ld.name);
                let nid = self.add(
                    NodeKind::NODE_LET,
                    sp,
                    NodeAs { let_stmt: LetData { name: name, ty: ty, value: val, is_mutable: ld.is_mutable } },
                );
                self.locals.insert(id, nid);
                if ld.ty != NODE_NONE {
                    let lt = self.eval_type_node(ld.ty);
                    if lt != TYPE_NONE {
                        self.local_tys.insert(nid, lt);
                    }
                }
                return nid;
            },
            NODE_RETURN => {
                let vs = self.clone_list(nd.as_data.return_stmt.values);
                return self.add(NodeKind::NODE_RETURN, sp, NodeAs { return_stmt: ReturnData { values: vs } });
            },
            NODE_IF => {
                let ifs = nd.as_data.if_stmt;
                if self.binders.len() != 0 {
                    let cv = self.eval_binder_cond(ifs.condition);
                    if cv == 1 {
                        return self.clone_node(ifs.then_branch);
                    }
                    if cv == 0 {
                        if ifs.else_branch != NODE_NONE {
                            return self.clone_node(ifs.else_branch);
                        }
                        return self.add(
                            NodeKind::NODE_BLOCK,
                            sp,
                            NodeAs { block: BlockData { statements: NodeList { start: 0, len: 0 } } },
                        );
                    }
                }
                let cond = self.clone_node(ifs.condition);
                let tb = self.clone_node(ifs.then_branch);
                let eb = self.clone_node(ifs.else_branch);
                return self.add(
                    NodeKind::NODE_IF,
                    sp,
                    NodeAs { if_stmt: IfData { condition: cond, then_branch: tb, else_branch: eb } },
                );
            },
            NODE_WHILE => {
                let w = unsafe nd.as_data.while_stmt;
                let cond = self.clone_node(w.condition);
                let body = self.clone_node(w.body);
                let lbl = self.copy_span(w.label);
                let nid = self.add(
                    NodeKind::NODE_WHILE,
                    sp,
                    NodeAs { while_stmt: WhileData { condition: cond, body: body, is_do: w.is_do, label: lbl } },
                );
                self.locals.insert(id, nid);
                return nid;
            },
            NODE_FOR | NODE_INLINE_FOR => {
                let fd = unsafe self.src_ast().ext(id).for_stmt;
                let iter = self.clone_node(fd.iterable);
                let binding = self.clone_node(fd.binding);
                let lbl = self.copy_span(fd.label);
                let nid = self.add_ext(
                    nd.kind,
                    sp,
                    NodeExt {
                        for_stmt: ForData {
                            binding: binding,
                            iterable: iter,
                            body: NODE_NONE,
                            label: lbl,
                            consumes: fd.consumes,
                        },
                    },
                );
                self.locals.insert(id, nid);
                let body = self.clone_node(fd.body);
                self.dst_ast().ext_mut(nid).for_stmt.body = body;
                return nid;
            },
            NODE_BREAK | NODE_CONTINUE => {
                let fl = nd.as_data.flow;
                let v = self.clone_node(fl.value);
                let lbl = self.copy_span(fl.label);
                let nid = self.add(nd.kind, sp, NodeAs { flow: FlowData { value: v, label: lbl } });
                self.copy_res(id, nid);
                return nid;
            },
            NODE_UNARY => {
                let u = unsafe nd.as_data.unary;
                let opd = self.clone_node(u.operand);
                return self.add(
                    NodeKind::NODE_UNARY,
                    sp,
                    NodeAs { unary: UnaryData { op: u.op, operand: opd, qualifier: u.qualifier } },
                );
            },
            NODE_BINARY | NODE_RANGE | NODE_ASSIGNMENT => {
                let b = unsafe nd.as_data.binary;
                let l = self.clone_node(b.left);
                let r = self.clone_node(b.right);
                return self.add(nd.kind, sp, NodeAs { binary: BinaryData { op: b.op, left: l, right: r } });
            },
            NODE_CAST => {
                let c = unsafe nd.as_data.cast;
                let e = self.clone_node(c.expression);
                let ty = self.clone_node(c.ty);
                return self.add(
                    NodeKind::NODE_CAST,
                    sp,
                    NodeAs { cast: CastData { expression: e, ty: ty, checked: c.checked } },
                );
            },
            NODE_INDEX => {
                let ix = nd.as_data.index;
                let ob = self.clone_node(ix.object);
                let idx = self.clone_node(ix.index);
                return self.add(NodeKind::NODE_INDEX, sp, NodeAs { index: IndexData { object: ob, index: idx } });
            },
            NODE_GENERIC_SPECIALIZATION => {
                let sx = nd.as_data.specialization;
                let e = self.clone_node(sx.expression);
                let ts = self.clone_list(sx.types);
                return self.add(
                    NodeKind::NODE_GENERIC_SPECIALIZATION,
                    sp,
                    NodeAs { specialization: SpecializationData { expression: e, types: ts } },
                );
            },
            NODE_MEMBER => {
                let md = unsafe nd.as_data.member;
                if !md.path && self.binders.len() != 0 {
                    let bi = self.binder_idx(md.object);
                    if bi >= 0 {
                        let mn = self.src_text(self.src_ast().at_const(md.member).as_data.name.text);
                        let b = self.binders.at(bi as usize);
                        let bname = b.base.name.clone();
                        let bidx = b.base.index;
                        let bvis = b.base.vis;
                        let bty = b.base.ty;
                        let sub0 = b.sub0_src_node;
                        let sub1 = b.sub1_src_node;
                        let has1 = b.has_sub1;
                        if mn.as_str() == "value" && sub0 != NODE_NONE {
                            return self.build_subject_member(sub0, &bname);
                        }
                        if mn.as_str() == "other" && has1 && sub1 != NODE_NONE {
                            return self.build_subject_member(sub1, &bname);
                        }
                        if mn.as_str() == "name" {
                            return mk_str_lit(self.pkg(), self.dst_mod, &bname);
                        }
                        if mn.as_str() == "index" {
                            return mk_int_lit(self.pkg(), self.dst_mod, bidx);
                        }
                        if mn.as_str() == "is_pub" {
                            return mk_bool_lit(self.pkg(), self.dst_mod, bvis == VIS_PUB);
                        }
                        if mn.as_str() == "size" {
                            let mut lsv = lay::Svc::new(self.p);
                            let lo = lsv.layout(self.dst_mod, bty);
                            lsv.free();
                            if lo.ok {
                                return mk_int_lit(self.pkg(), self.dst_mod, lo.size as i64);
                            }
                        }
                    }
                }
                let mut ob = NODE_NONE;
                if md.path {
                    let od = self.src_ast().resolution_def(md.object);
                    let sub = self.lookup_gp(od);
                    if sub != TYPE_NONE {
                        ob = build_type_ast(self.pkg(), self.dst_mod, sub, 0);
                    } else if self.self_src.node != NODE_NONE && od.module == self.self_src.module && od.node == self.self_src.node {
                        let snm = def_name_str(self.pkg(), self.self_dst.module, self.self_dst.node);
                        ob = mk_ident(self.pkg(), self.dst_mod, &snm);
                        let da = self.dst_ast();
                        da.grow_sidetables();
                        da.set_resolution_def(ob, self.self_dst);
                    } else {
                        ob = self.clone_node(md.object);
                    }
                } else {
                    ob = self.clone_node(md.object);
                }
                let mem = self.clone_node(md.member);
                let targs = self.clone_list(md.targs);
                let nid = self.add(
                    NodeKind::NODE_MEMBER,
                    sp,
                    NodeAs { member: MemberData { object: ob, member: mem, path: md.path, targs: targs } },
                );
                self.copy_res(id, nid);
                return nid;
            },
            NODE_CALL => {
                let cd = nd.as_data.call;
                if self.binders.len() != 0 && cd.args.len == 1 {
                    let cn = *self.src_ast().at_const(cd.callee);
                    if cn.kind == NodeKind::NODE_MEMBER && !unsafe cn.as_data.member.path && self.binder_idx(
                        cn.as_data.member.object,
                    ) >= 0 {
                        let gv = self.eval_binder_val(id);
                        if gv.kind == 1 {
                            return mk_bool_lit(self.pkg(), self.dst_mod, gv.b);
                        }
                        if gv.kind == 2 {
                            return mk_int_lit(self.pkg(), self.dst_mod, gv.i);
                        }
                        if gv.kind == 3 {
                            return mk_str_lit(self.pkg(), self.dst_mod, &gv.s);
                        }
                    }
                }
                let callee = self.clone_node(cd.callee);
                let args = self.clone_list(cd.args);
                return self.add(NodeKind::NODE_CALL, sp, NodeAs { call: CallData { callee: callee, args: args } });
            },
            NODE_STRUCT_INITIALIZER => {
                let si = nd.as_data.struct_initializer;
                let ty = self.clone_node(si.ty);
                let mut flat = Vector::<NodeId>::new();
                self.unroll_init_items(si.fields, &mut flat);
                let fl = commit_vec(self.dst_ast(), &flat);
                return self.add(
                    NodeKind::NODE_STRUCT_INITIALIZER,
                    sp,
                    NodeAs { struct_initializer: StructInitializerData { ty: ty, fields: fl } },
                );
            },
            NODE_FIELD_INITIALIZER => {
                let fi = nd.as_data.field_initializer;
                let nm = self.clone_node(fi.name);
                let val = self.clone_node(fi.value);
                return self.add(
                    NodeKind::NODE_FIELD_INITIALIZER,
                    sp,
                    NodeAs { field_initializer: FieldInitializerData { name: nm, value: val } },
                );
            },
            NODE_MATCH => {
                let m = nd.as_data.match_expr;
                let val = self.clone_node(m.value);
                let arms = self.clone_list(m.arms);
                return self.add(NodeKind::NODE_MATCH, sp, NodeAs { match_expr: MatchData { value: val, arms: arms } });
            },
            NODE_MATCH_ARM => {
                let ma = nd.as_data.match_arm;
                let pat = self.clone_node(ma.pattern);
                let gd = self.clone_node(ma.guard);
                let body = self.clone_node(ma.body);
                return self.add(
                    NodeKind::NODE_MATCH_ARM,
                    sp,
                    NodeAs { match_arm: MatchArmData { pattern: pat, guard: gd, body: body } },
                );
            },
            NODE_PATTERN_WILDCARD | NODE_PATTERN_LITERAL | NODE_PATTERN_NAME | NODE_PATTERN_TUPLE | NODE_PATTERN_STRUCT | NODE_PATTERN_FIELD | NODE_PATTERN_OR => {
                let pd = nd.as_data.pattern;
                let nm = self.clone_node(pd.name);
                let qual = self.clone_node(pd.qual);
                let ch = self.clone_list(pd.children);
                let nid = self.add(nd.kind, sp, NodeAs { pattern: PatternData { name: nm, children: ch, qual: qual } });
                if nd.kind == NodeKind::NODE_PATTERN_NAME {
                    self.locals.insert(id, nid);
                }
                self.copy_res(id, nid);
                return nid;
            },
            NODE_PATTERN_RANGE => {
                let pr = unsafe nd.as_data.pattern_range;
                let lo = self.clone_node(pr.start);
                let hi = self.clone_node(pr.end);
                return self.add(
                    NodeKind::NODE_PATTERN_RANGE,
                    sp,
                    NodeAs { pattern_range: PatternRangeData { start: lo, end: hi, inclusive: pr.inclusive } },
                );
            },
            NODE_PARAMETER => {
                let pr = unsafe nd.as_data.parameter;
                let nm = self.clone_node(pr.name);
                let ty = self.clone_node(pr.ty);
                let nid = self.add(
                    NodeKind::NODE_PARAMETER,
                    sp,
                    NodeAs { parameter: ParameterData { name: nm, ty: ty, is_mutable: pr.is_mutable } },
                );
                self.locals.insert(id, nid);
                let pt = self.eval_type_node(pr.ty);
                if pt != TYPE_NONE {
                    self.local_tys.insert(nid, pt);
                }
                return nid;
            },
            NODE_GENERIC_PARAM => {
                let gp = unsafe self.src_ast().ext(id).generic_param;
                let nm = self.clone_node(gp.name);
                let bnds = self.clone_list(gp.bounds);
                let dty = self.clone_node(gp.default_type);
                let cty = self.clone_node(gp.const_type);
                let nid = self.add_ext(
                    NodeKind::NODE_GENERIC_PARAM,
                    sp,
                    NodeExt {
                        generic_param: GenericParamData {
                            name: nm,
                            bounds: bnds,
                            default_type: dty,
                            const_type: cty,
                            is_const: gp.is_const,
                            is_lifetime: gp.is_lifetime,
                        },
                    },
                );
                self.locals.insert(id, nid);
                return nid;
            },
            NODE_WHERE_PREDICATE => {
                let wp = nd.as_data.where_predicate;
                let ty = self.clone_node(wp.ty);
                let bnds = self.clone_list(wp.bounds);
                return self.add(
                    NodeKind::NODE_WHERE_PREDICATE,
                    sp,
                    NodeAs { where_predicate: WherePredicateData { ty: ty, bounds: bnds } },
                );
            },
            NODE_CLOSURE => {
                let cl = unsafe self.src_ast().ext(id).closure;
                let ps = self.clone_list(cl.params);
                let rs = self.clone_list(cl.returns);
                let caps = self.clone_list(cl.captures);
                let body = self.clone_node(cl.body);
                return self.add_ext(
                    NodeKind::NODE_CLOSURE,
                    sp,
                    NodeExt {
                        closure: ClosureData {
                            params: ps,
                            returns: rs,
                            body: body,
                            expr_body: cl.expr_body,
                            ret_infer: cl.ret_infer,
                            captures: caps,
                            mut_caps: cl.mut_caps,
                            ref_caps: cl.ref_caps,
                            own_mut: cl.own_mut,
                        },
                    },
                );
            },
            NODE_CONST => {
                let cd = unsafe nd.as_data.const_def;
                let nm = self.clone_node(cd.name);
                let ty = self.clone_node(cd.ty);
                let val = self.clone_node(cd.value);
                let nid = self.add(
                    NodeKind::NODE_CONST,
                    sp,
                    NodeAs {
                        const_def: ConstData {
                            name: nm,
                            ty: ty,
                            value: val,
                            vis: cd.vis,
                            is_static_mut: cd.is_static_mut,
                            is_local: cd.is_local,
                            is_extern: cd.is_extern,
                            c_macro: cd.c_macro,
                        },
                    },
                );
                self.locals.insert(id, nid);
                return nid;
            },
            NODE_TYPE_ALIAS => {
                let ta = nd.as_data.type_alias;
                let nm = self.clone_node(ta.name);
                let gens = self.clone_list(ta.generics);
                let ty = self.clone_node(ta.ty);
                let nid = self.add(
                    NodeKind::NODE_TYPE_ALIAS,
                    sp,
                    NodeAs { type_alias: TypeAliasData { name: nm, generics: gens, ty: ty, vis: ta.vis } },
                );
                self.locals.insert(id, nid);
                return nid;
            },
            NODE_FUNCTION => {
                let fd = self.src_ast().ext(id).function;
                let lts = self.clone_list(self.src_ast().lifetimes_of(id));
                let gens = self.clone_list(fd.generics);
                let nm = self.clone_node(fd.name);
                let ps = self.clone_list(fd.params);
                let rs = self.clone_list(fd.returns);
                let wc = self.clone_list(fd.where_clause);
                let saved_sink = self.dst_ast().sink_body;
                self.dst_ast().sink_body = true;
                let body = self.clone_node(fd.body);
                self.dst_ast().sink_body = saved_sink;
                let nid = self.add_ext(
                    NodeKind::NODE_FUNCTION,
                    sp,
                    NodeExt {
                        function: FunctionData {
                            name: nm,
                            generics: gens,
                            params: ps,
                            returns: rs,
                            where_clause: wc,
                            body: body,
                            vis: fd.vis,
                            flags: fd.flags,
                        },
                    },
                );
                if lts.len != 0 {
                    self.dst_ast().set_lifetimes(nid, lts);
                }
                self.copy_attrs_of(id, nid);
                return nid;
            },
            _ => {
                return NODE_NONE;
            },
        }
    }
}

fn subst_pub_ty(p: &mut loader::Package, t: TypeId, gp: *const DefId, ga: *const TypeId, gn: i32) TypeId {
    if t == TYPE_NONE || t == TYPE_ERROR || gn <= 0 {
        return t;
    }
    let y = tt_get(p, t);
    if y.concrete {
        return t;
    }
    if y.kind == TypeKind::TYPE_GENERIC {
        for k in 0..gn {
            let g0 = unsafe gp[k as usize];
            if g0.module == y.module && g0.node == y.as_data.decl {
                return unsafe ga[k as usize];
            }
        }
        return t;
    }
    if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
        let ne = subst_pub_ty(p, y.as_data.elem, gp, ga, gn);
        if ne == y.as_data.elem {
            return t;
        }
        let mut ny = y;
        ny.as_data.elem = ne;
        ny.concrete = tt_get(p, ne).concrete;
        return p.tt.deref_mut().get_mut().intern_g(ny);
    }
    if y.arr_like() {
        let ne = subst_pub_ty(p, y.as_data.arr.elem, gp, ga, gn);
        let nl = pick(y.arr_sym(), subst_pub_ty(p, y.as_data.arr.len, gp, ga, gn), y.as_data.arr.len);
        if ne == y.as_data.arr.elem && nl == y.as_data.arr.len {
            return t;
        }
        if y.arr_sym() {
            return p.tt.deref_mut().get_mut().intern_array_g(y.kind, ne, nl);
        }
        let mut ny = y;
        ny.as_data.arr.elem = ne;
        ny.concrete = tt_get(p, ne).concrete;
        return p.tt.deref_mut().get_mut().intern_g(ny);
    }
    if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_ASSOC {
        let it = tt_inst(p, y.as_data.inst);
        let mut na = [TYPE_NONE; 8];
        let mut chg = false;
        for k in 0..it.n {
            let a0 = unsafe it.args[k as usize];
            let a1 = subst_pub_ty(p, a0, gp, ga, gn);
            na[k as usize] = a1;
            chg = chg || a1 != a0;
        }
        if !chg {
            return t;
        }
        let g = p.tt.deref_mut().get_mut();
        if y.kind == TypeKind::TYPE_INSTANCE {
            return g.intern_instance_g(it.module, it.decl, &na[0], it.n);
        }
        if y.kind == TypeKind::TYPE_DYN {
            return g.intern_dyn_g(it.module, it.decl, &na[0], it.n, y.qualifier);
        }
        return g.intern_assoc_g(it.module, it.decl, &na[0], it.n);
    }
    if y.kind == TypeKind::TYPE_FUNCTION && y.fn_sig() {
        let mut nit = tt_inst(p, y.as_data.inst);
        let mut chg = false;
        for k in 0..nit.n {
            let a0 = unsafe nit.args[k as usize];
            let a1 = subst_pub_ty(p, a0, gp, ga, gn);
            unsafe nit.args[k as usize] = a1;
            chg = chg || a1 != a0;
        }
        if !chg {
            return t;
        }
        return p.tt.deref_mut().get_mut().intern_sig_g(&nit, y.qualifier);
    }
    return t;
}

fn deep_remap_ty(p: &mut loader::Package, t: TypeId, memo: &mut Map<TypeId, TypeId>) TypeId {
    if t == TYPE_NONE || t == TYPE_ERROR {
        return t;
    }
    if let Some(v) = memo.get(&t) {
        return *v;
    }
    let direct = p.gen_ty_of(t);
    if direct != TYPE_NONE {
        memo.insert(t, direct);
        return direct;
    }
    let y = tt_get(p, t);
    let mut res = t;
    if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
        let ne = deep_remap_ty(p, y.as_data.elem, memo);
        if ne != y.as_data.elem {
            let mut ny = y;
            ny.as_data.elem = ne;
            res = p.tt.deref_mut().get_mut().intern_g(ny);
        }
    } else if y.arr_like() {
        let ne = deep_remap_ty(p, y.as_data.arr.elem, memo);
        let nl = pick(y.arr_sym(), deep_remap_ty(p, y.as_data.arr.len, memo), y.as_data.arr.len);
        if ne != y.as_data.arr.elem || nl != y.as_data.arr.len {
            if y.arr_sym() {
                res = p.tt.deref_mut().get_mut().intern_array_g(y.kind, ne, nl);
            } else {
                let mut ny = y;
                ny.as_data.arr.elem = ne;
                res = p.tt.deref_mut().get_mut().intern_g(ny);
            }
        }
    } else if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_ASSOC {
        let it = tt_inst(p, y.as_data.inst);
        let mut na = [TYPE_NONE; 8];
        let mut chg = false;
        for k in 0..it.n {
            let a0 = unsafe it.args[k as usize];
            let a1 = deep_remap_ty(p, a0, memo);
            na[k as usize] = a1;
            chg = chg || a1 != a0;
        }
        if chg {
            let g = p.tt.deref_mut().get_mut();
            res = if y.kind == TypeKind::TYPE_INSTANCE {
                g.intern_instance_g(it.module, it.decl, &na[0], it.n)
            } else if y.kind == TypeKind::TYPE_DYN {
                g.intern_dyn_g(it.module, it.decl, &na[0], it.n, y.qualifier)
            } else {
                g.intern_assoc_g(it.module, it.decl, &na[0], it.n)
            };
            let direct2 = p.gen_ty_of(res);
            if direct2 != TYPE_NONE {
                res = direct2;
            }
        }
    } else if y.kind == TypeKind::TYPE_FUNCTION && y.fn_sig() {
        let mut nit = tt_inst(p, y.as_data.inst);
        let mut chg = false;
        for k in 0..nit.n {
            let a0 = unsafe nit.args[k as usize];
            let a1 = deep_remap_ty(p, a0, memo);
            unsafe nit.args[k as usize] = a1;
            chg = chg || a1 != a0;
        }
        if chg {
            res = p.tt.deref_mut().get_mut().intern_sig_g(&nit, y.qualifier);
        }
    } else if y.kind == TypeKind::TYPE_FIELD_PROJECTION {
        let no = deep_remap_ty(p, y.as_data.proj.owner, memo);
        if no != y.as_data.proj.owner {
            let mut ny = y;
            ny.as_data.proj.owner = no;
            res = p.tt.deref_mut().get_mut().intern_g(ny);
        }
    }
    memo.insert(t, res);
    return res;
}

fn pick_home_mod(p: &loader::Package, orig_ty: TypeId) ModuleId {
    let rm = p.root_module as ModuleId;
    let y = tt_get(p, orig_ty);
    if y.kind == TypeKind::TYPE_INSTANCE {
        let it = tt_inst(p, y.as_data.inst);
        let h = p.instance_home_in(rm, &it);
        if is_user_mod(p, h) {
            return h;
        }
        return pick(is_user_mod(p, it.module), it.module, rm);
    }
    return pick(is_user_mod(p, y.module), y.module, rm);
}

fn type_ast_has_lifetime(a: &Ast, id: NodeId) bool {
    if id == NODE_NONE || !a.valid(id) {
        return false;
    }
    let nd = *a.at_const(id);
    switch nd.kind {
        NODE_LIFETIME => {
            return true;
        },
        NODE_REFERENCE_TYPE | NODE_SLICE_TYPE | NODE_POINTER_TYPE | NODE_DYN_TYPE => {
            return nd.as_data.indirect_type.lifetime != NODE_NONE || type_ast_has_lifetime(
                a,
                nd.as_data.indirect_type.ty,
            );
        },
        NODE_ARRAY_TYPE => {
            return type_ast_has_lifetime(a, nd.as_data.array_type.element);
        },
        NODE_TYPE_PATH | NODE_TUPLE_TYPE => {
            let ls = pick(
                nd.kind == NodeKind::NODE_TYPE_PATH,
                nd.as_data.type_path.args,
                nd.as_data.array_literal.elements,
            );
            for i in 0..ls.len {
                if type_ast_has_lifetime(a, unsafe a.list(ls)[i as usize]) {
                    return true;
                }
            }
            return false;
        },
        NODE_FUNCTION_TYPE => {
            let ft = unsafe nd.as_data.function_type;
            for i in 0..ft.params.len {
                if type_ast_has_lifetime(a, unsafe a.list(ft.params)[i as usize]) {
                    return true;
                }
            }
            for i in 0..ft.returns.len {
                if type_ast_has_lifetime(a, unsafe a.list(ft.returns)[i as usize]) {
                    return true;
                }
            }
            return false;
        },
        _ => {
            return false;
        },
    }
}

fn flush_errs(p: &loader::Package, m: ModuleId, errs: &mut diag::Errors, first_err: *mut String) bool {
    if !errs.has_errors() {
        return true;
    }
    errs.finalize(&p.modules[m as usize].source, &p.modules[m as usize].file);
    errs.log();
    if first_err != null && unsafe (*first_err).len() == 0 && errs.rendered_errors.len() != 0 {
        unsafe *first_err = errs.rendered_errors.at(0).clone();
    }
    return false;
}

fn append_top_item(p: &mut loader::Package, m: ModuleId, item: NodeId) {
    let ast = p.modules[m as usize].ast.get_mut();
    let root = ast.root;
    let old = ast.at_const(root).as_data.program.items;
    let saved_sink = ast.sink_body;
    ast.sink_body = false;
    let mk = ast.mark();
    for i in 0..old.len {
        ast.push(unsafe ast.list(old)[i as usize]);
    }
    ast.push(item);
    ast.at(root).as_data.program.items = ast.commit(mk);
    ast.sink_body = saved_sink;
}

fn collect_gen_tmpl_exts(p: &mut loader::Package) Vector<DefId> {
    let mut exts = Vector::<DefId>::new();
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast {
            continue;
        }
        let a = p.modules[m].ast.get_ref();
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let id = unsafe a.list(items)[i as usize];
            if a.at_const(id).kind != NodeKind::NODE_EXTEND {
                continue;
            }
            let td = a.resolution_def(a.ext(id).extend_def.target_type);
            if td.node == NODE_NONE {
                continue;
            }
            let ta = p.module_ast_const(td.module);
            if unsafe (*ta).at_const(td.node).kind == NodeKind::NODE_STRUCT && unsafe (*ta).ext(td.node).aggregate.is_generative {
                p.gen_tmpl_exts.insert(m as u64 << 32 | id as u64);
                exts.push(DefId { module: m as ModuleId, node: id });
            }
        }
    }
    return exts;
}

fn mono_target_def(a: &Ast, node: NodeId) DefId {
    if let Some(ci_v) = a.call_info.get(&node) {
        return DefId { module: (*ci_v >> 40) as ModuleId, node: (*ci_v >> 8 & 0xFFFFFFFFu64) as NodeId };
    }
    return a.resolution_def(node);
}

const fn clear_mono_slot(a: &mut Ast, node: NodeId) {
    if (node & NODE_BODY) != 0 {
        let k = (node & NODE_BODY_MASK) as usize;
        if k < a.b.mono_at.len() {
            a.b.mono_at[k] = 0;
        }
    } else if node as usize < a.mono_at.len() {
        a.mono_at[node as usize] = 0;
    }
}

fn discover_transitive(p: &mut loader::Package, visited_mono: &mut Set<u64>) {
    let mut work_def = Vector::<DefId>::new();
    let mut work_mu = Vector::<MonoUse>::new();
    for m in 0..p.modules.len() {
        if !is_user_mod(p, m as ModuleId) {
            continue;
        }
        let a = p.modules[m].ast.get_ref();
        for i in 0..a.mono.len() {
            let u = *a.mono.at(i);
            if u.n == 0 {
                continue;
            }
            let tgt = mono_target_def(a, u.node);
            if tgt.node == NODE_NONE {
                continue;
            }
            let mut concrete = true;
            let mut h: u64 = (tgt.module as u64).wrapping_mul(1099511628211u64) ^ tgt.node as u64;
            for k in 0..u.n {
                let arg = unsafe u.args[k as usize];
                if arg == TYPE_NONE || !tt_get(p, arg).concrete {
                    concrete = false;
                    break;
                }
                h = (h ^ arg as u64).wrapping_mul(1099511628211u64);
            }
            if concrete && !visited_mono.contains(&h) {
                visited_mono.insert(h);
                work_def.push(tgt);
                work_mu.push(u);
            }
        }
    }
    for wi in 0..work_mu.len() {
        let tgt = *work_def.at(wi);
        let u = *work_mu.at(wi);
        if tgt.module as usize >= p.modules.len() || !p.modules[tgt.module as usize].has_ast {
            continue;
        }
        let mut gp_nodes: [NodeId; 8] = [NODE_NONE; 8];
        let ng = p.modules[tgt.module as usize].ast.get_ref().fn_enclosing_generics(tgt.node, &mut gp_nodes[0]);
        if ng == 0 {
            continue;
        }
        let mut gp = [DefId { module: 0, node: NODE_NONE }; 8];
        let mut ga = [TYPE_NONE; 8];
        let mut gn: i32 = 0;
        while gn < ng as i32 && gn < u.n as i32 && gn < 8 {
            gp[gn as usize] = DefId { module: tgt.module, node: gp_nodes[gn as usize] };
            ga[gn as usize] = unsafe u.args[gn as usize];
            gn += 1;
        }
        let mut tys = Vector::<TypeId>::new();
        {
            let ca = p.modules[tgt.module as usize].ast.get_ref();
            for i in 0..ca.types.len() {
                let t = *ca.types.at(i);
                if t != TYPE_NONE && !tt_get(p, t).concrete {
                    tys.push(t);
                }
            }
            for i in 0..ca.b.types.len() {
                let t = *ca.b.types.at(i);
                if t != TYPE_NONE && !tt_get(p, t).concrete {
                    tys.push(t);
                }
            }
        }
        for i in 0..tys.len() {
            let _ = subst_pub_ty(p, tys[i], &gp[0], &ga[0], gn);
        }
    }
}

fn discover_new_gen_tys(p: &loader::Package) Vector<TypeId> {
    let mut found = Vector::<TypeId>::new();
    let g = p.tt.deref().get_ref();
    for tid in 1..g.len() {
        let t = tid as TypeId;
        if p.gen_ty_of(t) != TYPE_NONE {
            continue;
        }
        let y = *g.at(tid);
        if y.kind == TypeKind::TYPE_INSTANCE && y.concrete {
            let it = *g.instance(y.as_data.inst as usize);
            let da = p.module_ast_const(it.module);
            if unsafe (*da).at_const(it.decl).kind == NodeKind::NODE_STRUCT && unsafe (*da).ext(it.decl).aggregate.is_generative {
                found.push(t);
            }
        } else if y.kind == TypeKind::TYPE_STRUCT {
            let da = p.module_ast_const(y.module);
            if unsafe (*da).at_const(y.as_data.decl).kind == NodeKind::NODE_STRUCT && unsafe (*da).ext(y.as_data.decl).aggregate.is_generative && unsafe (*da).ext(
                y.as_data.decl,
            ).aggregate.generics.len == 0 {
                found.push(t);
            }
        }
    }
    let mut keys = Vector::<String>::with_capacity(found.len());
    for i in 0..found.len() {
        keys.push(canon_ty_str(p, found[i]));
    }
    for i in 1..found.len() {
        let vt = found[i];
        let vk = keys[i].clone();
        let mut j = i;
        while j > 0 && vk.as_str() < keys[j - 1].as_str() {
            found.set(j, found[j - 1]);
            keys.set(j, keys[j - 1].clone());
            j -= 1;
        }
        found.set(j, vt);
        keys.set(j, vk);
    }
    return found;
}

struct PendingCheck {
    home_mod: ModuleId,
    node: NodeId,
    origin_mod: ModuleId,
    inst_label: String,
}

// Unroll concrete user struct literals containing `NODE_FIELD_FOR`/`NODE_FIELD_IF` in place.
fn unroll_user_struct_lits(
    p: &mut loader::Package,
    unrolled: &mut Set<u64>,
    modified_mods: &mut Set<ModuleId>,
    recheck_items: &mut Vector<PendingCheck>,
) bool {
    let mut any = false;
    for m in 0..p.modules.len() {
        if !is_user_mod(p, m as ModuleId) || !p.modules[m].ast.get_ref().has_gen_syntax {
            continue;
        }
        // Single pass over the module's AST to collect struct initializers with `NODE_FIELD_FOR`/`NODE_FIELD_IF`.
        let mut mod_inits = Vector::<NodeId>::new();
        let mut items = Vector::<NodeId>::new();
        {
            let a = p.modules[m].ast.get_ref();
            let nb = a.nodes.len();
            for k in 0..a.nnodes() {
                let nid = Ast::nth_id_n(nb, k);
                if a.at_const(nid).kind != NodeKind::NODE_STRUCT_INITIALIZER {
                    continue;
                }
                let fs = a.at_const(nid).as_data.struct_initializer.fields;
                for j in 0..fs.len {
                    let fk = a.at_const(unsafe a.list(fs)[j as usize]).kind;
                    if fk == NodeKind::NODE_FIELD_FOR || fk == NodeKind::NODE_FIELD_IF {
                        mod_inits.push(nid);
                        break;
                    }
                }
            }
            if mod_inits.len() == 0 {
                continue;
            }
            let top = a.at_const(a.root).as_data.program.items;
            for i in 0..top.len {
                let id = unsafe a.list(top)[i as usize];
                let k = a.at_const(id).kind;
                if k == NodeKind::NODE_FUNCTION && a.ext(id).function.generics.len == 0 && a.ext(id).function.body != NODE_NONE {
                    items.push(id);
                } else if k == NodeKind::NODE_CONST {
                    items.push(id);
                } else if k == NodeKind::NODE_EXTEND && !p.is_gen_tmpl_ext(m as ModuleId, id) && a.ext(id).extend_def.generics.len == 0 {
                    let eits = a.ext(id).extend_def.items;
                    for j in 0..eits.len {
                        let mid = unsafe a.list(eits)[j as usize];
                        if a.at_const(mid).kind == NodeKind::NODE_FUNCTION && a.ext(mid).function.generics.len == 0 && a.ext(
                            mid,
                        ).function.body != NODE_NONE {
                            items.push(mid);
                        }
                    }
                }
            }
        }
        for ii in 0..items.len() {
            let item = items[ii];
            let key = m as u64 << 32 | item as u64;
            if unrolled.contains(&key) {
                continue;
            }
            let mut inits = Vector::<NodeId>::new();
            {
                let a = p.modules[m].ast.get_ref();
                let isp = a.at_const(item).span;
                for k in 0..mod_inits.len() {
                    let nsp = a.at_const(mod_inits[k]).span;
                    if nsp.start >= isp.start && nsp.end <= isp.end {
                        inits.push(mod_inits[k]);
                    }
                }
            }
            if inits.len() == 0 {
                continue;
            }
            unrolled.insert(key);
            let p_ptr = p as *mut loader::Package;
            let mut cloner = GenCloner::new(p_ptr, m as ModuleId, m as ModuleId);
            for k in 0..inits.len() {
                let nid = inits[k];
                let old_fs = p.modules[m].ast.get_ref().at_const(nid).as_data.struct_initializer.fields;
                let saved_sink = p.modules[m].ast.get_ref().sink_body;
                p.modules[m].ast.get_mut().sink_body = Ast::in_body(nid);
                let mut flat = Vector::<NodeId>::new();
                cloner.unroll_init_items(old_fs, &mut flat);
                let ast = p.modules[m].ast.get_mut();
                let nl = commit_vec(ast, &flat);
                ast.at(nid).as_data.struct_initializer.fields = nl;
                ast.sink_body = saved_sink;
                ast.grow_sidetables();
            }
            modified_mods.insert(m as ModuleId);
            let cont = p.modules[m].ast.get_ref().container_of(item);
            let check_node = if cont != NODE_NONE && p.modules[m].ast.get_ref().at_const(cont).kind == NodeKind::NODE_EXTEND {
                cont
            } else {
                item
            };
            recheck_items.push(
                PendingCheck {
                    home_mod: m as ModuleId,
                    node: check_node,
                    origin_mod: 0xFFFF,
                    inst_label: String::new(),
                },
            );
            any = true;
        }
    }
    return any;
}

const fn strip_ref_ptr(p: &loader::Package, t0: TypeId) TypeId {
    let mut t = t0;
    while t != TYPE_NONE && t != TYPE_ERROR {
        let y = tt_get(p, t);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            t = y.as_data.elem;
        } else {
            break;
        }
    }
    return t;
}

fn orig_ty_from_mu(p: &mut loader::Package, td: DefId, mu_p: *const MonoUse) TypeId {
    if td.node == NODE_NONE || mu_p == null {
        return TYPE_NONE;
    }
    let mu = unsafe *mu_p;
    let ng = unsafe (*p.module_ast_const(td.module)).ext(td.node).aggregate.generics.len;
    if ng == 0 {
        return p.tt.deref_mut().get_mut().intern_g(
            Ty { kind: TYPE_STRUCT, qualifier: 0, concrete: true, module: td.module, as_data: TyAs { decl: td.node } },
        );
    }
    if mu.n >= ng as u8 {
        let mut ta = [TYPE_NONE; 8];
        for ai in 0..ng {
            let arg = unsafe mu.args[ai as usize];
            if arg == TYPE_NONE || !tt_get(p, arg).concrete {
                return TYPE_NONE;
            }
            ta[ai as usize] = arg;
        }
        return p.tt.deref_mut().get_mut().intern_instance_g(td.module, td.node, &ta[0], ng as u8);
    }
    return TYPE_NONE;
}

fn gen_ty_if_known(p: &loader::Package, raw: TypeId) TypeId {
    let t = strip_ref_ptr(p, raw);
    return pick(t != TYPE_NONE && p.gen_ty_of(t) != TYPE_NONE, t, TYPE_NONE);
}

fn rewrite_package(p: &mut loader::Package, synth_fields: &Map<TypeId, Vector<DefId>>) {
    let mut ty_memo = Map::<TypeId, TypeId>::new();
    for m in 0..p.modules.len() {
        if !is_user_mod(p, m as ModuleId) {
            continue;
        }
        // 1. Collect concrete calls and operator methods targeting template extends BEFORE remapping `Ast.types`.
        let n_ci_nodes = p.modules[m].ast.get_ref().nnodes();
        let nb = p.modules[m].ast.get_ref().nodes.len();
        let mut call_fixes = Vector::<(NodeId, DefId, u8)>::new();
        let mut op_fixes = Vector::<(NodeId, DefId)>::new();
        let mut redir_mono = Map::<NodeId, DefId>::new();
        for k in 0..n_ci_nodes {
            let nid = Ast::nth_id_n(nb, k);
            let ast_r = p.modules[m].ast.get_ref();
            let nk = ast_r.at_const(nid).kind;
            if let Some(ov) = ast_r.op_method.get(&nid) {
                let fmod = (*ov >> 32) as ModuleId;
                let fdecl = (*ov & 0xFFFFFFFFu64) as NodeId;
                let ext = unsafe (*p.module_ast_const(fmod)).container_of(fdecl);
                if ext != NODE_NONE && p.is_gen_tmpl_ext(fmod, ext) {
                    let sub = if nk == NodeKind::NODE_BINARY {
                        ast_r.at_const(nid).as_data.binary.left
                    } else if nk == NodeKind::NODE_UNARY {
                        ast_r.at_const(nid).as_data.unary.operand
                    } else if nk == NodeKind::NODE_INDEX {
                        ast_r.at_const(nid).as_data.index.object
                    } else {
                        NODE_NONE
                    };
                    let oty = pick(sub != NODE_NONE, strip_ref_ptr(p, ast_r.type_of(sub)), TYPE_NONE);
                    if oty != TYPE_NONE {
                        let sfn = p.gen_fn_of(fmod, fdecl, oty);
                        if sfn.node != NODE_NONE {
                            op_fixes.push((nid, sfn));
                            redir_mono.insert(nid, sfn);
                        }
                    }
                }
            }
            if nk != NodeKind::NODE_CALL {
                continue;
            }
            if let Some(ci_v) = ast_r.call_info.get(&nid) {
                let fmod = (*ci_v >> 40) as ModuleId;
                let fdecl = (*ci_v >> 8 & 0xFFFFFFFFu64) as NodeId;
                let skip = (*ci_v & 0xFFu64) as u8;
                let fa = p.module_ast_const(fmod);
                let ext = unsafe (*fa).container_of(fdecl);
                if ext == NODE_NONE || !p.is_gen_tmpl_ext(fmod, ext) {
                    continue;
                }
                let td = unsafe (*fa).resolution_def((*fa).ext(ext).extend_def.target_type);
                let callee = ast_r.at_const(nid).as_data.call.callee;
                let cn = *ast_r.at_const(callee);
                let mut orig_ty = orig_ty_from_mu(p, td, ast_r.type_args(nid));
                if orig_ty == TYPE_NONE {
                    orig_ty = orig_ty_from_mu(p, td, ast_r.type_args(callee));
                }
                if orig_ty == TYPE_NONE && cn.kind == NodeKind::NODE_MEMBER {
                    let ob = cn.as_data.member.object;
                    if unsafe cn.as_data.member.path {
                        orig_ty = orig_ty_from_mu(p, td, ast_r.type_args(ob));
                        if orig_ty == TYPE_NONE {
                            let mut rq = ob;
                            if ast_r.at_const(rq).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                                orig_ty = gen_ty_if_known(p, ast_r.type_of(rq));
                                rq = ast_r.at_const(rq).as_data.specialization.expression;
                            }
                            if orig_ty == TYPE_NONE {
                                orig_ty = gen_ty_if_known(p, ast_r.type_of(rq));
                            }
                        }
                    } else {
                        orig_ty = gen_ty_if_known(p, ast_r.type_of(ob));
                    }
                }
                if orig_ty == TYPE_NONE && cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                    let inner = cn.as_data.specialization.expression;
                    orig_ty = orig_ty_from_mu(p, td, ast_r.type_args(inner));
                    if orig_ty == TYPE_NONE && ast_r.at_const(inner).kind == NodeKind::NODE_MEMBER {
                        orig_ty = gen_ty_if_known(p, ast_r.type_of(ast_r.at_const(inner).as_data.member.object));
                    }
                }
                if orig_ty == TYPE_NONE && td.node != NODE_NONE && unsafe (*p.module_ast_const(td.module)).ext(td.node).aggregate.generics.len == 0 {
                    orig_ty = p.tt.deref_mut().get_mut().intern_g(
                        Ty {
                            kind: TYPE_STRUCT,
                            qualifier: 0,
                            concrete: true,
                            module: td.module,
                            as_data: TyAs { decl: td.node },
                        },
                    );
                }
                if orig_ty != TYPE_NONE {
                    let sfn = p.gen_fn_of(fmod, fdecl, orig_ty);
                    if sfn.node != NODE_NONE {
                        call_fixes.push((nid, sfn, skip));
                        redir_mono.insert(nid, sfn);
                        redir_mono.insert(callee, sfn);
                        if cn.kind == NodeKind::NODE_MEMBER && unsafe cn.as_data.member.path {
                            redir_mono.insert(cn.as_data.member.object, sfn);
                        } else if cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                            let inner = cn.as_data.specialization.expression;
                            redir_mono.insert(inner, sfn);
                            if ast_r.at_const(inner).kind == NodeKind::NODE_MEMBER && unsafe ast_r.at_const(inner).as_data.member.path {
                                redir_mono.insert(ast_r.at_const(inner).as_data.member.object, sfn);
                            }
                        }
                    }
                }
            }
        }
        for oi in 0..op_fixes.len() {
            let (nid, sfn) = *op_fixes.at(oi);
            p.modules[m].ast.get_mut().op_method.insert(nid, sfn.module as u64 << 32 | sfn.node as u64);
        }
        for ci in 0..call_fixes.len() {
            let (nid, sfn, skip) = *call_fixes.at(ci);
            let ast = p.modules[m].ast.get_mut();
            ast.call_info.insert(nid, sfn.module as u64 << 40 | sfn.node as u64 << 8 | skip as u64);
            let callee = ast.at_const(nid).as_data.call.callee;
            let cn = *ast.at_const(callee);
            if cn.kind == NodeKind::NODE_MEMBER {
                if unsafe cn.as_data.member.path {
                    ast.set_resolution_def(callee, sfn);
                }
                ast.set_resolution_def(cn.as_data.member.member, sfn);
            } else if cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                let inner = cn.as_data.specialization.expression;
                ast.set_resolution_def(callee, sfn);
                ast.set_resolution_def(inner, sfn);
                if ast.at_const(inner).kind == NodeKind::NODE_MEMBER {
                    ast.set_resolution_def(ast.at_const(inner).as_data.member.member, sfn);
                }
            } else {
                ast.set_resolution_def(callee, sfn);
            }
        }
        // 2. Deep-remap `Ast.types` and `Ast.b.types`.
        for i in 0..p.modules[m].ast.get_ref().types.len() {
            let t0 = *p.modules[m].ast.get_ref().types.at(i);
            if t0 != TYPE_NONE {
                let t1 = deep_remap_ty(p, t0, &mut ty_memo);
                if t1 != t0 {
                    p.modules[m].ast.get_mut().types.set(i, t1);
                }
            }
        }
        for i in 0..p.modules[m].ast.get_ref().b.types.len() {
            let t0 = *p.modules[m].ast.get_ref().b.types.at(i);
            if t0 != TYPE_NONE {
                let t1 = deep_remap_ty(p, t0, &mut ty_memo);
                if t1 != t0 {
                    p.modules[m].ast.get_mut().b.types.set(i, t1);
                }
            }
        }
        // 3. Rewrite `Ast.gen_field_refs`, `NODE_STRUCT_INITIALIZER`, and `NODE_PATTERN_STRUCT` resolutions.
        for i in 0..p.modules[m].ast.get_ref().gen_field_refs.len() {
            let gfr = *p.modules[m].ast.get_ref().gen_field_refs.at(i);
            if let Some(fvec) = synth_fields.get(&gfr.inst_ty) {
                if gfr.field_idx as usize < fvec.len() {
                    p.modules[m].ast.get_mut().set_resolution_def(gfr.node, *fvec.at(gfr.field_idx as usize));
                }
            }
        }
        p.modules[m].ast.get_mut().gen_field_refs.clear();
        for k in 0..n_ci_nodes {
            let nid = Ast::nth_id_n(nb, k);
            let ast_r = p.modules[m].ast.get_ref();
            let nk = ast_r.at_const(nid).kind;
            let tgt_node = if nk == NodeKind::NODE_STRUCT_INITIALIZER {
                ast_r.at_const(nid).as_data.struct_initializer.ty
            } else if nk == NodeKind::NODE_PATTERN_STRUCT {
                ast_r.at_const(nid).as_data.pattern.name
            } else {
                NODE_NONE
            };
            if tgt_node == NODE_NONE {
                continue;
            }
            let cur = ast_r.resolution_def(tgt_node);
            if cur.node == NODE_NONE {
                continue;
            }
            let ca = p.module_ast_const(cur.module);
            if unsafe (*ca).at_const(cur.node).kind == NodeKind::NODE_STRUCT && unsafe (*ca).ext(cur.node).aggregate.is_generative {
                let sty = ast_r.type_of(nid);
                if sty != TYPE_NONE {
                    let y = tt_get(p, sty);
                    if y.kind == TypeKind::TYPE_STRUCT {
                        p.modules[m].ast.get_mut().set_resolution_def(
                            tgt_node,
                            DefId { module: y.module, node: y.as_data.decl },
                        );
                    }
                }
            }
        }
        // 4. Deep-remap all remaining side tables.
        for i in 0..p.modules[m].ast.get_ref().cap_facts.len() {
            let t0 = p.modules[m].ast.get_ref().cap_facts.at(i).ty;
            p.modules[m].ast.get_mut().cap_facts.index_mut(i).ty = deep_remap_ty(p, t0, &mut ty_memo);
        }
        for i in 0..p.modules[m].ast.get_ref().mono.len() {
            let mut u = *p.modules[m].ast.get_ref().mono.at(i);
            if u.n == 0 {
                continue;
            }
            let tgt = switch redir_mono.get(&u.node) {
                Some(d) => *d,
                None => mono_target_def(p.modules[m].ast.get_ref(), u.node),
            };
            if tgt.node != NODE_NONE && tgt.module as usize < p.modules.len() && p.modules[tgt.module as usize].has_ast {
                let fa = p.module_ast_const(tgt.module);
                let ext = unsafe (*fa).container_of(tgt.node);
                if ext != NODE_NONE && p.is_gen_synth(tgt.module, ext) {
                    let fg = pick(
                        unsafe (*fa).at_const(tgt.node).kind == NodeKind::NODE_FUNCTION,
                        (unsafe (*fa).ext(tgt.node).function.generics.len) as u8,
                        0u8,
                    );
                    if fg == 0 {
                        u.n = 0;
                        p.modules[m].ast.get_mut().mono.set(i, u);
                        clear_mono_slot(p.modules[m].ast.get_mut(), u.node);
                        continue;
                    }
                    if u.n > fg {
                        let drop_n = u.n - fg;
                        for ai in 0..fg {
                            unsafe u.args[ai as usize] = unsafe u.args[(ai + drop_n) as usize];
                        }
                        u.n = fg;
                    }
                }
            }
            for k in 0..u.n {
                unsafe u.args[k as usize] = deep_remap_ty(p, unsafe u.args[k as usize], &mut ty_memo);
            }
            p.modules[m].ast.get_mut().mono.set(i, u);
        }
        for i in 0..p.modules[m].ast.get_ref().method_refs.len() {
            let r0 = *p.modules[m].ast.get_ref().method_refs.at(i);
            let r1 = deep_remap_ty(p, r0.recv, &mut ty_memo);
            p.modules[m].ast.get_mut().method_refs.index_mut(i).recv = r1;
            if r0.callee.node != NODE_NONE {
                let ext = unsafe (*p.module_ast_const(r0.callee.module)).container_of(r0.callee.node);
                if ext != NODE_NONE && p.is_gen_tmpl_ext(r0.callee.module, ext) {
                    let sfn = p.gen_fn_of(r0.callee.module, r0.callee.node, r0.recv);
                    if sfn.node != NODE_NONE {
                        p.modules[m].ast.get_mut().method_refs.index_mut(i).callee = sfn;
                    }
                }
            }
        }
        for i in 0..p.modules[m].ast.get_ref().wide_lits.len() {
            let t0 = p.modules[m].ast.get_ref().wide_lits.at(i).ty;
            p.modules[m].ast.get_mut().wide_lits.index_mut(i).ty = deep_remap_ty(p, t0, &mut ty_memo);
        }
        for i in 0..p.modules[m].ast.get_ref().coerces.len() {
            let t0 = p.modules[m].ast.get_ref().coerces.at(i).target;
            p.modules[m].ast.get_mut().coerces.index_mut(i).target = deep_remap_ty(p, t0, &mut ty_memo);
        }
        for i in 0..p.modules[m].ast.get_ref().proj_obs.len() {
            let mut po = *p.modules[m].ast.get_ref().proj_obs.at(i);
            po.owner = deep_remap_ty(p, po.owner, &mut ty_memo);
            for k in 0..po.n {
                unsafe po.args[k as usize] = deep_remap_ty(p, unsafe po.args[k as usize], &mut ty_memo);
            }
            p.modules[m].ast.get_mut().proj_obs.set(i, po);
        }
        for i in 0..p.modules[m].ast.get_ref().dmd_uses.len() {
            let mut du = *p.modules[m].ast.get_ref().dmd_uses.at(i);
            du.owner = deep_remap_ty(p, du.owner, &mut ty_memo);
            for k in 0..du.n {
                unsafe du.args[k as usize] = deep_remap_ty(p, unsafe du.args[k as usize], &mut ty_memo);
            }
            p.modules[m].ast.get_mut().dmd_uses.set(i, du);
        }
        for i in 0..p.modules[m].ast.get_ref().frame_uses.len() {
            let f0 = *p.modules[m].ast.get_ref().frame_uses.at(i);
            for k in 0..f0.n {
                let a1 = deep_remap_ty(p, unsafe f0.args[k], &mut ty_memo);
                unsafe p.modules[m].ast.get_mut().frame_uses.index_mut(i).args[k] = a1;
            }
        }
        for i in 0..p.modules[m].ast.get_ref().bound_calls.len() {
            let t0 = p.modules[m].ast.get_ref().bound_calls.at(i).iface;
            p.modules[m].ast.get_mut().bound_calls.index_mut(i).iface = deep_remap_ty(p, t0, &mut ty_memo);
        }
        for i in 0..p.modules[m].ast.get_ref().dyn_uses.len() {
            let d0 = *p.modules[m].ast.get_ref().dyn_uses.at(i);
            let s1 = deep_remap_ty(p, d0.src, &mut ty_memo);
            let dt1 = deep_remap_ty(p, d0.dyn_ty, &mut ty_memo);
            let al1 = deep_remap_ty(p, d0.alloc, &mut ty_memo);
            let d = p.modules[m].ast.get_mut().dyn_uses.index_mut(i);
            d.src = s1;
            d.dyn_ty = dt1;
            d.alloc = al1;
        }
        for i in 0..p.modules[m].ast.get_ref().deref_uses.len() {
            let d0 = *p.modules[m].ast.get_ref().deref_uses.at(i);
            p.modules[m].ast.get_mut().deref_uses.index_mut(i).target = deep_remap_ty(p, d0.target, &mut ty_memo);
            for k in 0..d0.n {
                let r1 = deep_remap_ty(p, unsafe d0.recv[k as usize], &mut ty_memo);
                unsafe p.modules[m].ast.get_mut().deref_uses.index_mut(i).recv[k as usize] = r1;
            }
        }
        for i in 0..p.modules[m].ast.get_ref().used.len() {
            let u0 = p.modules[m].ast.get_ref().used[i];
            p.modules[m].ast.get_mut().used[i] = deep_remap_ty(p, u0, &mut ty_memo);
        }
        // Rebuild `used_bits`.
        let ast = p.modules[m].ast.get_mut();
        ast.used_bits.clear();
        if ast.used.len() != 0 {
            let mut max_w: usize = 0;
            for i in 0..ast.used.len() {
                let w = (ast.used[i] >> 6) as usize;
                if w > max_w {
                    max_w = w;
                }
            }
            ast.used_bits.resize_default(max_w + 1);
            for i in 0..ast.used.len() {
                let id = ast.used[i];
                let w = (id >> 6) as usize;
                ast.used_bits[w] = ast.used_bits[w] | 1u64 << (id & 63) as u64;
            }
        }
    }
}

/// Desugar all generative structs and struct-literal `inline for` blocks across `p` into plain
/// concrete structs and methods before `check_package_wide` and `borrowck_all`.
pub(package) fn desugar_package(p: &mut loader::Package, first_err: *mut String) bool {
    if !p.has_generative_structs() {
        return true;
    }
    sync_publish(p);
    let tmpl_exts = collect_gen_tmpl_exts(p);
    let mut synth_structs = Map::<TypeId, DefId>::new();
    let mut synth_fields = Map::<TypeId, Vector<DefId>>::new();
    let mut synth_ext_done = Set::<u64>::new();
    let mut visited_mono = Set::<u64>::new();
    let mut unrolled_lits = Set::<u64>::new();
    let mut modified_mods = Set::<ModuleId>::new();
    let mut name_seq: u32 = 0;
    let mut ok = true;

    for _round in 0..64 {
        discover_transitive(p, &mut visited_mono);
        let new_tys = discover_new_gen_tys(p);
        let mut pending = Vector::<PendingCheck>::new();

        // 1. Synthesize a plain concrete `NODE_STRUCT` + `NODE_FIELD`s for each newly discovered generative type.
        for ti in 0..new_tys.len() {
            let orig_ty = new_tys[ti];
            let home_mod = pick_home_mod(p, orig_ty);
            let y = tt_get(p, orig_ty);
            let mut tmpl_mod = y.module;
            let mut tmpl_decl = y.as_data.decl;
            let mut gp = [DefId { module: 0, node: NODE_NONE }; 8];
            let mut ga = [TYPE_NONE; 8];
            let mut gn: i32 = 0;
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it = tt_inst(p, y.as_data.inst);
                tmpl_mod = it.module;
                tmpl_decl = it.decl;
                let ta = p.module_ast_const(tmpl_mod);
                let gens = unsafe (*ta).ext(tmpl_decl).aggregate.generics;
                while gn < gens.len as i32 && gn < it.n as i32 && gn < 8 {
                    gp[gn as usize] = DefId { module: tmpl_mod, node: unsafe (*ta).list(gens)[gn as usize] };
                    ga[gn as usize] = unsafe it.args[gn as usize];
                    gn += 1;
                }
            }
            let inst_label = canon_ty_str(p, orig_ty);
            let tmpl_sp = p.modules[tmpl_mod as usize].ast.get_ref().at_const(tmpl_decl).span;
            let mut fields_copy = Vector::<tc::GenFieldInfo>::new();
            let mut exp_ok = false;
            {
                let p_ptr = p as *mut loader::Package;
                let tsrc = p.modules[tmpl_mod as usize].source.as_str();
                let mut checker = tc::TypeChecker::new(
                    p.modules[tmpl_mod as usize].ast.get_mut(),
                    unsafe str::from_raw(tsrc.ptr(), tsrc.len()),
                    p_ptr,
                );
                let gi = checker.tc_gen_expand(orig_ty, tmpl_sp, true);
                if checker.errors.has_errors() {
                    checker.errors.note(format("in expansion of '{}'", inst_label.as_str()));
                    ok = flush_errs(p, tmpl_mod, &mut checker.errors, first_err) && ok;
                } else if gi >= 0 && checker.gen_infos[gi as usize].ok {
                    exp_ok = true;
                    let nf = checker.gen_infos[gi as usize].fields.len();
                    for fi in 0..nf {
                        let gf = checker.gen_infos[gi as usize].fields.at(fi);
                        fields_copy.push(
                            tc::GenFieldInfo {
                                name: gf.name.clone(),
                                ty: gf.ty,
                                vis: gf.vis,
                                tmpl_mod: gf.tmpl_mod,
                                tmpl_vis: gf.tmpl_vis,
                                src_mod: gf.src_mod,
                                src_vis: gf.src_vis,
                                tmpl_node: gf.tmpl_node,
                                src_node: gf.src_node,
                                src_ty: gf.src_ty,
                                for_node: gf.for_node,
                                index: gf.index,
                            },
                        );
                    }
                }
            }
            sync_publish(p);
            if !exp_ok {
                continue;
            }
            let sfx = sanitize_ident(&inst_label);
            let sname = format("__gen_{}_{}", sfx.as_str(), name_seq);
            name_seq += 1;
            let p_ptr = p as *mut loader::Package;
            let mut cloner = GenCloner::new(p_ptr, tmpl_mod, home_mod);
            for k in 0..gn {
                cloner.gp[k as usize] = gp[k as usize];
                cloner.ga[k as usize] = ga[k as usize];
            }
            cloner.gn = gn;
            let tmpl_lts = p.modules[tmpl_mod as usize].ast.get_ref().lifetimes_of(tmpl_decl);
            let saved_sink = p.modules[home_mod as usize].ast.get_ref().sink_body;
            p.modules[home_mod as usize].ast.get_mut().sink_body = false;
            let cloned_lts = cloner.clone_list(tmpl_lts);
            let mut field_nodes = Vector::<NodeId>::with_capacity(fields_copy.len());
            let mut field_defs = Vector::<DefId>::with_capacity(fields_copy.len());
            for fi in 0..fields_copy.len() {
                let gf = fields_copy.at(fi);
                let fnm = mk_ident(p, home_mod, &gf.name);
                let tmpl_fty_node = p.modules[gf.tmpl_mod as usize].ast.get_ref().at_const(gf.tmpl_node).as_data.field.ty;
                let fty_ast = if type_ast_has_lifetime(p.modules[gf.tmpl_mod as usize].ast.get_ref(), tmpl_fty_node) {
                    cloner.field_for_node = gf.for_node;
                    cloner.field_src_ty = gf.src_ty;
                    let tn = cloner.clone_node(tmpl_fty_node);
                    cloner.field_for_node = NODE_NONE;
                    cloner.field_src_ty = TYPE_NONE;
                    tn
                } else {
                    build_type_ast(p, home_mod, gf.ty, 0)
                };
                let da = p.modules[home_mod as usize].ast.get_mut();
                let fnode = da.add(
                    Node {
                        kind: NODE_FIELD,
                        span: da.at_const(fnm).span,
                        as_data: NodeAs { field: FieldData { name: fnm, ty: fty_ast, vis: gf.vis } },
                    },
                );
                cloner.copy_attrs_of(gf.tmpl_node, fnode);
                cloner.copy_metas_of(gf.tmpl_mod, gf.tmpl_node, fnode);
                if gf.src_node != NODE_NONE && (gf.src_mod != gf.tmpl_mod || gf.src_node != gf.tmpl_node) {
                    cloner.copy_metas_of(gf.src_mod, gf.src_node, fnode);
                }
                field_nodes.push(fnode);
                field_defs.push(DefId { module: home_mod, node: fnode });
            }
            let sname_id = mk_ident(p, home_mod, &sname);
            let sdecl = {
                let da = p.modules[home_mod as usize].ast.get_mut();
                let mlist = commit_vec(da, &field_nodes);
                da.add_ext(
                    NodeKind::NODE_STRUCT,
                    da.at_const(sname_id).span,
                    NodeExt {
                        aggregate: AggregateData {
                            name: sname_id,
                            generics: NodeList { start: 0, len: 0 },
                            members: mlist,
                            vis: VIS_PUB,
                            is_union: false,
                            is_tuple: false,
                            is_extern: false,
                            is_generative: false,
                            discr_int: 0,
                        },
                    },
                )
            };
            if cloned_lts.len != 0 {
                p.modules[home_mod as usize].ast.get_mut().set_lifetimes(sdecl, cloned_lts);
            }
            cloner.copy_attrs_of(tmpl_decl, sdecl);
            let da = p.modules[home_mod as usize].ast.get_mut();
            da.grow_sidetables();
            da.sink_body = saved_sink;
            append_top_item(p, home_mod, sdecl);
            p.gen_synth_items.insert(home_mod as u64 << 32 | sdecl as u64);
            modified_mods.insert(home_mod);
            let synth_ty = p.tt.deref_mut().get_mut().intern_g(
                Ty { kind: TYPE_STRUCT, qualifier: 0, concrete: true, module: home_mod, as_data: TyAs { decl: sdecl } },
            );
            p.gen_ty_map.insert(orig_ty, synth_ty);
            synth_structs.insert(orig_ty, DefId { module: home_mod, node: sdecl });
            synth_fields.insert(orig_ty, field_defs);
            pending.push(PendingCheck { home_mod: home_mod, node: sdecl, origin_mod: 0xFFFF, inst_label: inst_label });
        }

        // 2. Synthesize applicable `extend` blocks & methods for every synthesized generative struct.
        for ei in 0..tmpl_exts.len() {
            let ed = *tmpl_exts.at(ei);
            let ext_tgt = p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.target_type;
            let td = p.modules[ed.module as usize].ast.get_ref().resolution_def(ext_tgt);
            if td.node == NODE_NONE {
                continue;
            }
            for ti in 0..new_tys.len() {
                let orig_ty = new_tys[ti];
                let sdef = switch synth_structs.get(&orig_ty) {
                    Some(d) => *d,
                    None => {
                        continue;
                    },
                };
                let y = tt_get(p, orig_ty);
                let mut omod = y.module;
                let mut odecl = y.as_data.decl;
                let mut oga = [TYPE_NONE; 8];
                let mut ogn: i32 = 0;
                if y.kind == TypeKind::TYPE_INSTANCE {
                    let it = tt_inst(p, y.as_data.inst);
                    omod = it.module;
                    odecl = it.decl;
                    for k in 0..it.n {
                        oga[k as usize] = unsafe it.args[k as usize];
                    }
                    ogn = it.n;
                }
                if omod != td.module || odecl != td.node {
                    continue;
                }
                let ekey = (orig_ty as u64).wrapping_mul(1099511628211u64) ^ (ed.module as u64 << 32 | ed.node as u64);
                if synth_ext_done.contains(&ekey) {
                    continue;
                }
                let bounds_ok = {
                    let p_ptr = p as *mut loader::Package;
                    let esrc = p.modules[ed.module as usize].source.as_str();
                    let mut checker = tc::TypeChecker::new(
                        p.modules[ed.module as usize].ast.get_mut(),
                        unsafe str::from_raw(esrc.ptr(), esrc.len()),
                        p_ptr,
                    );
                    checker.ext_bounds_hold_for(orig_ty, ed)
                };
                if !bounds_ok {
                    continue;
                }
                synth_ext_done.insert(ekey);
                let home_mod = sdef.module;
                let p_ptr = p as *mut loader::Package;
                let mut cloner = GenCloner::new(p_ptr, ed.module, home_mod);
                cloner.self_src = td;
                cloner.self_dst = sdef;
                let ext_gens = p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.generics;
                let mut k: i32 = 0;
                while k < ext_gens.len as i32 && k < ogn && k < 8 {
                    cloner.gp[k as usize] = DefId {
                        module: ed.module,
                        node: unsafe p.modules[ed.module as usize].ast.get_ref().list(ext_gens)[k as usize],
                    };
                    cloner.ga[k as usize] = oga[k as usize];
                    k += 1;
                }
                cloner.gn = k;
                let saved_sink = p.modules[home_mod as usize].ast.get_ref().sink_body;
                p.modules[home_mod as usize].ast.get_mut().sink_body = false;
                let cloned_lts = cloner.clone_list(p.modules[ed.module as usize].ast.get_ref().lifetimes_of(ed.node));
                let tgt_node = cloner.clone_node(ext_tgt);
                let iface_node = cloner.clone_node(
                    p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.interface_type,
                );
                let src_items = cloner.copy_list_ids(
                    p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.items,
                );
                let mut dst_items = Vector::<NodeId>::with_capacity(src_items.len());
                for j in 0..src_items.len() {
                    let sitem = src_items[j];
                    let ditem = cloner.clone_node(sitem);
                    dst_items.push(ditem);
                    if p.modules[ed.module as usize].ast.get_ref().at_const(sitem).kind == NodeKind::NODE_FUNCTION {
                        let sdef_fn = DefId { module: home_mod, node: ditem };
                        p.gen_fn_put(ed.module, sitem, orig_ty, sdef_fn);
                        let synth_ty = p.gen_ty_of(orig_ty);
                        if synth_ty != TYPE_NONE && synth_ty != orig_ty {
                            p.gen_fn_put(ed.module, sitem, synth_ty, sdef_fn);
                        }
                    }
                }
                let esp = cloner.copy_span(p.modules[ed.module as usize].ast.get_ref().at_const(ed.node).span);
                let is_un = unsafe p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.is_unsafe;
                let sext = {
                    let da = p.modules[home_mod as usize].ast.get_mut();
                    let il = commit_vec(da, &dst_items);
                    let ex = da.add_ext(
                        NodeKind::NODE_EXTEND,
                        esp,
                        NodeExt {
                            extend_def: ExtendData {
                                generics: NodeList { start: 0, len: 0 },
                                target_type: tgt_node,
                                interface_type: iface_node,
                                items: il,
                                is_unsafe: is_un,
                            },
                        },
                    );
                    for j in 0..dst_items.len() {
                        da.member_of.insert(dst_items[j], ex);
                    }
                    ex
                };
                if cloned_lts.len != 0 {
                    p.modules[home_mod as usize].ast.get_mut().set_lifetimes(sext, cloned_lts);
                }
                cloner.copy_attrs_of(ed.node, sext);
                let da = p.modules[home_mod as usize].ast.get_mut();
                da.grow_sidetables();
                da.sink_body = saved_sink;
                append_top_item(p, home_mod, sext);
                p.gen_synth_items.insert(home_mod as u64 << 32 | sext as u64);
                modified_mods.insert(home_mod);
                pending.push(
                    PendingCheck {
                        home_mod: home_mod,
                        node: sext,
                        origin_mod: ed.module,
                        inst_label: canon_ty_str(p, orig_ty),
                    },
                );
            }
        }

        // 3. Unroll concrete user struct literals containing `NODE_FIELD_FOR`/`NODE_FIELD_IF`.
        let did_unroll = unroll_user_struct_lits(p, &mut unrolled_lits, &mut modified_mods, &mut pending);
        if pending.len() == 0 && !did_unroll {
            break;
        }

        // 4. Rebuild package index and typecheck every pending synthesized item.
        p.build_index();
        for pi in 0..pending.len() {
            let pc = pending.at(pi);
            let hm = pc.home_mod;
            let p_ptr = p as *mut loader::Package;
            let hsrc = p.modules[hm as usize].source.as_str();
            let mut checker = tc::TypeChecker::new(
                p.modules[hm as usize].ast.get_mut(),
                unsafe str::from_raw(hsrc.ptr(), hsrc.len()),
                p_ptr,
            );
            checker.cur_top = pc.node;
            checker.gen_origin_mod = pc.origin_mod;
            checker.check_item(pc.node);
            checker.cur_top = NODE_NONE;
            if checker.errors.has_errors() {
                if pc.inst_label.len() != 0 {
                    checker.errors.note(format("in expansion of '{}'", pc.inst_label.as_str()));
                }
                ok = flush_errs(p, hm, &mut checker.errors, first_err) && ok;
            }
        }
        sync_publish(p);
        if !ok {
            return false;
        }
    }

    if !ok {
        return false;
    }

    rewrite_package(p, &synth_fields);

    let n = p.modules.len();
    for m in 0..n {
        if modified_mods.contains(&(m as ModuleId)) {
            p.modules[m].ast.get_mut().last_use.clear();
        }
    }
    p.build_index();
    gitems::build_serial(p);
    let sps = gitems::spans_all(p);
    let mut tedges = Vector::<u64>::new();
    for m in 0..n {
        gitems::module_edges(p, m, &sps, &mut tedges, gitems::BODY_EDGE);
    }
    gitems::build_final(p, &tedges);
    sync_publish(p);
    return true;
}
