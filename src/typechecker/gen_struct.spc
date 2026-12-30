// Post-typecheck fixpoint desugaring for generative structs, `inline for` literals, `@caller_location`,
// and first-class SoA/AoSoA syntax. Runs serially after `typecheck_stage` (`publish_types`) and
// before `check_package_wide`, `facts_snapshot`, and `borrowck_all`; synthesizes concrete AST
// declarations, re-typechecks to a fixpoint, and deep-remaps generative `TypeId`s and `DefId`s.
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
        // Safety: `p.cir` points to the package's live `iri::Interp`; remapping keeps CTFE ids aligned with `p.tt`.
        let ci = unsafe &mut *(p.cir as *mut iri::Interp);
        ci.remap_types(p);
    }
}

fn append_src(p: &mut loader::Package, m: ModuleId, text: str) tok::Span {
    let mo = &mut p.modules[m as usize];
    if mo.orig_src_len == 0xFFFFFFFF {
        mo.orig_src_len = mo.source.len() as u32;
    }
    let s = &mut mo.source;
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
    let nsp = da.at_const(da.ext_name(dn)).as_data.name.text;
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
            out.push_byte(c);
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
            return mk_type_path(p, dst_mod, bt_name(y.builtin()), &empty, no_def);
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
                cargs.push(build_type_ast(p, dst_mod, it.args[k as usize], depth + 1));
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
                let tn = build_type_ast(p, dst_mod, it.args[k], depth + 1);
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

// Active `inline for` / generative field-loop binder stack frame during AST cloning (`GenCloner`).
// Tracks the current field/variant/attribute item (`base`) and tuple destructuring sub-binders.
struct UnrollBinder {
    base: tc::GenBinder,
    sub0_src_node: NodeId,
    sub1_src_node: NodeId,
    has_sub1: bool,
}

// Cross-module AST cloner and instantiator for generative structs, generative `extend` methods,
// and SoA loop bodies. Substitutes generic parameters (`gp`/`ga`), `Self` (`self_src` -> `self_dst`),
// local bindings (`locals`), and active `inline for` binders while appending cloned spans to `dst_mod`.
struct GenCloner {
    p: *mut loader::Package,
    src_mod: ModuleId,
    dst_mod: ModuleId,
    gp: [DefId; 8], // Generic parameter `DefId`s in `src_mod`
    ga: [TypeId; 8], // Concrete argument `TypeId`s substituted for `gp`
    gn: i32,
    self_src: DefId, // Template aggregate replaced by `self_dst`
    self_dst: DefId,
    locals: Map<NodeId, NodeId>, // Source local decl `NodeId` -> cloned decl `NodeId`
    local_tys: Map<NodeId, TypeId>,
    binders: Vector<UnrollBinder>,
    field_for_node: NodeId,
    field_src_ty: TypeId,
    extra_consts: Vector<NodeId>, // Synthesized module-level consts materialized during unrolling
    attr_seq: u32,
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
            extra_consts: Vector::<NodeId>::new(),
            attr_seq: 0,
        };
    }

    const fn pkg(self: &Self) &mut loader::Package {
        // Safety: `self.p` borrows the live `Package` for the duration of this serial desugar pass.
        return unsafe &mut *self.p;
    }

    const fn src_ast(self: &Self) &Ast {
        // Safety: `self.p` borrows the live `Package` and `self.src_mod` is a valid module index.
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

    fn copy_custom_attrs_of(self: &mut Self, from_mod: ModuleId, from_node: NodeId, dst_node: NodeId) {
        if from_node == NODE_NONE {
            return;
        }
        let p = self.pkg();
        let mut found = Vector::<CustomAttr>::new();
        {
            let sa = p.modules[from_mod as usize].ast.get_ref();
            for i in 0..sa.custom_attrs.len() {
                let ca = *sa.custom_attrs.at(i);
                if ca.owner == from_node {
                    found.push(ca);
                }
            }
        }
        for i in 0..found.len() {
            let ca = *found.at(i);
            let mut sub = GenCloner::new(self.p, from_mod, self.dst_mod);
            for k in 0..self.gn {
                sub.gp[k as usize] = self.gp[k as usize];
                sub.ga[k as usize] = self.ga[k as usize];
            }
            sub.gn = self.gn;
            let saved_sink = self.dst_ast().sink_body;
            self.dst_ast().sink_body = false;
            let new_expr = sub.clone_node(ca.expr);
            self.dst_ast().sink_body = saved_sink;
            let sp = sub.copy_span(ca.span);
            let psp = sub.copy_span(ca.path_span);
            self.dst_ast().custom_attrs.push(
                CustomAttr { owner: dst_node, owner_kind: ca.owner_kind, expr: new_expr, span: sp, path_span: psp },
            );
        }
    }

    fn copy_list_ids(self: &Self, list: NodeList) Vector<NodeId> {
        let mut out = Vector::<NodeId>::with_capacity(list.len as usize);
        let sa = self.src_ast();
        for i in 0..list.len {
            out.push(sa.list(list)[i as usize]);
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
        if hm as usize < p.pub_map.len() && p.pub_map.at(hm as usize).len() != 0 {
            let pm = p.pub_map.at(hm as usize);
            for i in 0..out.len() {
                out.index_mut(i).ty = pub_map1(pm, out.at(i).ty);
            }
        }
        return ok;
    }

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
        return checker.tc_gen_eval(self.src_mod, id, &self.gp[0], &self.ga[0], self.gn);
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
        let mut lt = checker.lower_type_in(self.src_mod, tn);
        sync_publish(p);
        if hm as usize < p.pub_map.len() && p.pub_map.at(hm as usize).len() != 0 {
            lt = pub_map1(p.pub_map.at(hm as usize), lt);
        }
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
            let u = nd.as_unary();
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
                let dt = da.type_of(d.node);
                if dt != TYPE_NONE {
                    return subst_pub_ty(p, dt, &self.gp[0], &self.ga[0], self.gn);
                }
                let dn = *da.at_const(d.node);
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
                *out_targ = sa.list(spx.types)[0];
            }
            c = spx.expression;
        }
        let cn = *sa.at_const(c);
        let mut msp = tok::Span::empty();
        if cn.kind == NodeKind::NODE_MEMBER && cn.as_member().path {
            if *out_targ == NODE_NONE && cn.as_data.member.targs.len == 1 {
                *out_targ = sa.list(cn.as_data.member.targs)[0];
            }
            let od = sa.resolution_def(cn.as_data.member.object);
            if od.node != NODE_NONE && p.module_ast_const(od.module).at_const(od.node).kind == NodeKind::NODE_STRUCT {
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
            *sub0 = sa.list(args)[0];
            if args.len >= 2 {
                *sub1 = sa.list(args)[1];
                *has1 = true;
            }
            src_ty = self.eval_subject_ty(*sub0);
        }
        return self.collect_src_fields(src_ty, out_fields);
    }

    fn build_subject_member(self: &mut Self, sub_node: NodeId, field_name: str) NodeId {
        let sn = *self.src_ast().at_const(sub_node);
        let base_src = if sn.kind == NodeKind::NODE_UNARY && sn.as_unary().op == tt::TokenType::Ampersand {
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
                let fd = self.src_ast().ext_for(sid);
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

    fn unroll_extend_if(
        self: &mut Self,
        sid: NodeId,
        out: &mut Vector<NodeId>,
        mnames: &mut Vector<String>,
        src_fns: &mut Vector<NodeId>,
    ) {
        let ifs = self.src_ast().at_const(sid).as_data.if_stmt;
        let cv = self.eval_binder_cond(ifs.condition);
        if cv == 1 && ifs.then_branch != NODE_NONE {
            let stmts = self.src_ast().at_const(ifs.then_branch).as_data.block.statements;
            self.unroll_extend_items(stmts, out, mnames, src_fns);
        } else if cv == 0 && ifs.else_branch != NODE_NONE {
            if self.src_ast().at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.unroll_extend_if(ifs.else_branch, out, mnames, src_fns);
            } else {
                let stmts = self.src_ast().at_const(ifs.else_branch).as_data.block.statements;
                self.unroll_extend_items(stmts, out, mnames, src_fns);
            }
        }
    }

    fn unroll_extend_items(
        self: &mut Self,
        list: NodeList,
        out: &mut Vector<NodeId>,
        mnames: &mut Vector<String>,
        src_fns: &mut Vector<NodeId>,
    ) {
        let src_ids = self.copy_list_ids(list);
        for i in 0..src_ids.len() {
            let sid = src_ids[i];
            let sk = self.src_ast().at_const(sid).kind;
            if sk == NodeKind::NODE_FIELD_FOR {
                let fd = self.src_ast().ext_for(sid);
                let mut sfields = Vector::<tc::GenBinder>::new();
                let mut sub0 = NODE_NONE;
                let mut sub1 = NODE_NONE;
                let mut has1 = false;
                if self.resolve_reflect_for(fd.iterable, &mut sfields, &mut sub0, &mut sub1, &mut has1) && fd.body != NODE_NONE {
                    let body_stmts = self.src_ast().at_const(fd.body).as_data.block.statements;
                    for j in 0..sfields.len() {
                        self.push_binder(sid, sfields.at(j), sub0, sub1, has1);
                        self.unroll_extend_items(body_stmts, out, mnames, src_fns);
                        let _ = self.binders.pop();
                    }
                }
            } else if sk == NodeKind::NODE_FIELD_IF {
                self.unroll_extend_if(sid, out, mnames, src_fns);
            } else {
                let ditem = self.clone_node(sid);
                out.push(ditem);
                let mut nm = String::new();
                if sk == NodeKind::NODE_FUNCTION {
                    let dn = self.dst_ast().ext_name(ditem);
                    if dn != NODE_NONE && self.dst_ast().at_const(dn).kind == NodeKind::NODE_IDENTIFIER {
                        let sp = self.dst_ast().at_const(dn).as_data.name.text;
                        let dsrc = self.pkg().modules[self.dst_mod as usize].source.as_str();
                        nm = String::from(dsrc.slice(sp.start as usize, sp.end as usize));
                    }
                }
                mnames.push(nm);
                src_fns.push(pick(sk == NodeKind::NODE_FUNCTION, sid, NODE_NONE));
            }
        }
    }

    fn lower_binder_custom_attr(self: &mut Self, bi: i32, kind: u8, targ_node: NodeId, sp: tok::Span) NodeId {
        let aty = self.eval_type_node(targ_node);
        if aty == TYPE_NONE || aty == TYPE_ERROR {
            return mk_bool_lit(self.pkg(), self.dst_mod, false);
        }
        let owner_mod = self.binders.at(bi as usize).base.owner_mod;
        let src_node = self.binders.at(bi as usize).base.src_node;
        let mut matches = Vector::<NodeId>::new();
        {
            let p = self.pkg();
            let oa = p.module_ast_const(owner_mod);
            for i in 0..oa.custom_attrs.len() {
                let ca = *oa.custom_attrs.at(i);
                if ca.owner != src_node {
                    continue;
                }
                let caty = oa.type_of(ca.expr);
                if caty != TYPE_NONE && rt::same_concrete_type(p, owner_mod, caty, self.dst_mod, aty) {
                    matches.push(ca.expr);
                }
            }
        }
        if kind == 1 {
            return mk_bool_lit(self.pkg(), self.dst_mod, matches.len() != 0);
        }
        if kind == 2 {
            let mut opt_def = DefId { module: 0, node: NODE_NONE };
            {
                let p = self.pkg();
                for mi in 0..p.modules.len() {
                    if p.modules[mi].prelude && p.modules[mi].has_ast {
                        let ma = p.modules[mi].ast.get_ref();
                        let items = ma.at_const(ma.root).as_data.program.items;
                        for ii in 0..items.len {
                            let it = ma.list(items)[ii as usize];
                            if ma.at_const(it).kind == NodeKind::NODE_ENUM && def_name_str(p, mi as ModuleId, it).as_str() == "Option" {
                                opt_def = DefId { module: mi as ModuleId, node: it };
                                break;
                            }
                        }
                        if opt_def.node != NODE_NONE {
                            break;
                        }
                    }
                }
            }
            let opt_id = mk_ident(self.pkg(), self.dst_mod, "Option");
            self.dst_ast().grow_sidetables();
            self.dst_ast().set_resolution_def(opt_id, opt_def);
            let aty_ast = build_type_ast(self.pkg(), self.dst_mod, aty, 0);
            let mut tv = Vector::<NodeId>::with_capacity(1);
            tv.push(aty_ast);
            let tl = commit_vec(self.dst_ast(), &tv);
            let opt_spec = self.add(
                NodeKind::NODE_GENERIC_SPECIALIZATION,
                sp,
                NodeAs { specialization: SpecializationData { expression: opt_id, types: tl } },
            );
            if matches.len() == 0 {
                let mem = mk_ident(self.pkg(), self.dst_mod, "None");
                return self.add(
                    NodeKind::NODE_MEMBER,
                    sp,
                    NodeAs {
                        member: MemberData {
                            object: opt_spec,
                            member: mem,
                            path: true,
                            targs: NodeList { start: 0, len: 0 },
                        },
                    },
                );
            }
            let mem = mk_ident(self.pkg(), self.dst_mod, "Some");
            let callee = self.add(
                NodeKind::NODE_MEMBER,
                sp,
                NodeAs {
                    member: MemberData {
                        object: opt_spec,
                        member: mem,
                        path: true,
                        targs: NodeList { start: 0, len: 0 },
                    },
                },
            );
            let mut sub = GenCloner::new(self.p, owner_mod, self.dst_mod);
            let ce = sub.clone_node(matches[0]);
            let mut av = Vector::<NodeId>::with_capacity(1);
            av.push(ce);
            let al = commit_vec(self.dst_ast(), &av);
            return self.add(NodeKind::NODE_CALL, sp, NodeAs { call: CallData { callee: callee, args: al } });
        }
        let saved_sink = self.dst_ast().sink_body;
        self.dst_ast().sink_body = false;
        let mut elems = Vector::<NodeId>::with_capacity(matches.len());
        for mi in 0..matches.len() {
            let mut sub = GenCloner::new(self.p, owner_mod, self.dst_mod);
            elems.push(sub.clone_node(matches[mi]));
        }
        let el = commit_vec(self.dst_ast(), &elems);
        let arr_val = self.add(
            NodeKind::NODE_ARRAY_LITERAL,
            sp,
            NodeAs { array_literal: ArrayLiteralData { elements: el } },
        );
        let elem_ty_ast = build_type_ast(self.pkg(), self.dst_mod, aty, 0);
        let slice_ty_ast = self.add(
            NodeKind::NODE_SLICE_TYPE,
            sp,
            NodeAs {
                indirect_type: IndirectTypeData { ty: elem_ty_ast, qualifier: TYPE_QUAL_NONE, lifetime: NODE_NONE },
            },
        );
        let cname = format("__gen_attrs_{}_{}", self.dst_ast().nnodes(), self.attr_seq);
        self.attr_seq += 1;
        let cnid = mk_ident(self.pkg(), self.dst_mod, &cname);
        let cdecl = self.add(
            NodeKind::NODE_CONST,
            sp,
            NodeAs {
                const_def: ConstData {
                    name: cnid,
                    ty: slice_ty_ast,
                    value: arr_val,
                    vis: VIS_PRIVATE,
                    is_extern: false,
                    is_static_mut: false,
                    is_local: false,
                    c_macro: false,
                },
            },
        );
        self.dst_ast().grow_sidetables();
        self.dst_ast().sink_body = saved_sink;
        append_top_item(self.pkg(), self.dst_mod, cdecl);
        self.extra_consts.push(cdecl);
        let cref = mk_ident(self.pkg(), self.dst_mod, &cname);
        self.dst_ast().grow_sidetables();
        self.dst_ast().set_resolution_def(cref, DefId { module: self.dst_mod, node: cdecl });
        return cref;
    }

    fn clone_stmts_into(self: &mut Self, stmts: NodeList, out: &mut Vector<NodeId>) {
        let src_ids = self.copy_list_ids(stmts);
        for i in 0..src_ids.len() {
            let sid = src_ids[i];
            let sk = self.src_ast().at_const(sid).kind;
            if sk == NodeKind::NODE_INLINE_FOR {
                let fd = self.src_ast().ext_for(sid);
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

    // Deep-clone one AST node from `src_mod` into `dst_mod`, applying active generic substitutions
    // (`gp`/`ga`), `Self` remapping, local-binding remapping, and `inline for` / `field_for`
    // unrolling. Copies source spans into `dst_mod` so diagnostics and name lookups remain valid.
    fn clone_node(self: &mut Self, id: NodeId) NodeId {
        if id == NODE_NONE {
            return NODE_NONE;
        }
        let nd = *self.src_ast().at_const(id);
        let sp = self.copy_span(nd.span);
        switch nd.kind {
            // Identifiers, literals, generative field-type/field-name projections, and type nodes.
            NODE_IDENTIFIER => {
                let sub = self.lookup_gp(self.src_ast().resolution_def(id));
                if sub != TYPE_NONE && tt_get(self.pkg(), sub).kind == TypeKind::TYPE_CONST {
                    return mk_int_lit(self.pkg(), self.dst_mod, tt_get(self.pkg(), sub).as_data.value);
                }
                let nsp = self.copy_span(nd.as_data.name.text);
                let nid = self.add(
                    NodeKind::NODE_IDENTIFIER,
                    sp,
                    NodeAs { name: NameData { text: nsp, is_mutable: nd.as_name().is_mutable } },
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
                            token_type: nd.as_literal().token_type,
                            raw: raw,
                            seg: nd.as_literal().seg,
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
                            let an = sa.list(tp.args)[ai as usize];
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
                let it = nd.as_indirect_type();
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
                let al = nd.as_array_literal();
                let elems = self.clone_list(al.elements);
                return self.add(
                    nd.kind,
                    sp,
                    NodeAs { array_literal: ArrayLiteralData { elements: elems, repeat: al.repeat } },
                );
            },
            NODE_FUNCTION_TYPE => {
                let ft = nd.as_fn_type();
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
                    NodeAs { single: SingleData { value: v, semi: nd.as_single().semi, mode: nd.as_data.single.mode } },
                );
            },
            NODE_LET => {
                let ld = nd.as_let();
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
                let w = nd.as_while();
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
                let fd = self.src_ast().ext_for(id);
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
                let u = nd.as_unary();
                let opd = self.clone_node(u.operand);
                return self.add(
                    NodeKind::NODE_UNARY,
                    sp,
                    NodeAs { unary: UnaryData { op: u.op, operand: opd, qualifier: u.qualifier } },
                );
            },
            NODE_BINARY | NODE_ASSIGNMENT => {
                let b = nd.as_binary();
                let l = self.clone_node(b.left);
                let r = self.clone_node(b.right);
                return self.add(nd.kind, sp, NodeAs { binary: BinaryData { op: b.op, left: l, right: r } });
            },
            NODE_CAST => {
                let c = nd.as_cast();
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
                let md = nd.as_member();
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
                if self.binders.len() != 0 && cd.args.len == 0 {
                    let cn = *self.src_ast().at_const(cd.callee);
                    if cn.kind == NodeKind::NODE_MEMBER && !cn.as_member().path && cn.as_data.member.targs.len == 1 {
                        let bi = self.binder_idx(cn.as_data.member.object);
                        if bi >= 0 {
                            let mn = self.src_text(self.src_ast().at_const(cn.as_data.member.member).as_data.name.text);
                            let targ0 = self.src_ast().list(cn.as_data.member.targs)[0];
                            if mn.as_str() == "has_attr" {
                                return self.lower_binder_custom_attr(bi, 1, targ0, sp);
                            }
                            if mn.as_str() == "attr" {
                                return self.lower_binder_custom_attr(bi, 2, targ0, sp);
                            }
                            if mn.as_str() == "attrs" {
                                return self.lower_binder_custom_attr(bi, 3, targ0, sp);
                            }
                        }
                    }
                }
                if self.binders.len() != 0 && cd.args.len == 1 {
                    let cn = *self.src_ast().at_const(cd.callee);
                    if cn.kind == NodeKind::NODE_MEMBER && !cn.as_member().path && self.binder_idx(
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
                let sub_ty = self.lookup_gp(self.src_ast().resolution_def(si.ty));
                let ty = if sub_ty != TYPE_NONE {
                    build_type_ast(self.pkg(), self.dst_mod, sub_ty, 0)
                } else {
                    self.clone_node(si.ty)
                };
                let mut flat = Vector::<NodeId>::new();
                self.unroll_init_items(si.fields, &mut flat);
                let fl = commit_vec(self.dst_ast(), &flat);
                let base = if si.base != NODE_NONE {
                    self.clone_node(si.base)
                } else {
                    NODE_NONE
                };
                return self.add(
                    NodeKind::NODE_STRUCT_INITIALIZER,
                    sp,
                    NodeAs { struct_initializer: StructInitializerData { ty: ty, fields: fl, base: base } },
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
            NODE_PATTERN_WILDCARD | NODE_PATTERN_LITERAL | NODE_PATTERN_NAME | NODE_PATTERN_TUPLE | NODE_PATTERN_STRUCT | NODE_PATTERN_FIELD | NODE_PATTERN_OR | NODE_PATTERN_SLICE | NODE_PATTERN_REST => {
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
            NODE_PATTERN_RANGE | NODE_RANGE => {
                let pr = nd.as_pattern_range();
                let lo = self.clone_node(pr.start);
                let hi = self.clone_node(pr.end);
                return self.add(
                    nd.kind,
                    sp,
                    NodeAs { pattern_range: PatternRangeData { start: lo, end: hi, inclusive: pr.inclusive } },
                );
            },
            NODE_PARAMETER => {
                let pr = nd.as_parameter();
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
                let gp = self.src_ast().ext_gparam(id);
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
                let cl = self.src_ast().ext_closure(id);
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
                let cd = nd.as_const_def();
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
                self.dst_ast().sink_body = fd.generics.len == 0;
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
                self.copy_custom_attrs_of(self.src_mod, id, nid);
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
        let nl = if y.arr_sym() {
            subst_pub_ty(p, y.as_data.arr.len, gp, ga, gn)
        } else {
            y.as_data.arr.len
        };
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
            let a0 = it.args[k as usize];
            let a1 = subst_pub_ty(p, a0, gp, ga, gn);
            na[k as usize] = a1;
            chg = chg || a1 != a0;
        }
        if !chg {
            return t;
        }
        let g = p.tt.deref_mut().get_mut();
        if y.kind == TypeKind::TYPE_INSTANCE {
            return g.intern_instance_g(it.module, it.decl, na[0..it.n as usize]);
        }
        if y.kind == TypeKind::TYPE_DYN {
            return g.intern_dyn_g(it.module, it.decl, na[0..it.n as usize], y.qualifier);
        }
        return g.intern_assoc_g(it.module, it.decl, na[0..it.n as usize]);
    }
    if y.kind == TypeKind::TYPE_FUNCTION && y.fn_sig() {
        let mut nit = tt_inst(p, y.as_data.inst);
        let mut chg = false;
        for k in 0..nit.n {
            let a0 = nit.args[k as usize];
            let a1 = subst_pub_ty(p, a0, gp, ga, gn);
            nit.args[k as usize] = a1;
            chg = chg || a1 != a0;
        }
        if !chg {
            return t;
        }
        return p.tt.deref_mut().get_mut().intern_sig_g(&nit, y.qualifier);
    }
    return t;
}

fn deep_remap_ty(p: &mut loader::Package, t: TypeId, memo: &mut Vector<TypeId>) TypeId {
    if t == TYPE_NONE || t == TYPE_ERROR {
        return t;
    }
    let ti = t as usize;
    if ti < memo.len() {
        let cached = memo[ti];
        if cached != TYPE_NONE {
            return cached;
        }
    }
    let direct = p.gen_ty_of(t);
    if direct != TYPE_NONE {
        if ti >= memo.len() {
            memo.resize_default(p.tt.deref().get_ref().len().max(ti + 1));
        }
        memo[ti] = direct;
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
        let nl = if y.arr_sym() {
            deep_remap_ty(p, y.as_data.arr.len, memo)
        } else {
            y.as_data.arr.len
        };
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
            let a0 = it.args[k as usize];
            let a1 = deep_remap_ty(p, a0, memo);
            na[k as usize] = a1;
            chg = chg || a1 != a0;
        }
        if chg {
            let g = p.tt.deref_mut().get_mut();
            res = if y.kind == TypeKind::TYPE_INSTANCE {
                g.intern_instance_g(it.module, it.decl, na[0..it.n as usize])
            } else if y.kind == TypeKind::TYPE_DYN {
                g.intern_dyn_g(it.module, it.decl, na[0..it.n as usize], y.qualifier)
            } else {
                g.intern_assoc_g(it.module, it.decl, na[0..it.n as usize])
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
            let a0 = nit.args[k as usize];
            let a1 = deep_remap_ty(p, a0, memo);
            nit.args[k as usize] = a1;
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
    if ti >= memo.len() {
        memo.resize_default(p.tt.deref().get_ref().len().max(ti + 1));
    }
    memo[ti] = res;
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
                if type_ast_has_lifetime(a, a.list(ls)[i as usize]) {
                    return true;
                }
            }
            return false;
        },
        NODE_FUNCTION_TYPE => {
            let ft = nd.as_fn_type();
            for i in 0..ft.params.len {
                if type_ast_has_lifetime(a, a.list(ft.params)[i as usize]) {
                    return true;
                }
            }
            for i in 0..ft.returns.len {
                if type_ast_has_lifetime(a, a.list(ft.returns)[i as usize]) {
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
    if first_err != null && errs.rendered_errors.len() != 0 {
        // Safety: `first_err` is non-null and points to caller-owned error output.
        let fe = unsafe &mut *first_err;
        if fe.len() == 0 {
            *fe = errs.rendered_errors.at(0).clone();
        }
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
        ast.push(ast.list(old)[i as usize]);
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
            let id = a.list(items)[i as usize];
            if a.at_const(id).kind != NodeKind::NODE_EXTEND {
                continue;
            }
            let td = a.resolution_def(a.ext(id).extend_def.target_type);
            if td.node == NODE_NONE {
                continue;
            }
            let ta = p.module_ast_const(td.module);
            if a.ext_extend(id).is_generative || ta.at_const(td.node).kind == NodeKind::NODE_STRUCT && ta.ext_agg(
                td.node,
            ).is_generative {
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

fn call_info_mono_use(
    p: &loader::Package,
    a: &Ast,
    call_node: NodeId,
    ci_v: u64,
    out_def: &mut DefId,
    out_mu: &mut MonoUse,
) bool {
    let tgt = DefId { module: (ci_v >> 40) as ModuleId, node: (ci_v >> 8 & 0xFFFFFFFFu64) as NodeId };
    if tgt.node == NODE_NONE || tgt.module as usize >= p.modules.len() || !p.modules[tgt.module as usize].has_ast {
        return false;
    }
    let cn = a.at_const(call_node);
    if cn.kind != NodeKind::NODE_CALL {
        return false;
    }
    let callee_id = cn.as_data.call.callee;
    if callee_id == NODE_NONE || a.at_const(callee_id).kind != NodeKind::NODE_MEMBER {
        return false;
    }
    let mut rty = a.type_of(a.at_const(callee_id).as_data.member.object);
    if rty == TYPE_NONE {
        return false;
    }
    let mut ry = tt_get(p, rty);
    if ry.kind == TypeKind::TYPE_REFERENCE || ry.kind == TypeKind::TYPE_POINTER {
        rty = ry.as_data.elem;
        if rty == TYPE_NONE {
            return false;
        }
        ry = tt_get(p, rty);
    }
    if ry.kind != TypeKind::TYPE_INSTANCE {
        return false;
    }
    let it = tt_inst(p, ry.as_data.inst);
    let mut u = MonoUse { node: call_node, args: [TYPE_NONE; 8], n: 0 };
    for k in 0..it.n {
        if u.n < 8 {
            u.args[u.n as usize] = it.args[k as usize];
            u.n += 1;
        }
    }
    let ms = a.mono_slot(call_node);
    if ms != 0 {
        let own = *a.mono.at((ms - 1) as usize);
        let mut gp_tmp: [NodeId; 8] = [NODE_NONE; 8];
        let ng_tot = p.modules[tgt.module as usize].ast.get_ref().fn_enclosing_generics(tgt.node, &mut gp_tmp);
        if u.n as u32 + own.n as u32 == ng_tot {
            for k in 0..own.n {
                if u.n < 8 {
                    u.args[u.n as usize] = own.args[k as usize];
                    u.n += 1;
                }
            }
        }
    }
    if u.n == 0 {
        return false;
    }
    *out_def = tgt;
    *out_mu = u;
    return true;
}

// Sorted source byte span `[start, end]` of a function or method used to map call/mono sites
// back to their enclosing function during transitive generative-type discovery.
struct FnSpanEntry {
    start: u32,
    end: u32,
    node: NodeId,
}

// Per-module lazy cache built on demand by `discover_transitive` so repeated monomorphization
// worklist pops avoid re-scanning AST tables, `Free::free` methods, and call sites.
struct ModDiscCache {
    gen_tys_ready: bool,
    gen_tys: Vector<TypeId>, // Non-concrete types in this module mentioning a generative struct
    free_ready: bool,
    free_by_decl: Map<NodeId, Vector<NodeId>>, // Struct decl -> its `extend T as Free { fn free }`
    calls_ready: bool,
    calls_by_fn: Map<NodeId, Vector<u32>>, // Enclosing fn -> indices into `call_defs`/`call_mus`
    call_defs: Vector<DefId>,
    call_mus: Vector<MonoUse>,
}

extend ModDiscCache {
    fn new() ModDiscCache {
        return ModDiscCache {
            gen_tys_ready: false,
            gen_tys: Vector::<TypeId>::new(),
            free_ready: false,
            free_by_decl: Map::<NodeId, Vector<NodeId>>::new(),
            calls_ready: false,
            calls_by_fn: Map::<NodeId, Vector<u32>>::new(),
            call_defs: Vector::<DefId>::new(),
            call_mus: Vector::<MonoUse>::new(),
        };
    }
}

fn decl_mentions_gen(
    p: &loader::Package,
    dm: ModuleId,
    dn: NodeId,
    ty_cache: &mut Vector<u8>,
    decl_cache: &mut Map<u64, u8>,
) bool {
    if dn == NODE_NONE || dm as usize >= p.modules.len() || !p.modules[dm as usize].has_ast {
        return false;
    }
    let key = dm as u64 << 32 | dn as u64;
    if let Some(v) = decl_cache.get(&key) {
        return *v == 2;
    }
    decl_cache.insert(key, 1);
    let da = p.modules[dm as usize].ast.get_ref();
    if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
        return false;
    }
    let agg = da.ext_agg(dn);
    if agg.is_generative {
        decl_cache.insert(key, 2);
        return true;
    }
    for fi in 0..agg.members.len {
        let fid = da.list(agg.members)[fi as usize];
        if da.at_const(fid).kind == NodeKind::NODE_FIELD {
            let ft = da.type_of(fid);
            if ty_mentions_gen(p, ft, ty_cache, decl_cache) {
                decl_cache.insert(key, 2);
                return true;
            }
        }
    }
    return false;
}

fn ty_mentions_gen(p: &loader::Package, t: TypeId, ty_cache: &mut Vector<u8>, decl_cache: &mut Map<u64, u8>) bool {
    if t == TYPE_NONE || t == TYPE_ERROR {
        return false;
    }
    let g_len = p.tt.deref().get_ref().len();
    if t as usize >= g_len {
        return false;
    }
    if ty_cache.len() < g_len {
        ty_cache.resize_default(g_len);
    }
    let c = ty_cache[t as usize];
    if c != 0 {
        return c == 2;
    }
    ty_cache[t as usize] = 1;
    let y = tt_get(p, t);
    let mut res = false;
    if y.kind == TypeKind::TYPE_STRUCT {
        res = decl_mentions_gen(p, y.module, y.as_data.decl, ty_cache, decl_cache);
    } else if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_ASSOC {
        let it = tt_inst(p, y.as_data.inst);
        if y.kind == TypeKind::TYPE_INSTANCE && decl_mentions_gen(p, it.module, it.decl, ty_cache, decl_cache) {
            res = true;
        } else {
            for k in 0..it.n {
                if ty_mentions_gen(p, it.args[k as usize], ty_cache, decl_cache) {
                    res = true;
                    break;
                }
            }
        }
    } else if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
        res = ty_mentions_gen(p, y.as_data.elem, ty_cache, decl_cache);
    } else if y.arr_like() {
        res = ty_mentions_gen(p, y.as_data.arr.elem, ty_cache, decl_cache);
    } else if y.kind == TypeKind::TYPE_FUNCTION && y.fn_sig() {
        let it = tt_inst(p, y.as_data.inst);
        for k in 0..it.n {
            if ty_mentions_gen(p, it.args[k as usize], ty_cache, decl_cache) {
                res = true;
                break;
            }
        }
    }
    ty_cache[t as usize] = if res {
        2
    } else {
        1
    };
    return res;
}

fn disc_fn_span(ca: &Ast, fid: NodeId) FnSpanEntry {
    let mut sp = ca.at_const(fid).span;
    if ca.at_const(fid).kind == NodeKind::NODE_FUNCTION {
        let bnode = ca.ext(fid).function.body;
        if bnode != NODE_NONE && bnode != NODE_BODY_MASK {
            let bsp = ca.at_const(bnode).span;
            if bsp.end > sp.end {
                sp.end = bsp.end;
            }
        }
    }
    return FnSpanEntry { start: sp.start, end: sp.end, node: fid };
}

const fn disc_find_enclosing_fn(spans: &Vector<FnSpanEntry>, ns: tok::Span) NodeId {
    if spans.len() == 0 {
        return NODE_NONE;
    }
    let mut lo: usize = 0;
    let mut hi: usize = spans.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if spans.at(mid).start <= ns.start {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 {
        return NODE_NONE;
    }
    let e = spans.at(lo - 1);
    if ns.start >= e.start && ns.end <= e.end {
        return e.node;
    }
    return NODE_NONE;
}

fn ensure_mod_free_fns(p: &loader::Package, dm: ModuleId, mc: &mut ModDiscCache) {
    if mc.free_ready {
        return;
    }
    mc.free_ready = true;
    let da = p.modules[dm as usize].ast.get_ref();
    let items = da.at_const(da.root).as_data.program.items;
    let src = p.modules[dm as usize].source.as_str();
    for item_i in 0..items.len {
        let eid = da.list(items)[item_i as usize];
        if da.at_const(eid).kind != NodeKind::NODE_EXTEND {
            continue;
        }
        let ed = da.ext_extend(eid);
        if ed.interface_type == NODE_NONE {
            continue;
        }
        let td = da.resolution_def(ed.target_type);
        if td.module != dm || td.node == NODE_NONE {
            continue;
        }
        for mi in 0..ed.items.len {
            let mid = da.list(ed.items)[mi as usize];
            if da.at_const(mid).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let mn = da.ext_name(mid);
            let ms = da.at_const(mn).as_data.name.text;
            if src.slice(ms.start as usize, ms.end as usize) == "free" {
                if let Some(v) = mc.free_by_decl.get_mut(&td.node) {
                    v.push(mid);
                } else {
                    let mut v = Vector::<NodeId>::new();
                    v.push(mid);
                    mc.free_by_decl.insert(td.node, v);
                }
            }
        }
    }
}

fn ensure_mod_gen_tys(
    p: &loader::Package,
    m: ModuleId,
    mc: &mut ModDiscCache,
    ty_cache: &mut Vector<u8>,
    decl_cache: &mut Map<u64, u8>,
) {
    if mc.gen_tys_ready {
        return;
    }
    mc.gen_tys_ready = true;
    let ca = p.modules[m as usize].ast.get_ref();
    let mut seen = Set::<TypeId>::new();
    for i in 0..ca.types.len() {
        let t = *ca.types.at(i);
        if t != TYPE_NONE && !seen.contains(&t) {
            seen.insert(t);
            if !tt_get(p, t).concrete && ty_mentions_gen(p, t, ty_cache, decl_cache) {
                mc.gen_tys.push(t);
            }
        }
    }
    for i in 0..ca.b.types.len() {
        let t = *ca.b.types.at(i);
        if t != TYPE_NONE && !seen.contains(&t) {
            seen.insert(t);
            if !tt_get(p, t).concrete && ty_mentions_gen(p, t, ty_cache, decl_cache) {
                mc.gen_tys.push(t);
            }
        }
    }
}

fn ensure_mod_calls(p: &loader::Package, m: ModuleId, mc: &mut ModDiscCache) {
    if mc.calls_ready {
        return;
    }
    mc.calls_ready = true;
    let ca = p.modules[m as usize].ast.get_ref();
    let items = ca.at_const(ca.root).as_data.program.items;
    let mut spans = Vector::<FnSpanEntry>::new();
    for item_i in 0..items.len {
        let id = ca.list(items)[item_i as usize];
        let k = ca.at_const(id).kind;
        if k == NodeKind::NODE_FUNCTION {
            let e = disc_fn_span(ca, id);
            if e.end > e.start {
                spans.push(e);
            }
        } else if k == NodeKind::NODE_EXTEND {
            let ed = ca.ext_extend(id);
            for mi in 0..ed.items.len {
                let mid = ca.list(ed.items)[mi as usize];
                if ca.at_const(mid).kind == NodeKind::NODE_FUNCTION {
                    let e = disc_fn_span(ca, mid);
                    if e.end > e.start {
                        spans.push(e);
                    }
                }
            }
        } else if k == NodeKind::NODE_INTERFACE {
            let idf = ca.ext(id).interface_def;
            for mi in 0..idf.items.len {
                let mid = ca.list(idf.items)[mi as usize];
                if ca.at_const(mid).kind == NodeKind::NODE_FUNCTION {
                    let e = disc_fn_span(ca, mid);
                    if e.end > e.start {
                        spans.push(e);
                    }
                }
            }
        }
    }
    for i in 1..spans.len() {
        let key = *spans.at(i);
        let mut j = i;
        while j > 0 && spans.at(j - 1).start > key.start {
            spans.set(j, *spans.at(j - 1));
            j -= 1;
        }
        spans.set(j, key);
    }
    if spans.len() == 0 {
        return;
    }
    for i in 0..ca.mono.len() {
        let u2 = *ca.mono.at(i);
        if u2.n == 0 {
            continue;
        }
        let fn_id = disc_find_enclosing_fn(&spans, ca.at_const(u2.node).span);
        if fn_id == NODE_NONE {
            continue;
        }
        let tgt2 = mono_target_def(ca, u2.node);
        if tgt2.node == NODE_NONE {
            continue;
        }
        let cidx = mc.call_defs.len() as u32;
        mc.call_defs.push(tgt2);
        mc.call_mus.push(u2);
        if let Some(v) = mc.calls_by_fn.get_mut(&fn_id) {
            v.push(cidx);
        } else {
            let mut v = Vector::<u32>::new();
            v.push(cidx);
            mc.calls_by_fn.insert(fn_id, v);
        }
    }
    for ck in ca.call_info.keys() {
        let cid = *ck;
        let fn_id = disc_find_enclosing_fn(&spans, ca.at_const(cid).span);
        if fn_id == NODE_NONE {
            continue;
        }
        if let Some(vp) = ca.call_info.get(ck) {
            let mut tgt2 = DefId { module: 0, node: NODE_NONE };
            let mut u2 = MonoUse { node: NODE_NONE, args: [TYPE_NONE; 8], n: 0 };
            if call_info_mono_use(p, ca, cid, *vp, &mut tgt2, &mut u2) {
                let cidx = mc.call_defs.len() as u32;
                mc.call_defs.push(tgt2);
                mc.call_mus.push(u2);
                if let Some(v) = mc.calls_by_fn.get_mut(&fn_id) {
                    v.push(cidx);
                } else {
                    let mut v = Vector::<u32>::new();
                    v.push(cidx);
                    mc.calls_by_fn.insert(fn_id, v);
                }
            }
        }
    }
}

// Transitively instantiate all concrete generative struct types reachable through generic
// calls, `call_info` method dispatches, struct fields, and `Free::free` impls.
// Seeds from concrete `MonoUse` sites and newly interned `TYPE_INSTANCE` entries since `prev_tt_len`,
// then runs a bounded BFS (`<= 8192` pops) substituting into `Package.tt` for `discover_new_gen_tys`.
fn discover_transitive(
    p: &mut loader::Package,
    visited_mono: &mut Set<u64>,
    round: u32,
    modified_mods: &Set<ModuleId>,
    prev_tt_len: &mut usize,
) {
    let mut ty_cache = Vector::<u8>::new();
    let mut decl_cache = Map::<u64, u8>::new();
    let mut mod_caches = Vector::<ModDiscCache>::with_capacity(p.modules.len());
    for _ in 0..p.modules.len() {
        mod_caches.push(ModDiscCache::new());
    }
    let mut work_def = Vector::<DefId>::new();
    let mut work_mu = Vector::<MonoUse>::new();
    // Seed worklist from concrete `mono` and `call_info` sites in user (or newly modified) modules.
    for m in 0..p.modules.len() {
        if !is_user_mod(p, m as ModuleId) {
            continue;
        }
        if round > 0 && !modified_mods.contains(&(m as ModuleId)) {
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
                let arg = u.args[k as usize];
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
        for ck in a.call_info.keys() {
            if let Some(vp) = a.call_info.get(ck) {
                let ci_v = *vp;
                let mut tgt = DefId { module: 0, node: NODE_NONE };
                let mut u = MonoUse { node: NODE_NONE, args: [TYPE_NONE; 8], n: 0 };
                if !call_info_mono_use(p, a, *ck, ci_v, &mut tgt, &mut u) {
                    continue;
                }
                let mut concrete = true;
                let mut h: u64 = (tgt.module as u64).wrapping_mul(1099511628211u64) ^ tgt.node as u64;
                for k in 0..u.n {
                    let arg = u.args[k as usize];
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
    }
    // Inspect newly interned concrete `TYPE_INSTANCE`s whose fields or `Free::free` mention generative types.
    let mut inst_tys = Vector::<TypeId>::new();
    {
        let g = p.tt.deref().get_ref();
        let tid_start = if *prev_tt_len > 1 {
            *prev_tt_len
        } else {
            1
        };
        for tid in tid_start..g.len() {
            let y = *g.at(tid);
            if y.kind == TypeKind::TYPE_INSTANCE && y.concrete {
                inst_tys.push(tid as TypeId);
            }
        }
        *prev_tt_len = g.len();
    }
    for ii in 0..inst_tys.len() {
        let t = inst_tys[ii];
        let y = tt_get(p, t);
        let it = tt_inst(p, y.as_data.inst);
        let dm = it.module;
        let dn = it.decl;
        if dm as usize >= p.modules.len() || !p.modules[dm as usize].has_ast {
            continue;
        }
        let h: u64 = 0x9E3779B97F4A7C15u64 ^ (t as u64).wrapping_mul(1099511628211u64);
        if visited_mono.contains(&h) {
            continue;
        }
        visited_mono.insert(h);
        if !decl_mentions_gen(p, dm, dn, &mut ty_cache, &mut decl_cache) {
            continue;
        }
        let mut gp = [DefId { module: 0, node: NODE_NONE }; 8];
        let mut ga = [TYPE_NONE; 8];
        let mut gn: i32 = 0;
        let mut ftys = Vector::<TypeId>::new();
        {
            let da = p.modules[dm as usize].ast.get_ref();
            if da.at_const(dn).kind != NodeKind::NODE_STRUCT || da.ext_agg(dn).is_generative {
                continue;
            }
            let agg = da.ext_agg(dn);
            while gn < agg.generics.len as i32 && gn < it.n as i32 && gn < 8 {
                gp[gn as usize] = DefId { module: dm, node: da.list(agg.generics)[gn as usize] };
                ga[gn as usize] = it.args[gn as usize];
                gn += 1;
            }
            for fi in 0..agg.members.len {
                let fid = da.list(agg.members)[fi as usize];
                if da.at_const(fid).kind == NodeKind::NODE_FIELD {
                    let ft = da.type_of(fid);
                    if ft != TYPE_NONE && !tt_get(p, ft).concrete && ty_mentions_gen(
                        p,
                        ft,
                        &mut ty_cache,
                        &mut decl_cache,
                    ) {
                        ftys.push(ft);
                    }
                }
            }
        }
        for fi in 0..ftys.len() {
            let _ = subst_pub_ty(p, ftys[fi], &gp[0], &ga[0], gn);
        }
        ensure_mod_free_fns(p, dm, mod_caches.index_mut(dm as usize));
        if let Some(free_fns) = mod_caches.at(dm as usize).free_by_decl.get(&dn) {
            for fi in 0..free_fns.len() {
                let mid = *free_fns.at(fi);
                let tgt_f = DefId { module: dm, node: mid };
                let mut hf: u64 = (tgt_f.module as u64).wrapping_mul(1099511628211u64) ^ tgt_f.node as u64;
                let mut u_f = MonoUse { node: mid, args: [TYPE_NONE; 8], n: it.n };
                for k in 0..it.n {
                    let a_k = it.args[k as usize];
                    u_f.args[k as usize] = a_k;
                    hf = (hf ^ a_k as u64).wrapping_mul(1099511628211u64);
                }
                if !visited_mono.contains(&hf) {
                    visited_mono.insert(hf);
                    work_def.push(tgt_f);
                    work_mu.push(u_f);
                }
            }
        }
    }
    // Bounded BFS propagating concrete generic arguments through callee bodies and nested calls.
    let mut wi: usize = 0;
    while wi < work_mu.len() && wi < 8192 {
        let tgt = *work_def.at(wi);
        let u = *work_mu.at(wi);
        wi += 1;
        if tgt.module as usize >= p.modules.len() || !p.modules[tgt.module as usize].has_ast {
            continue;
        }
        let mut gp_nodes: [NodeId; 8] = [NODE_NONE; 8];
        let ng = p.modules[tgt.module as usize].ast.get_ref().fn_enclosing_generics(tgt.node, &mut gp_nodes);
        if ng == 0 {
            continue;
        }
        let mut gp = [DefId { module: 0, node: NODE_NONE }; 8];
        let mut ga = [TYPE_NONE; 8];
        let mut gn: i32 = 0;
        while gn < ng as i32 && gn < u.n as i32 && gn < 8 {
            gp[gn as usize] = DefId { module: tgt.module, node: gp_nodes[gn as usize] };
            ga[gn as usize] = u.args[gn as usize];
            gn += 1;
        }
        let tm = tgt.module as usize;
        ensure_mod_gen_tys(p, tgt.module, mod_caches.index_mut(tm), &mut ty_cache, &mut decl_cache);
        ensure_mod_calls(p, tgt.module, mod_caches.index_mut(tm));
        let ngt = mod_caches.at(tm).gen_tys.len();
        for i in 0..ngt {
            let gt = mod_caches.at(tm).gen_tys[i];
            let _ = subst_pub_ty(p, gt, &gp[0], &ga[0], gn);
        }
        if let Some(cidxs) = mod_caches.at(tm).calls_by_fn.get(&tgt.node) {
            let nc = cidxs.len();
            for i in 0..nc {
                let cidx = (*cidxs.at(i)) as usize;
                let tgt2 = *mod_caches.at(tm).call_defs.at(cidx);
                let u2 = *mod_caches.at(tm).call_mus.at(cidx);
                let mut su = MonoUse { node: u2.node, args: [TYPE_NONE; 8], n: u2.n };
                let mut concrete = true;
                let mut h2: u64 = (tgt2.module as u64).wrapping_mul(1099511628211u64) ^ tgt2.node as u64;
                for k in 0..u2.n {
                    let raw_a = u2.args[k as usize];
                    let sa = if raw_a != TYPE_NONE {
                        subst_pub_ty(p, raw_a, &gp[0], &ga[0], gn)
                    } else {
                        TYPE_NONE
                    };
                    if sa == TYPE_NONE || !tt_get(p, sa).concrete {
                        concrete = false;
                        break;
                    }
                    su.args[k as usize] = sa;
                    h2 = (h2 ^ sa as u64).wrapping_mul(1099511628211u64);
                }
                if concrete && !visited_mono.contains(&h2) {
                    visited_mono.insert(h2);
                    work_def.push(tgt2);
                    work_mu.push(su);
                }
            }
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
            if da.at_const(it.decl).kind == NodeKind::NODE_STRUCT && da.ext_agg(it.decl).is_generative {
                found.push(t);
            }
        } else if y.kind == TypeKind::TYPE_STRUCT {
            let da = p.module_ast_const(y.module);
            if da.at_const(y.as_data.decl).kind == NodeKind::NODE_STRUCT && da.ext_agg(y.as_data.decl).is_generative && da.ext(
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

// Synthesized or rewritten item queued for re-typechecking at the end of a `desugar_package` round.
// `origin_mod` and `inst_label` attach "in expansion of ..." diagnostic context on failure.
struct PendingCheck {
    home_mod: ModuleId,
    node: NodeId,
    origin_mod: ModuleId,
    inst_label: String,
}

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
                    let fk = a.at_const(a.list(fs)[j as usize]).kind;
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
                let id = a.list(top)[i as usize];
                let k = a.at_const(id).kind;
                if k == NodeKind::NODE_FUNCTION && a.ext(id).function.generics.len == 0 && a.ext(id).function.body != NODE_NONE {
                    items.push(id);
                } else if k == NodeKind::NODE_CONST {
                    items.push(id);
                } else if k == NodeKind::NODE_EXTEND && !p.is_gen_tmpl_ext(m as ModuleId, id) && a.ext(id).extend_def.generics.len == 0 {
                    let eits = a.ext(id).extend_def.items;
                    for j in 0..eits.len {
                        let mid = a.list(eits)[j as usize];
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
    let ng = p.module_ast_const(td.module).ext(td.node).aggregate.generics.len;
    if ng == 0 {
        return p.tt.deref_mut().get_mut().intern_g(
            Ty { kind: TYPE_STRUCT, qualifier: 0, concrete: true, module: td.module, as_data: TyAs { decl: td.node } },
        );
    }
    if mu.n >= ng as u8 {
        let mut ta = [TYPE_NONE; 8];
        for ai in 0..ng {
            let arg = mu.args[ai as usize];
            if arg == TYPE_NONE || !tt_get(p, arg).concrete {
                return TYPE_NONE;
            }
            ta[ai as usize] = arg;
        }
        return p.tt.deref_mut().get_mut().intern_instance_g(td.module, td.node, ta[0..ng as usize]);
    }
    return TYPE_NONE;
}

fn gen_ty_if_known(p: &loader::Package, raw: TypeId) TypeId {
    let t = strip_ref_ptr(p, raw);
    return pick(t != TYPE_NONE && p.gen_ty_of(t) != TYPE_NONE, t, TYPE_NONE);
}

// Record of a concrete method synthesized from a generative `extend` block for `inst_ty`
// (`synth_ty` is the post-remap concrete struct type, used to redirect method/operator calls).
struct SynthGenMethod {
    ext_mod: ModuleId,
    ext_node: NodeId,
    inst_ty: TypeId,
    synth_ty: TypeId,
    name: String,
    synth_fn: DefId,
}

const fn find_synth_gen_method(
    list: &Vector<SynthGenMethod>,
    ext_mod: ModuleId,
    ext_node: NodeId,
    inst_ty: TypeId,
    name: str,
) DefId {
    for i in 0..list.len() {
        let e = list.at(i);
        if e.ext_mod == ext_mod && e.ext_node == ext_node && (e.inst_ty == inst_ty || e.synth_ty != TYPE_NONE && e.synth_ty == inst_ty) && e.name.as_str() == name {
            return e.synth_fn;
        }
    }
    return DefId { module: 0, node: NODE_NONE };
}

// Collect call, operator, and sequence-pattern redirects against template extends before
// deep-remapping `Ast.types`, because lookup keys use the pre-remap generative `TypeId`s.
fn rewrite_package(
    p: &mut loader::Package,
    synth_fields: &Map<TypeId, Vector<DefId>>,
    synth_methods: &Vector<SynthGenMethod>,
) {
    let mut ty_memo = Vector::<TypeId>::new();
    ty_memo.resize_default(p.tt.deref().get_ref().len());
    for m in 0..p.modules.len() {
        if !is_user_mod(p, m as ModuleId) {
            continue;
        }
        let n_ci_nodes = p.modules[m].ast.get_ref().nnodes();
        let nb = p.modules[m].ast.get_ref().nodes.len();
        let mut call_fixes = Vector::<(NodeId, DefId, u8)>::new();
        let mut op_fixes = Vector::<(NodeId, DefId)>::new();
        let mut redir_mono = Map::<NodeId, DefId>::new();
        let mut cand_calls = Vector::<(NodeId, ModuleId, NodeId, u8, NodeId)>::new();
        {
            let ast_r = p.modules[m].ast.get_ref();
            for ok_k in ast_r.op_method.keys() {
                let nid = *ok_k;
                if let Some(ov) = ast_r.op_method.get(ok_k) {
                    let fmod = (*ov >> 32) as ModuleId;
                    let fdecl = (*ov & 0xFFFFFFFFu64) as NodeId;
                    let ext = p.module_ast_const(fmod).container_of(fdecl);
                    if ext != NODE_NONE && p.is_gen_tmpl_ext(fmod, ext) {
                        let nk = ast_r.at_const(nid).kind;
                        let sub = if nk == NodeKind::NODE_BINARY {
                            ast_r.at_const(nid).as_data.binary.left
                        } else if nk == NodeKind::NODE_UNARY {
                            ast_r.at_const(nid).as_data.unary.operand
                        } else if nk == NodeKind::NODE_INDEX {
                            ast_r.at_const(nid).as_data.index.object
                        } else {
                            NODE_NONE
                        };
                        let oty = if sub != NODE_NONE {
                            strip_ref_ptr(p, ast_r.type_of(sub))
                        } else {
                            TYPE_NONE
                        };
                        if oty != TYPE_NONE {
                            let sfn = p.gen_fn_of(fmod, fdecl, oty);
                            if sfn.node != NODE_NONE {
                                op_fixes.push((nid, sfn));
                                redir_mono.insert(nid, sfn);
                            }
                        }
                    }
                }
            }
            for ck in ast_r.call_info.keys() {
                let nid = *ck;
                if ast_r.at_const(nid).kind != NodeKind::NODE_CALL {
                    continue;
                }
                if let Some(ci_v) = ast_r.call_info.get(ck) {
                    let fmod = (*ci_v >> 40) as ModuleId;
                    let fdecl = (*ci_v >> 8 & 0xFFFFFFFFu64) as NodeId;
                    let skip = (*ci_v & 0xFFu64) as u8;
                    let fa = p.module_ast_const(fmod);
                    let ext = fa.container_of(fdecl);
                    if ext != NODE_NONE && p.is_gen_tmpl_ext(fmod, ext) {
                        cand_calls.push((nid, fmod, fdecl, skip, ext));
                    }
                }
            }
        }
        for cci in 0..cand_calls.len() {
            let (nid, fmod, fdecl, skip, ext) = *cand_calls.at(cci);
            let td = p.module_ast_const(fmod).resolution_def(p.module_ast_const(fmod).ext(ext).extend_def.target_type);
            let (callee, cn) = {
                let ast_r = p.modules[m].ast.get_ref();
                let c = ast_r.at_const(nid).as_data.call.callee;
                (c, *ast_r.at_const(c))
            };
            let mut orig_ty = {
                let mu = p.modules[m].ast.get_ref().type_args(nid);
                orig_ty_from_mu(p, td, mu)
            };
            if orig_ty == TYPE_NONE {
                let mu = p.modules[m].ast.get_ref().type_args(callee);
                orig_ty = orig_ty_from_mu(p, td, mu);
            }
            if orig_ty == TYPE_NONE && cn.kind == NodeKind::NODE_MEMBER {
                let ob = cn.as_data.member.object;
                if cn.as_member().path {
                    let mu = p.modules[m].ast.get_ref().type_args(ob);
                    orig_ty = orig_ty_from_mu(p, td, mu);
                    if orig_ty == TYPE_NONE {
                        let ast_r = p.modules[m].ast.get_ref();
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
                    orig_ty = gen_ty_if_known(p, p.modules[m].ast.get_ref().type_of(ob));
                }
            }
            if orig_ty == TYPE_NONE && cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                let inner = cn.as_data.specialization.expression;
                let mu = p.modules[m].ast.get_ref().type_args(inner);
                orig_ty = orig_ty_from_mu(p, td, mu);
                if orig_ty == TYPE_NONE {
                    let ast_r = p.modules[m].ast.get_ref();
                    if ast_r.at_const(inner).kind == NodeKind::NODE_MEMBER {
                        orig_ty = gen_ty_if_known(p, ast_r.type_of(ast_r.at_const(inner).as_data.member.object));
                    }
                }
            }
            if orig_ty == TYPE_NONE && td.node != NODE_NONE && p.module_ast_const(td.module).ext(td.node).aggregate.generics.len == 0 {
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
                    if cn.kind == NodeKind::NODE_MEMBER && cn.as_member().path {
                        redir_mono.insert(cn.as_data.member.object, sfn);
                    } else if cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                        let inner = cn.as_data.specialization.expression;
                        redir_mono.insert(inner, sfn);
                        let ast_r = p.modules[m].ast.get_ref();
                        if ast_r.at_const(inner).kind == NodeKind::NODE_MEMBER && ast_r.at_const(inner).as_member().path {
                            redir_mono.insert(ast_r.at_const(inner).as_data.member.object, sfn);
                        }
                    }
                }
            }
        }
        for oi in 0..op_fixes.len() {
            let (nid, sfn) = *op_fixes.at(oi);
            p.modules[m].ast.get_mut().op_method.insert(nid, sfn.module as u64 << 32 | sfn.node as u64);
        }
        let n_seq_pats = p.modules[m].ast.get_ref().seq_pats.len();
        for si in 0..n_seq_pats {
            let sp0 = *p.modules[m].ast.get_ref().seq_pats.at(si);
            let oty = strip_ref_ptr(p, sp0.recv_ty);
            if oty != TYPE_NONE {
                let mut sp1 = sp0;
                let mut changed = false;
                if sp0.len_md.node != NODE_NONE {
                    let ext = p.module_ast_const(sp0.len_md.module).container_of(sp0.len_md.node);
                    if ext != NODE_NONE && p.is_gen_tmpl_ext(sp0.len_md.module, ext) {
                        let sfn = p.gen_fn_of(sp0.len_md.module, sp0.len_md.node, oty);
                        if sfn.node != NODE_NONE {
                            sp1.len_md = sfn;
                            changed = true;
                        }
                    }
                }
                if sp0.index_md.node != NODE_NONE {
                    let ext = p.module_ast_const(sp0.index_md.module).container_of(sp0.index_md.node);
                    if ext != NODE_NONE && p.is_gen_tmpl_ext(sp0.index_md.module, ext) {
                        let sfn = p.gen_fn_of(sp0.index_md.module, sp0.index_md.node, oty);
                        if sfn.node != NODE_NONE {
                            sp1.index_md = sfn;
                            changed = true;
                        }
                    }
                }
                if sp0.range_md.node != NODE_NONE {
                    let ext = p.module_ast_const(sp0.range_md.module).container_of(sp0.range_md.node);
                    if ext != NODE_NONE && p.is_gen_tmpl_ext(sp0.range_md.module, ext) {
                        let sfn = p.gen_fn_of(sp0.range_md.module, sp0.range_md.node, oty);
                        if sfn.node != NODE_NONE {
                            sp1.range_md = sfn;
                            changed = true;
                        }
                    }
                }
                if changed {
                    p.modules[m].ast.get_mut().seq_pats.set(si, sp1);
                }
            }
        }
        let n_mvs = p.modules[m].ast.get_ref().match_views.len();
        for mi in 0..n_mvs {
            let mv0 = *p.modules[m].ast.get_ref().match_views.at(mi);
            let oty = strip_ref_ptr(p, mv0.recv_ty);
            if oty != TYPE_NONE && mv0.view_md.node != NODE_NONE {
                let ext = p.module_ast_const(mv0.view_md.module).container_of(mv0.view_md.node);
                if ext != NODE_NONE && p.is_gen_tmpl_ext(mv0.view_md.module, ext) {
                    let sfn = p.gen_fn_of(mv0.view_md.module, mv0.view_md.node, oty);
                    if sfn.node != NODE_NONE {
                        p.modules[m].ast.get_mut().match_views.index_mut(mi).view_md = sfn;
                    }
                }
            }
        }
        {
            let nmr = p.modules[m].ast.get_ref().gen_method_refs.len();
            for i in 0..nmr {
                let gmr = *p.modules[m].ast.get_ref().gen_method_refs.at(i);
                let msp = p.modules[m].ast.get_ref().at_const(gmr.node).as_data.name.text;
                let mname = String::from(p.modules[m].source.as_str().slice(msp.start as usize, msp.end as usize));
                let sfn = find_synth_gen_method(synth_methods, gmr.ext_mod, gmr.ext_node, gmr.inst_ty, &mname);
                if sfn.node != NODE_NONE {
                    p.modules[m].ast.get_mut().set_resolution_def(gmr.node, sfn);
                    if gmr.call_node != NODE_NONE {
                        let skip: u8 = switch p.modules[m].ast.get_ref().call_info.get(&gmr.call_node) {
                            Some(v) => (*v & 0xFFu64) as u8,
                            None => 0,
                        };
                        call_fixes.push((gmr.call_node, sfn, skip));
                        redir_mono.insert(gmr.call_node, sfn);
                    }
                }
            }
            p.modules[m].ast.get_mut().gen_method_refs.clear();
        }
        for ci in 0..call_fixes.len() {
            let (nid, sfn, skip) = *call_fixes.at(ci);
            let ast = p.modules[m].ast.get_mut();
            ast.call_info.insert(nid, sfn.module as u64 << 40 | sfn.node as u64 << 8 | skip as u64);
            let callee = ast.at_const(nid).as_data.call.callee;
            let cn = *ast.at_const(callee);
            if cn.kind == NodeKind::NODE_MEMBER {
                if cn.as_member().path {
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
        let mut any_ty_remapped = false;
        let nt = p.modules[m].ast.get_ref().types.len();
        for i in 0..nt {
            let t0 = *p.modules[m].ast.get_ref().types.at(i);
            if t0 != TYPE_NONE {
                let t1 = if t0 as usize < ty_memo.len() && ty_memo[t0 as usize] != TYPE_NONE {
                    ty_memo[t0 as usize]
                } else {
                    deep_remap_ty(p, t0, &mut ty_memo)
                };
                if t1 != t0 {
                    p.modules[m].ast.get_mut().types.set(i, t1);
                    any_ty_remapped = true;
                }
            }
        }
        let nbt = p.modules[m].ast.get_ref().b.types.len();
        for i in 0..nbt {
            let t0 = *p.modules[m].ast.get_ref().b.types.at(i);
            if t0 != TYPE_NONE {
                let t1 = if t0 as usize < ty_memo.len() && ty_memo[t0 as usize] != TYPE_NONE {
                    ty_memo[t0 as usize]
                } else {
                    deep_remap_ty(p, t0, &mut ty_memo)
                };
                if t1 != t0 {
                    p.modules[m].ast.get_mut().b.types.set(i, t1);
                    any_ty_remapped = true;
                }
            }
        }
        for i in 0..p.modules[m].ast.get_ref().gen_field_refs.len() {
            let gfr = *p.modules[m].ast.get_ref().gen_field_refs.at(i);
            if let Some(fvec) = synth_fields.get(&gfr.inst_ty) {
                if gfr.field_idx as usize < fvec.len() {
                    p.modules[m].ast.get_mut().set_resolution_def(gfr.node, *fvec.at(gfr.field_idx as usize));
                }
            }
        }
        p.modules[m].ast.get_mut().gen_field_refs.clear();
        if any_ty_remapped {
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
                if ca.at_const(cur.node).kind == NodeKind::NODE_STRUCT && ca.ext_agg(cur.node).is_generative {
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
        }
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
                let ext = fa.container_of(tgt.node);
                if ext != NODE_NONE && p.is_gen_synth(tgt.module, ext) {
                    let fg = if fa.at_const(tgt.node).kind == NodeKind::NODE_FUNCTION {
                        fa.ext(tgt.node).function.generics.len as u8
                    } else {
                        0u8
                    };
                    if fg == 0 {
                        u.n = 0;
                        p.modules[m].ast.get_mut().mono.set(i, u);
                        clear_mono_slot(p.modules[m].ast.get_mut(), u.node);
                        continue;
                    }
                    if u.n > fg {
                        let drop_n = u.n - fg;
                        for ai in 0..fg {
                            u.args[ai as usize] = u.args[(ai + drop_n) as usize];
                        }
                        u.n = fg;
                    }
                }
            }
            for k in 0..u.n {
                u.args[k as usize] = deep_remap_ty(p, u.args[k as usize], &mut ty_memo);
            }
            p.modules[m].ast.get_mut().mono.set(i, u);
        }
        for i in 0..p.modules[m].ast.get_ref().method_refs.len() {
            let r0 = *p.modules[m].ast.get_ref().method_refs.at(i);
            let r1 = deep_remap_ty(p, r0.recv, &mut ty_memo);
            p.modules[m].ast.get_mut().method_refs.index_mut(i).recv = r1;
            if r0.callee.node != NODE_NONE {
                let ext = p.module_ast_const(r0.callee.module).container_of(r0.callee.node);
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
                po.args[k as usize] = deep_remap_ty(p, po.args[k as usize], &mut ty_memo);
            }
            p.modules[m].ast.get_mut().proj_obs.set(i, po);
        }
        for i in 0..p.modules[m].ast.get_ref().dmd_uses.len() {
            let mut du = *p.modules[m].ast.get_ref().dmd_uses.at(i);
            du.owner = deep_remap_ty(p, du.owner, &mut ty_memo);
            for k in 0..du.n {
                du.args[k as usize] = deep_remap_ty(p, du.args[k as usize], &mut ty_memo);
            }
            p.modules[m].ast.get_mut().dmd_uses.set(i, du);
        }
        for i in 0..p.modules[m].ast.get_ref().frame_uses.len() {
            let f0 = *p.modules[m].ast.get_ref().frame_uses.at(i);
            for k in 0..f0.n {
                let a1 = deep_remap_ty(p, f0.args[k], &mut ty_memo);
                p.modules[m].ast.get_mut().frame_uses.index_mut(i).args[k] = a1;
            }
        }
        for i in 0..p.modules[m].ast.get_ref().bound_calls.len() {
            let t0 = p.modules[m].ast.get_ref().bound_calls.at(i).iface;
            p.modules[m].ast.get_mut().bound_calls.index_mut(i).iface = deep_remap_ty(p, t0, &mut ty_memo);
        }
        for i in 0..p.modules[m].ast.get_ref().seq_pats.len() {
            let s0 = *p.modules[m].ast.get_ref().seq_pats.at(i);
            let r1 = deep_remap_ty(p, s0.recv_ty, &mut ty_memo);
            let e1 = deep_remap_ty(p, s0.elem_ty, &mut ty_memo);
            let s1 = deep_remap_ty(p, s0.rest_ty, &mut ty_memo);
            let rg1 = deep_remap_ty(p, s0.range_ty, &mut ty_memo);
            let bc1 = deep_remap_ty(p, s0.index_bc, &mut ty_memo);
            let sp = p.modules[m].ast.get_mut().seq_pats.index_mut(i);
            sp.recv_ty = r1;
            sp.elem_ty = e1;
            sp.rest_ty = s1;
            sp.range_ty = rg1;
            sp.index_bc = bc1;
        }
        for i in 0..p.modules[m].ast.get_ref().match_views.len() {
            let mv0 = *p.modules[m].ast.get_ref().match_views.at(i);
            let r1 = deep_remap_ty(p, mv0.recv_ty, &mut ty_memo);
            let v1 = deep_remap_ty(p, mv0.view_ty, &mut ty_memo);
            let mv = p.modules[m].ast.get_mut().match_views.index_mut(i);
            mv.recv_ty = r1;
            mv.view_ty = v1;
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
                let r1 = deep_remap_ty(p, d0.recv[k as usize], &mut ty_memo);
                p.modules[m].ast.get_mut().deref_uses.index_mut(i).recv[k as usize] = r1;
            }
        }
        let mut used_changed = false;
        for i in 0..p.modules[m].ast.get_ref().used.len() {
            let u0 = p.modules[m].ast.get_ref().used[i];
            let u1 = deep_remap_ty(p, u0, &mut ty_memo);
            if u1 != u0 {
                p.modules[m].ast.get_mut().used[i] = u1;
                used_changed = true;
            }
        }
        if used_changed {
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
}

fn escape_c_str_lit(raw: str) String {
    let mut out = String::with_capacity(raw.len() + 4);
    out.push_byte(b'"');
    for i in 0..raw.len() {
        let b = raw[i];
        if b == b'\\' {
            out.push_str("\\\\");
        } else if b == b'"' {
            out.push_str("\\\"");
        } else if b == b'\n' {
            out.push_str("\\n");
        } else if b == b'\r' {
            out.push_str("\\r");
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
    return out;
}

const fn line_col_of(starts: &Vector<u32>, off: u32) (u32, u32) {
    let mut lo: usize = 0;
    let mut hi = starts.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if starts[mid] <= off {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let li = if lo == 0 {
        0
    } else {
        lo - 1
    };
    let line = li as u32 + 1;
    let col = off - starts[li] + 1;
    return (line, col);
}

/// Materialize implicit trailing `Caller` arguments for all recorded `@caller_location` calls.
/// Forwards an enclosing `@caller_location` parameter when present; otherwise synthesizes a
/// `Caller` literal at the call span and clears `Ast.caller_loc_calls`.
pub(package) fn materialize_caller_locations(p: &mut loader::Package) {
    let mut any = false;
    for mi in 0..p.modules.len() {
        if p.modules[mi].ast.get_ref().caller_loc_calls.len() != 0 {
            any = true;
            break;
        }
    }
    if !any {
        return;
    }
    sync_publish(p);
    let u32_ty = Ast::builtin(BuiltinType::BT_U32);
    for mi in 0..p.modules.len() {
        let ncalls = p.modules[mi].ast.get_ref().caller_loc_calls.len();
        if ncalls == 0 {
            continue;
        }
        let m = mi as ModuleId;
        let orig_len = if p.modules[mi].orig_src_len == 0xFFFFFFFF {
            p.modules[mi].source.len()
        } else {
            p.modules[mi].orig_src_len as usize
        };
        let starts = diag::line_starts_of(p.modules[mi].source.as_str()[0..orig_len]);
        let file_path = p.modules[mi].file.clone();
        let mut calls = Vector::<CallerLocCall>::with_capacity(ncalls);
        for k in 0..ncalls {
            calls.push(*p.modules[mi].ast.get_ref().caller_loc_calls.at(k));
        }
        p.modules[mi].ast.get_mut().caller_loc_calls.clear();
        for k in 0..calls.len() {
            let cl = calls[k];
            let call_sp = p.modules[mi].ast.get_ref().at_const(cl.call_id).span;
            let orig_args = p.modules[mi].ast.get_ref().at_const(cl.call_id).as_data.call.args;
            let mut new_args = Vector::<NodeId>::with_capacity(orig_args.len as usize + 1);
            for ai in 0..orig_args.len {
                new_args.push(p.modules[mi].ast.get_ref().list(orig_args)[ai as usize]);
            }
            let saved_sink = p.modules[mi].ast.get_ref().sink_body;
            p.modules[mi].ast.get_mut().sink_body = Ast::in_body(cl.call_id);

            let mut forwarded_param = NODE_NONE;
            if cl.enclosing_fn != NODE_NONE && p.modules[mi].ast.get_ref().attr_of(
                cl.enclosing_fn,
                AttrKind::ATTR_CALLER_LOCATION,
            ) != null {
                let ep = p.modules[mi].ast.get_ref().ext(cl.enclosing_fn).function.params;
                if ep.len != 0 {
                    forwarded_param = p.modules[mi].ast.get_ref().list(ep)[(ep.len - 1) as usize];
                }
            }

            let arg_id: NodeId;
            if forwarded_param != NODE_NONE {
                let pnm = p.modules[mi].ast.get_ref().at_const(forwarded_param).as_data.parameter.name;
                let psp = p.modules[mi].ast.get_ref().at_const(pnm).as_data.name.text;
                let pname = String::from_str(p.modules[mi].source.as_str()[psp.start as usize..psp.end as usize]);
                let id_sp = append_src(p, m, &pname);
                let ast = p.modules[mi].ast.get_mut();
                arg_id = ast.add(
                    Node { kind: NODE_IDENTIFIER, span: call_sp, as_data: NodeAs { name: NameData { text: id_sp } } },
                );
                ast.grow_sidetables();
                ast.set_resolution_def(arg_id, DefId { module: m, node: forwarded_param });
                ast.set_type(arg_id, cl.caller_ty);
            } else {
                let cy = tt_get(p, cl.caller_ty);
                let cdef = DefId { module: cy.module, node: cy.as_data.decl };
                let cmembers = p.modules[cdef.module as usize].ast.get_ref().ext(cdef.node).aggregate.members;
                let file_field = p.modules[cdef.module as usize].ast.get_ref().list(cmembers)[0];
                let mut file_ty = p.modules[cdef.module as usize].ast.get_ref().type_of(file_field);
                if file_ty == TYPE_NONE {
                    let ft_node = p.modules[cdef.module as usize].ast.get_ref().at_const(file_field).as_data.field.ty;
                    file_ty = p.modules[cdef.module as usize].ast.get_ref().type_of(ft_node);
                }
                let (line, col) = line_col_of(&starts, call_sp.start);

                let qfile = escape_c_str_lit(&file_path);
                let file_lit_sp = append_src(p, m, &qfile);
                let line_txt = format("{}", line);
                let line_lit_sp = append_src(p, m, &line_txt);
                let col_txt = format("{}", col);
                let col_lit_sp = append_src(p, m, &col_txt);
                let ty_sp = append_src(p, m, "Caller");
                let f_sp = append_src(p, m, "file");
                let l_sp = append_src(p, m, "line");
                let c_sp = append_src(p, m, "col");

                let ast = p.modules[mi].ast.get_mut();
                let ty_id = ast.add(
                    Node { kind: NODE_IDENTIFIER, span: call_sp, as_data: NodeAs { name: NameData { text: ty_sp } } },
                );
                let f_name = ast.add(
                    Node { kind: NODE_IDENTIFIER, span: call_sp, as_data: NodeAs { name: NameData { text: f_sp } } },
                );
                let f_val = ast.add(
                    Node {
                        kind: NODE_LITERAL,
                        span: call_sp,
                        as_data: NodeAs {
                            literal: LiteralData { token_type: tt::TokenType::StringLiteral, raw: file_lit_sp },
                        },
                    },
                );
                let fi_file = ast.add(
                    Node {
                        kind: NODE_FIELD_INITIALIZER,
                        span: call_sp,
                        as_data: NodeAs { field_initializer: FieldInitializerData { name: f_name, value: f_val } },
                    },
                );
                let l_name = ast.add(
                    Node { kind: NODE_IDENTIFIER, span: call_sp, as_data: NodeAs { name: NameData { text: l_sp } } },
                );
                let l_val = ast.add(
                    Node {
                        kind: NODE_LITERAL,
                        span: call_sp,
                        as_data: NodeAs {
                            literal: LiteralData { token_type: tt::TokenType::IntegerLiteral, raw: line_lit_sp },
                        },
                    },
                );
                let fi_line = ast.add(
                    Node {
                        kind: NODE_FIELD_INITIALIZER,
                        span: call_sp,
                        as_data: NodeAs { field_initializer: FieldInitializerData { name: l_name, value: l_val } },
                    },
                );
                let c_name = ast.add(
                    Node { kind: NODE_IDENTIFIER, span: call_sp, as_data: NodeAs { name: NameData { text: c_sp } } },
                );
                let c_val = ast.add(
                    Node {
                        kind: NODE_LITERAL,
                        span: call_sp,
                        as_data: NodeAs {
                            literal: LiteralData { token_type: tt::TokenType::IntegerLiteral, raw: col_lit_sp },
                        },
                    },
                );
                let fi_col = ast.add(
                    Node {
                        kind: NODE_FIELD_INITIALIZER,
                        span: call_sp,
                        as_data: NodeAs { field_initializer: FieldInitializerData { name: c_name, value: c_val } },
                    },
                );
                let mut fvec = Vector::<NodeId>::with_capacity(3);
                fvec.push(fi_file);
                fvec.push(fi_line);
                fvec.push(fi_col);
                let flist = commit_vec(ast, &fvec);
                arg_id = ast.add(
                    Node {
                        kind: NODE_STRUCT_INITIALIZER,
                        span: call_sp,
                        as_data: NodeAs {
                            struct_initializer: StructInitializerData { ty: ty_id, fields: flist, base: NODE_NONE },
                        },
                    },
                );
                ast.grow_sidetables();
                ast.set_resolution_def(ty_id, cdef);
                ast.set_type(ty_id, cl.caller_ty);
                ast.set_type(f_val, file_ty);
                ast.set_type(l_val, u32_ty);
                ast.set_type(c_val, u32_ty);
                ast.set_resolution_def(arg_id, cdef);
                ast.set_type(arg_id, cl.caller_ty);
            }

            new_args.push(arg_id);
            let ast = p.modules[mi].ast.get_mut();
            let nl = commit_vec(ast, &new_args);
            ast.at(cl.call_id).as_data.call.args = nl;
            ast.sink_body = saved_sink;
            ast.grow_sidetables();
        }
    }
}

/// Synthesize concrete structs and extends for generative types, unroll `inline for` literals,
/// lower SoA/AoSoA syntax to a fixpoint, and deep-remap all generative `TypeId`s and `DefId`s.
/// Returns `false` if any synthesized item fails typechecking; writes the first rendered
/// diagnostic into `first_err` when non-null.
pub(package) fn desugar_package(p: &mut loader::Package, first_err: *mut String) bool {
    if !p.has_generative_structs() {
        return true;
    }
    sync_publish(p);
    let tmpl_exts = collect_gen_tmpl_exts(p);
    let mut synth_structs = Map::<TypeId, DefId>::new();
    let mut synth_fields = Map::<TypeId, Vector<DefId>>::new();
    let mut synth_methods = Vector::<SynthGenMethod>::new();
    let mut synth_ext_done = Set::<u64>::new();
    let mut visited_mono = Set::<u64>::new();
    let mut unrolled_lits = Set::<u64>::new();
    let mut modified_mods = Set::<ModuleId>::new();
    let mut name_seq: u32 = 0;
    let mut ok = true;

    let mut prev_tt_len: usize = 1;
    for _round in 0..64 {
        discover_transitive(p, &mut visited_mono, _round as u32, &modified_mods, &mut prev_tt_len);
        let new_tys = discover_new_gen_tys(p);
        let mut pending = Vector::<PendingCheck>::new();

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
                let gens = ta.ext(tmpl_decl).aggregate.generics;
                while gn < gens.len as i32 && gn < it.n as i32 && gn < 8 {
                    gp[gn as usize] = DefId { module: tmpl_mod, node: ta.list(gens)[gn as usize] };
                    ga[gn as usize] = it.args[gn as usize];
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
            if tmpl_mod as usize < p.pub_map.len() && p.pub_map.at(tmpl_mod as usize).len() != 0 {
                let pm = p.pub_map.at(tmpl_mod as usize);
                for fi in 0..fields_copy.len() {
                    fields_copy.index_mut(fi).ty = pub_map1(pm, fields_copy.at(fi).ty);
                    fields_copy.index_mut(fi).src_ty = pub_map1(pm, fields_copy.at(fi).src_ty);
                }
            }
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
                cloner.copy_custom_attrs_of(gf.tmpl_mod, gf.tmpl_node, fnode);
                cloner.copy_metas_of(gf.tmpl_mod, gf.tmpl_node, fnode);
                if gf.src_node != NODE_NONE && (gf.src_mod != gf.tmpl_mod || gf.src_node != gf.tmpl_node) {
                    cloner.copy_metas_of(gf.src_mod, gf.src_node, fnode);
                    cloner.copy_custom_attrs_of(gf.src_mod, gf.src_node, fnode);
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
            cloner.copy_custom_attrs_of(tmpl_mod, tmpl_decl, sdecl);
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

        for ei in 0..tmpl_exts.len() {
            let ed = *tmpl_exts.at(ei);
            let ext_tgt = p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.target_type;
            let ext_is_gen = p.modules[ed.module as usize].ast.get_ref().ext_extend(ed.node).is_generative;
            let ext_gens_len = p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.generics.len;
            let td = p.modules[ed.module as usize].ast.get_ref().resolution_def(ext_tgt);
            if td.node == NODE_NONE {
                continue;
            }
            let tgt_is_gen_struct = p.module_ast_const(td.module).at_const(td.node).kind == NodeKind::NODE_STRUCT && p.module_ast_const(
                td.module,
            ).ext_agg(td.node).is_generative;
            let mut tgt_tys = Vector::<TypeId>::new();
            if tgt_is_gen_struct {
                for ti in 0..new_tys.len() {
                    tgt_tys.push(new_tys[ti]);
                }
            } else if ext_is_gen {
                if ext_gens_len == 0 {
                    let mut cty = p.modules[ed.module as usize].ast.get_ref().type_of(ext_tgt);
                    if cty == TYPE_NONE {
                        let p_ptr = p as *mut loader::Package;
                        let esrc = p.modules[ed.module as usize].source.as_str();
                        let mut checker = tc::TypeChecker::new(
                            p.modules[ed.module as usize].ast.get_mut(),
                            unsafe str::from_raw(esrc.ptr(), esrc.len()),
                            p_ptr,
                        );
                        cty = checker.lower_type_in(ed.module, ext_tgt);
                        sync_publish(p);
                        if ed.module as usize < p.pub_map.len() && p.pub_map.at(ed.module as usize).len() != 0 {
                            cty = pub_map1(p.pub_map.at(ed.module as usize), cty);
                        }
                    }
                    if cty != TYPE_NONE && cty != TYPE_ERROR {
                        tgt_tys.push(cty);
                    }
                } else {
                    for mm in 0..p.modules.len() {
                        if !p.modules[mm].has_ast {
                            continue;
                        }
                        let mr = &p.modules[mm].ast.get_ref().gen_method_refs;
                        for k in 0..mr.len() {
                            let g = *mr.at(k);
                            if g.ext_mod == ed.module && g.ext_node == ed.node && g.inst_ty != TYPE_NONE {
                                tgt_tys.push(g.inst_ty);
                            }
                        }
                    }
                    let tt_len = p.tt.deref().get_ref().len();
                    for tid_u in 1..tt_len {
                        let tid = tid_u as TypeId;
                        let y = tt_get(p, tid);
                        if y.kind == TypeKind::TYPE_INSTANCE && y.concrete {
                            let it = tt_inst(p, y.as_data.inst);
                            if it.module == td.module && it.decl == td.node {
                                tgt_tys.push(tid);
                            }
                        }
                    }
                }
            }
            for ti in 0..tgt_tys.len() {
                let orig_ty = tgt_tys[ti];
                let mut sdef = DefId { module: td.module, node: td.node };
                let mut has_sdef = false;
                if tgt_is_gen_struct {
                    switch synth_structs.get(&orig_ty) {
                        Some(d) => {
                            sdef = *d;
                            has_sdef = true;
                        },
                        None => {
                            continue;
                        },
                    }
                }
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
                        oga[k as usize] = it.args[k as usize];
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
                if ext_gens_len != 0 {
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
                }
                synth_ext_done.insert(ekey);
                let home_mod = if has_sdef {
                    sdef.module
                } else {
                    ed.module
                };
                let p_ptr = p as *mut loader::Package;
                let mut cloner = GenCloner::new(p_ptr, ed.module, home_mod);
                if has_sdef {
                    cloner.self_src = td;
                    cloner.self_dst = sdef;
                }
                let ext_gens = p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.generics;
                let mut k: i32 = 0;
                while k < ext_gens.len as i32 && k < ogn && k < 8 {
                    cloner.gp[k as usize] = DefId {
                        module: ed.module,
                        node: p.modules[ed.module as usize].ast.get_ref().list(ext_gens)[k as usize],
                    };
                    cloner.ga[k as usize] = oga[k as usize];
                    k += 1;
                }
                cloner.gn = k;
                let saved_sink = p.modules[home_mod as usize].ast.get_ref().sink_body;
                p.modules[home_mod as usize].ast.get_mut().sink_body = false;
                let cloned_lts = cloner.clone_list(p.modules[ed.module as usize].ast.get_ref().lifetimes_of(ed.node));
                let tgt_node = if has_sdef {
                    cloner.clone_node(ext_tgt)
                } else {
                    build_type_ast(p, home_mod, orig_ty, 0)
                };
                let iface_node = cloner.clone_node(
                    p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.interface_type,
                );
                let ext_items_nl = p.modules[ed.module as usize].ast.get_ref().ext(ed.node).extend_def.items;
                let mut dst_items = Vector::<NodeId>::new();
                let mut mnames = Vector::<String>::new();
                let mut src_fns = Vector::<NodeId>::new();
                cloner.unroll_extend_items(ext_items_nl, &mut dst_items, &mut mnames, &mut src_fns);
                let synth_ty = p.gen_ty_of(orig_ty);
                for j in 0..dst_items.len() {
                    let ditem = dst_items[j];
                    let sfn_src = src_fns[j];
                    if sfn_src != NODE_NONE {
                        let sdef_fn = DefId { module: home_mod, node: ditem };
                        if mnames.at(j).len() != 0 {
                            synth_methods.push(
                                SynthGenMethod {
                                    ext_mod: ed.module,
                                    ext_node: ed.node,
                                    inst_ty: orig_ty,
                                    synth_ty: synth_ty,
                                    name: mnames.at(j).clone(),
                                    synth_fn: sdef_fn,
                                },
                            );
                        }
                        p.gen_fn_put(ed.module, sfn_src, orig_ty, sdef_fn);
                        if synth_ty != TYPE_NONE && synth_ty != orig_ty {
                            p.gen_fn_put(ed.module, sfn_src, synth_ty, sdef_fn);
                        }
                    }
                }
                let esp = cloner.copy_span(p.modules[ed.module as usize].ast.get_ref().at_const(ed.node).span);
                let is_un = p.modules[ed.module as usize].ast.get_ref().ext_extend(ed.node).is_unsafe;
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
                                is_generative: false,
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
                cloner.copy_custom_attrs_of(ed.module, ed.node, sext);
                let da = p.modules[home_mod as usize].ast.get_mut();
                da.grow_sidetables();
                da.sink_body = saved_sink;
                append_top_item(p, home_mod, sext);
                p.gen_synth_items.insert(home_mod as u64 << 32 | sext as u64);
                modified_mods.insert(home_mod);
                for eci in 0..cloner.extra_consts.len() {
                    let ec = cloner.extra_consts[eci];
                    p.gen_synth_items.insert(home_mod as u64 << 32 | ec as u64);
                    pending.push(
                        PendingCheck {
                            home_mod: home_mod,
                            node: ec,
                            origin_mod: ed.module,
                            inst_label: canon_ty_str(p, orig_ty),
                        },
                    );
                }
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

        let did_unroll = unroll_user_struct_lits(p, &mut unrolled_lits, &mut modified_mods, &mut pending);
        let did_soa = if pending.len() == 0 && !did_unroll {
            desugar_soa_syntax(p, &mut modified_mods, &mut pending)
        } else {
            false
        };
        if pending.len() == 0 && !did_unroll && !did_soa {
            break;
        }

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

    rewrite_package(p, &synth_fields, &synth_methods);

    let n = p.modules.len();
    for m in 0..n {
        if modified_mods.contains(&(m as ModuleId)) {
            p.modules[m].ast.get_mut().last_use.clear();
        }
    }
    p.build_index();
    if modified_mods.len() != 0 {
        gitems::open(p);
        let sps = gitems::spans_all(p);
        let mut tedges = Vector::<u64>::new();
        let mut pre_edges = Vector::<u64>::new();
        for m in 0..n {
            let e0 = tedges.len();
            gitems::module_edges(p, m, &sps, &mut tedges, gitems::BODY_EDGE);
            if m >= p.root_module as usize {
                for ei in e0..tedges.len() {
                    pre_edges.push(tedges[ei] & ~gitems::BODY_EDGE);
                }
                gitems::builtin_edges(p, m, &sps, &mut pre_edges);
            }
        }
        gitems::build(p, &pre_edges);
        gitems::build_final(p, &tedges);
    }
    sync_publish(p);
    return true;
}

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
fn desugar_soa_syntax(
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
