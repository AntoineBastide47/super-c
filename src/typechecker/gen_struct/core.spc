// Generative struct AST synthesis helpers and template cloner.
import typechecker::gen_struct::desugar as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import module::loader as loader;
import typechecker::typechecker as tc;
import typechecker::render as rt;
import ir::layout as lay;
import ir::interp as iri;

pub(module) fn sync_publish(p: &mut loader::Package) {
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

pub(module) fn append_src(p: &mut loader::Package, m: ModuleId, text: str) tok::Span {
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

pub(module) fn commit_vec(ast: &mut Ast, ids: &Vector<NodeId>) NodeList {
    if ids.len() == 0 {
        return NodeList { start: 0, len: 0 };
    }
    let mk = ast.mark();
    for i in 0..ids.len() {
        ast.push(ids[i]);
    }
    return ast.commit(mk);
}

pub(module) fn def_name_str(p: &loader::Package, dm: ModuleId, dn: NodeId) String {
    let da = p.module_ast_const(dm);
    let nsp = da.at_const(da.ext_name(dn)).as_data.name.text;
    return String::from(p.modules[dm as usize].source.as_str().slice(nsp.start as usize, nsp.end as usize));
}

pub(module) fn mk_ident(p: &mut loader::Package, dst_mod: ModuleId, name: str) NodeId {
    let sp = append_src(p, dst_mod, name);
    return p.modules[dst_mod as usize].ast.get_mut().add(
        Node { kind: NODE_IDENTIFIER, span: sp, as_data: NodeAs { name: NameData { text: sp } } },
    );
}

pub(module) fn mk_lit(p: &mut loader::Package, dst_mod: ModuleId, text: str, tok_t: tt::TokenType) NodeId {
    let sp = append_src(p, dst_mod, text);
    return p.modules[dst_mod as usize].ast.get_mut().add(
        Node { kind: NODE_LITERAL, span: sp, as_data: NodeAs { literal: LiteralData { token_type: tok_t, raw: sp } } },
    );
}

fn mk_int_lit(p: &mut loader::Package, dst_mod: ModuleId, val: i64) NodeId {
    let s = format("{}", val);
    return mk_lit(p, dst_mod, &s, tt::TokenType::IntegerLiteral);
}

pub(module) fn mk_bool_lit(p: &mut loader::Package, dst_mod: ModuleId, val: bool) NodeId {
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

pub(module) fn sanitize_ident(s: str) String {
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

pub(module) const fn is_user_mod(p: &loader::Package, m: ModuleId) bool {
    return m as usize < p.modules.len() && p.modules[m as usize].has_ast && !p.modules[m as usize].prelude;
}

pub(module) fn canon_ty_str(p: &loader::Package, t: TypeId) String {
    let rm = p.root_module as ModuleId;
    let mut out = String::new();
    rt::render_type_str(p, p.module_ast_const(rm), &p.modules[rm as usize].source, t, &mut out);
    return out;
}

pub(module) const fn tt_get(p: &loader::Package, t: TypeId) Ty {
    return *p.tt.deref().get_ref().at(t as usize);
}

pub(module) const fn tt_inst(p: &loader::Package, ix: u32) TyInstance {
    return *p.tt.deref().get_ref().instance(ix as usize);
}

pub(module) fn build_type_ast(p: &mut loader::Package, dst_mod: ModuleId, t0: TypeId, depth: u32) NodeId {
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
pub(module) struct UnrollBinder {
    base: tc::GenBinder,
    sub0_src_node: NodeId,
    sub1_src_node: NodeId,
    has_sub1: bool,
}

// Cross-module AST cloner and instantiator for generative structs, generative `extend` methods,
// and SoA loop bodies. Substitutes generic parameters (`gp`/`ga`), `Self` (`self_src` -> `self_dst`),
// local bindings (`locals`), and active `inline for` binders while appending cloned spans to `dst_mod`.
pub(module) struct GenCloner {
    pub(module) p: *mut loader::Package,
    pub(module) src_mod: ModuleId,
    pub(module) dst_mod: ModuleId,
    pub(module) gp: [DefId; 8], // Generic parameter `DefId`s in `src_mod`
    pub(module) ga: [TypeId; 8], // Concrete argument `TypeId`s substituted for `gp`
    pub(module) gn: i32,
    pub(module) self_src: DefId, // Template aggregate replaced by `self_dst`
    pub(module) self_dst: DefId,
    pub(module) locals: Map<NodeId, NodeId>, // Source local decl `NodeId` -> cloned decl `NodeId`
    pub(module) local_tys: Map<NodeId, TypeId>,
    pub(module) binders: Vector<UnrollBinder>,
    pub(module) field_for_node: NodeId,
    pub(module) field_src_ty: TypeId,
    pub(module) extra_consts: Vector<NodeId>, // Synthesized module-level consts materialized during unrolling
    pub(module) attr_seq: u32,
}

extend GenCloner {
    pub(module) fn new(p: *mut loader::Package, src_mod: ModuleId, dst_mod: ModuleId) GenCloner {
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

    pub(module) fn add(self: &Self, kind: NodeKind, sp: tok::Span, data: NodeAs) NodeId {
        return self.dst_ast().add(Node { kind: kind, span: sp, as_data: data });
    }

    pub(module) fn add_ext(self: &Self, kind: NodeKind, sp: tok::Span, data: NodeExt) NodeId {
        return self.dst_ast().add_ext(kind, sp, data);
    }

    pub(module) fn copy_span(self: &mut Self, sp: tok::Span) tok::Span {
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

    pub(module) fn copy_attrs_of(self: &mut Self, src_node: NodeId, dst_node: NodeId) {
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

    pub(module) fn copy_metas_of(self: &mut Self, from_mod: ModuleId, from_node: NodeId, dst_node: NodeId) {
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

    pub(module) fn copy_custom_attrs_of(self: &mut Self, from_mod: ModuleId, from_node: NodeId, dst_node: NodeId) {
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

    pub(module) fn clone_list(self: &mut Self, list: NodeList) NodeList {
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

    pub(module) fn unroll_init_items(self: &mut Self, list: NodeList, out: &mut Vector<NodeId>) {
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

    pub(module) fn unroll_extend_items(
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
    pub(module) fn clone_node(self: &mut Self, id: NodeId) NodeId {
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
