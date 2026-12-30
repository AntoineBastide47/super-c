// Expression type-checking dispatcher (`check_expr*`), deref/view/member/path access,
// struct initialization, closures, array literals, and value blocks/if/tuples.
import typechecker::typechecker::core as *;
import typechecker::typechecker::const_eval as *;
import typechecker::typechecker::lifetimes as *;
import typechecker::typechecker::types as *;
import typechecker::typechecker::methods as *;
import typechecker::typechecker::gen_reflect as *;
import typechecker::typechecker::satisfaction as *;
import typechecker::typechecker::obligations as *;
import typechecker::typechecker::compat as *;
import typechecker::typechecker::calls as *;
import typechecker::typechecker::ops_fmt as *;
import typechecker::typechecker::stmts_pats as *;
import typechecker::typechecker::decls as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import module::loader as loader;
import pattern::pattern as pat;
import ir::interp as iri;
import utils::errors as diag;
import typechecker::render as *;
import utils::diag_codes as dc;

extend TypeChecker {
    pub(module) fn check_field_visibility(self: &mut Self, m: ModuleId, field: NodeId, at: tok::Span) {
        self.check_invariant_field(m, field, at);
        let f = self.mod_ast_ref(m).at_const(field);
        if f.kind == NodeKind::NODE_FIELD && !self.vis_seen(m, f.as_data.field.vis) {
            self.errors.emit_span(
                dc::INACCESSIBLE_FIELD,
                at,
                format(
                    "field '{}' is {}",
                    diag::span_str(self.source, at.start, at.end),
                    if f.as_data.field.vis == VIS_PRIVATE {
                        "private"
                    } else {
                        "not visible here"
                    },
                ),
            );
        }
    }

    fn check_invariant_field(self: &mut Self, m: ModuleId, field: NodeId, at: tok::Span) {
        if m != self.cur_module() || self.current_self == NODE_NONE {
            return;
        }
        let (cs, ce) = self.ast_ref().contracts_of(self.current_self);
        if cs == ce || self.ast_ref().contracts.at(cs as usize).binder != self.icx.current_fn {
            return;
        }
        if self.ast_ref().at_const(field).kind != NodeKind::NODE_FIELD {
            return;
        }
        let ms = self.ast_ref().ext(self.current_self).aggregate.members;
        let mut own = false;
        for i in 0..ms.len {
            own = own || self.ast_ref().list(ms)[i as usize] == field;
        }
        let fd = self.ast_ref().at_const(field).as_data.field;
        let ft = self.resolve_type(fd.ty);
        if !own {
            if self.tc_holds_cell(ft, 0) {
                self.errors.emit_span(
                    dc::INVARIANT_FIELD,
                    at,
                    format(
                        "an invariant cannot read '{}': a shared reference can change it (it may hold an 'UnsafeCell')",
                        diag::span_str(self.source, at.start, at.end),
                    ),
                );
            }
            return;
        }
        if fd.vis != VIS_PRIVATE && fd.vis != VIS_PUB_READ {
            self.errors.emit_span(
                dc::INVARIANT_FIELD,
                at,
                format(
                    "an invariant reads only fields private to its file: code in another file can write '{}' (make it private or 'pub(read)')",
                    diag::span_str(self.source, at.start, at.end),
                ),
            );
        } else if !self.tc_file_ref(ft) && self.tc_holds_cell(ft, 0) {
            self.errors.emit_span(
                dc::INVARIANT_FIELD,
                at,
                format(
                    "an invariant cannot read '{}': a shared reference can change it (it may hold an 'UnsafeCell')",
                    diag::span_str(self.source, at.start, at.end),
                ),
            );
        }
    }

    fn tc_file_ref(self: &mut Self, ty: TypeId) bool {
        let y = *self.type_at(ty);
        if y.kind != TypeKind::TYPE_REFERENCE {
            return false;
        }
        let e = *self.type_at(y.as_data.elem);
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        if e.kind == TypeKind::TYPE_STRUCT {
            dm = e.module;
            dn = e.as_data.decl;
        } else if e.kind == TypeKind::TYPE_INSTANCE {
            let ins = *self.ast_ref().instance(e.as_data.inst);
            dm = ins.module;
            dn = ins.decl;
        } else {
            return false;
        }
        if dm != self.cur_module() || dn == NODE_NONE || self.is_unsafe_cell_decl(dm, dn) {
            return false;
        }
        return self.ast_ref().at_const(dn).kind == NodeKind::NODE_STRUCT && !self.ast_ref().ext_agg(dn).is_union;
    }

    fn tc_holds_cell(self: &mut Self, ty: TypeId, depth: i32) bool {
        if ty == TYPE_NONE || depth > BOUND_MAX_DEPTH {
            return true;
        }
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_GENERIC {
            return !self.tc_param_cell_free(y.module, y.as_data.decl);
        }
        if y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_FUNCTION || y.kind == TypeKind::TYPE_NEVER || y.kind == TypeKind::TYPE_SIMD || y.kind == TypeKind::TYPE_MASK {
            return false;
        }
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
            return self.tc_holds_cell(y.as_data.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.tc_holds_cell(y.as_data.arr.elem, depth + 1);
        }
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            return true;
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(ty, &mut om, &mut od, &mut gp, &mut ga, &mut gn) || self.is_unsafe_cell_decl(om, od) {
            return true;
        }
        let mut fts = Vector::<TypeId>::new();
        let enm = self.mod_ast_ref(om).at_const(od).kind == NodeKind::NODE_ENUM;
        self.tc_field_types(ty, pick(enm, 2u8, 0u8), &mut fts);
        for i in 0..fts.len() {
            if self.tc_holds_cell(fts[i], depth + 1) {
                return true;
            }
        }
        return false;
    }

    pub(module) const fn vis_seen(self: &Self, m: ModuleId, v: u8) bool {
        return m == self.cur_module() || self.gen_origin_mod != 0xFFFF && m == self.gen_origin_mod || v >= VIS_MODULE && (self.package == null || self.pkg().vis_ok(
            self.cur_module(),
            m,
            v,
        ));
    }

    pub(module) fn member_seen(self: &Self, m: ModuleId, ext: NodeId, v: u8) bool {
        if m == self.cur_module() || v < VIS_MODULE {
            return m == self.cur_module();
        }
        let mut w = v;
        if self.package != null {
            let a = self.mod_ast_ref(m);
            let td = a.resolution_def(a.ext(ext).extend_def.target_type);
            if td.node != NODE_NONE {
                let tv = self.pkg().decl_vis(td.module, td.node);
                if tv < w {
                    w = tv;
                }
            }
        }
        return self.vis_seen(m, w);
    }

    pub(module) fn tc_deref_step(self: &mut Self, ty: TypeId, out: &mut DefId, want_mut: bool) TypeId {
        *out = DefId { module: 0, node: NODE_NONE };
        let mut cm: ModuleId = 0;
        let mut cd = NODE_NONE;
        if !self.aggregate_decl(ty, &mut cm, &mut cd) {
            return TYPE_NONE;
        }
        let mn = pick(want_mut, "deref_mut", "deref");
        let dm = self.find_method_cstr(cm, cd, mn);
        if dm.node == NODE_NONE {
            return TYPE_NONE;
        }
        let dret = self.tc_method_ret(ty, dm);
        if dret == TYPE_NONE {
            return TYPE_NONE;
        }
        let dry = *self.type_at(dret);
        if dry.kind != TypeKind::TYPE_REFERENCE {
            return TYPE_NONE;
        }
        *out = dm;
        return dry.as_data.elem;
    }

    pub(module) fn tc_deref_hops_mut(self: &mut Self, node: NodeId) TypeId {
        let mut du = switch self.ast_ref().deref_use_ref(node) {
            Some(d) => *d,
            None => {
                return TYPE_NONE;
            },
        };
        for hi in 0..du.n {
            if du.method[hi as usize].node == NODE_NONE {
                continue;
            }
            let recv = du.recv[hi as usize];
            let mut hm: ModuleId = 0;
            let mut hd = NODE_NONE;
            if !self.aggregate_decl(recv, &mut hm, &mut hd) {
                return recv;
            }
            let dmm = self.find_method_cstr(hm, hd, "deref_mut");
            if dmm.node == NODE_NONE {
                return recv;
            }
            du.method[hi as usize] = dmm;
        }
        if let Some(slot) = self.ast_mut().deref_use_mut_ref(node) {
            *slot = du;
        }
        return TYPE_NONE;
    }

    pub(module) fn tc_view_note(self: &mut Self, pt: TypeId, aid: NodeId) {
        let at = self.ast_ref().type_of(aid);
        if untyped(at) || self.type_at(at).kind == TypeKind::TYPE_REFERENCE {
            return;
        }
        let want = self.strip(pt);
        let mut elem = TYPE_NONE;
        let sk = self.slice_kind(want, &mut elem);
        let mname = if want == self.prelude_str_type() {
            "as_str"
        } else if sk == 1 {
            "as_slice"
        } else if sk == 2 {
            "as_mut_slice"
        } else {
            return;
        };
        let mut xm: ModuleId = 0;
        let mut xd = NODE_NONE;
        if !self.aggregate_decl(at, &mut xm, &mut xd) {
            return;
        }
        let md = self.find_method_cstr(xm, xd, mname);
        if md.node == NODE_NONE || self.tc_method_ret(at, md) != want {
            return;
        }
        let sp = self.ast_ref().at_const(aid).span;
        self.errors.note(
            format(
                "borrow it: write '&{}{}' (passing it would move it)",
                pick(sk == 2, "mut ", ""),
                diag::span_str(self.source, sp.start, sp.end),
            ),
        );
    }

    pub(module) fn tc_view_elem(self: &mut Self, x: TypeId) TypeId {
        let mut xm: ModuleId = 0;
        let mut xd = NODE_NONE;
        if !self.aggregate_decl(x, &mut xm, &mut xd) {
            return TYPE_NONE;
        }
        let md = self.find_method_cstr(xm, xd, "as_slice");
        let mut e = TYPE_NONE;
        if md.node == NODE_NONE || self.slice_kind(self.tc_method_ret(x, md), &mut e) != 1 {
            return TYPE_NONE;
        }
        return e;
    }

    pub(module) fn tc_view_method(self: &mut Self, at: TypeId, pt: TypeId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        if untyped(at) || self.type_at(at).kind != TypeKind::TYPE_REFERENCE {
            return none;
        }
        let mutable = self.type_at(at).qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
        let x = self.type_at(at).as_data.elem;
        let want = self.strip(pt);
        let mut elem = TYPE_NONE;
        let sk = self.slice_kind(want, &mut elem);
        let is_str = want == self.prelude_str_type();
        let mut iname = "AsSliceMut";
        let mut mname = "as_mut_slice";
        if is_str && !mutable {
            iname = "AsStr";
            mname = "as_str";
        } else if sk == 1 && !mutable {
            iname = "AsSlice";
            mname = "as_slice";
        } else if sk != 2 || !mutable {
            return none;
        }
        let ih = ph_lookup(self.pkg(), iname);
        let mut xm: ModuleId = 0;
        let mut xd = NODE_NONE;
        if ih.node == NODE_NONE || !self.aggregate_decl(x, &mut xm, &mut xd) {
            return none;
        }
        let iface = DefId { module: ih.mid, node: ih.node };
        let conforms = if is_str {
            self.type_satisfies(x, iface, 0)
        } else {
            let mut ea = Tys8 {};
            ea[0] = elem;
            self.type_satisfies_in(x, iface, ea.as_slice()[0..1], 0)
        };
        let md = self.find_method_cstr(xm, xd, mname);
        if !conforms || md.node == NODE_NONE || self.tc_method_ret(x, md) != want {
            return none;
        }
        return md;
    }

    pub(module) fn tc_view_arg(self: &mut Self, pt: TypeId, aid: NodeId) bool {
        let n = *self.ast_ref().at_const(aid);
        if n.kind != NodeKind::NODE_UNARY || n.as_unary().op != TokenType::Ampersand {
            return false;
        }
        let at = self.ast_ref().type_of(aid);
        let md = self.tc_view_method(at, pt);
        if md.node == NODE_NONE {
            return false;
        }
        self.tc_record_deref(aid, self.type_at(at).as_data.elem, md, self.strip(pt));
        self.ast_mut().set_type(aid, pt);
        return true;
    }

    pub(module) fn tc_record_deref(self: &mut Self, node: NodeId, recv: TypeId, dm: DefId, target: TypeId) {
        let mut du = DerefUse { node: node, target: target, n: 1 };
        du.recv[0] = recv;
        du.method[0] = dm;
        self.ast_mut().add_deref_use(&du);
    }

    pub(module) fn check_member(self: &mut Self, id: NodeId, prefer_method: bool, want: TypeId) TypeId {
        let obj_node = self.ast_ref().at_const(id).as_data.member.object;
        let ca = self.icx.call_args;
        let cta = self.icx.call_targs;
        self.icx.call_args = NodeList { start: 0, len: 0 };
        self.icx.call_targs = NodeList { start: 0, len: 0 };
        self.icx.proj_obj_ok = true;
        let mok = replace(&mut self.icx.mret_ok, obj_node);
        let mobj = replace(&mut self.icx.member_obj, pick(prefer_method, NODE_NONE, obj_node));
        self.icx.union_cross = false;
        let mut obj = self.check_expr(obj_node);
        self.icx.member_obj = mobj;
        obj = self.tc_mut_view_receiver(id, obj_node, obj);
        let crossed = replace(&mut self.icx.union_cross, false);
        let hi = self.tc_dfr_index(obj);
        if hi >= 0 && self.dfr_holes[hi as usize].bind == TYPE_NONE {
            let osp = self.ast_ref().at_const(obj_node).span;
            self.dfr_errs.push(
                DfrErr {
                    code: dc::TYPE_MUST_BE_KNOWN_HERE,
                    at: osp,
                    msg: format("the type of '{}' must be known here", diag::span_str(self.source, osp.start, osp.end)),
                    first: tok::Span { start: 0, end: 0 },
                },
            );
        }
        self.icx.mret_ok = mok;
        self.icx.proj_obj_ok = false;
        self.icx.call_args = ca;
        self.icx.call_targs = cta;
        if obj == TYPE_NONE && self.icx.mret_call == obj_node {
            self.errors.emit_span(
                dc::CALL_SEVERAL_RESULTS_HAS_NO_MEMBERS,
                self.ast_ref().at_const(id).span,
                format("a call with several results has no members: bind them with `let (a, b) = ..`"),
            );
            return TYPE_ERROR;
        }
        if obj == TYPE_NONE || obj == TYPE_ERROR {
            return obj;
        }
        if self.lint {
            self.tc_lint_unnecessary_deref(obj_node);
        }
        let e0 = self.errors.errors.len();
        let w0 = self.errors.warns.len();
        let f0 = self.errors.fixes.len();
        let t = self.check_member_of(id, obj_node, obj, prefer_method, want, crossed);
        if prefer_method && self.has_gen_syntax && self.tc_is_soa_virtual(self.ast_ref().peel(obj_node, false)) {
            let mhit = self.ast_ref().resolution_def(self.ast_ref().at_const(id).as_data.member.member);
            if mhit.node != NODE_NONE && self.tc_method_takes_mut_self(mhit) {
                self.errors.emit_span(
                    dc::SOA_ADDRESS_OF_VIRTUAL_ELEMENT,
                    self.ast_ref().at_const(id).span,
                    format(
                        "cannot call '&mut self' method on a virtual SoA element; mutate individual fields or write 's[i] = ...'",
                    ),
                );
            }
        }
        if !self.through_raw_pointer(obj) {
            return t;
        }
        let name = self.name_span(self.ast_ref().at_const(id).as_data.member.member);
        let offered = t != TYPE_NONE || self.tc_blanket_named(self.source.slice(name.start as usize, name.end as usize)).node != NODE_NONE;
        if !offered || self.raw_self_method(id, obj) {
            return t;
        }
        self.errors.errors.truncate(e0);
        self.errors.warns.truncate(w0);
        self.errors.fixes.truncate(f0);
        self.tc_raw_member(id, obj_node, t == TYPE_NONE);
        return TYPE_ERROR;
    }

    fn tc_mut_view_receiver(self: &mut Self, id: NodeId, obj_node: NodeId, obj: TypeId) TypeId {
        let pn = self.ast_ref().peel(obj_node, false);
        let pd = self.ast_ref().at_const(pn);
        let mut se: TypeId = TYPE_NONE;
        let is_range = pd.kind == NodeKind::NODE_INDEX && self.ast_ref().at_const(pd.as_data.index.index).kind == NodeKind::NODE_RANGE;
        let is_soa_col = self.has_gen_syntax && pd.kind == NodeKind::NODE_MEMBER && self.ast_ref().soa_col_proj_idx(pn) >= 0;
        let mut mt = TYPE_NONE;
        if (is_range || is_soa_col) && self.slice_kind(obj, &mut se) == 1 {
            mt = self.prelude_slice_type(se, true);
        } else if self.has_gen_syntax && is_range {
            let mut sw_u = TYPE_NONE;
            if self.tc_soa_of(obj, &mut se, &mut sw_u) == loader::SOA_SLICE {
                mt = self.tc_soa_slice_mut_type(se);
            }
        }
        if mt == TYPE_NONE {
            return obj;
        }
        let name = self.name_span(self.ast_ref().at_const(id).as_data.member.member);
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        if !self.aggregate_decl(self.strip(obj), &mut om, &mut od) || self.find_method(om, od, name).node != NODE_NONE {
            return obj;
        }
        if !self.aggregate_decl(mt, &mut om, &mut od) || self.find_method(om, od, name).node == NODE_NONE {
            return obj;
        }
        if !self.is_assignable(pn) {
            self.ast_mut().set_type(pn, obj);
            return obj;
        }
        return self.ast_ref().type_of(pn);
    }

    fn raw_self_method(self: &mut Self, id: NodeId, obj: TypeId) bool {
        let hit = self.ast_ref().resolution_def(self.ast_ref().at_const(id).as_data.member.member);
        if hit.node == NODE_NONE {
            return false;
        }
        if self.mod_ast_ref(hit.module).at_const(hit.node).kind != NodeKind::NODE_FUNCTION || self.mod_ast_ref(
            hit.module,
        ).ext(hit.node).function.params.len == 0 {
            return false;
        }
        let p0 = self.mod_ast_ref(hit.module).list(self.mod_ast_ref(hit.module).ext(hit.node).function.params)[0];
        let oy = *self.type_at(obj);
        return self.type_at(self.decl_type_in(hit.module, p0)).kind == TypeKind::TYPE_POINTER && oy.kind == TypeKind::TYPE_POINTER && !self.through_raw_pointer(
            oy.as_data.elem,
        );
    }

    @cold
    fn tc_raw_member(self: &mut Self, id: NodeId, obj_node: NodeId, blanket: bool) {
        let mn = self.ast_ref().at_const(id).as_data.member.member;
        let hit = self.ast_ref().resolution_def(mn);
        let is_fn = blanket || hit.node != NODE_NONE && self.mod_ast_ref(hit.module).at_const(hit.node).kind == NodeKind::NODE_FUNCTION;
        let sp = self.ast_ref().at_const(obj_node).span;
        let name = self.name_span(mn);
        let form = pick(is_fn, "(..)", "");
        self.errors.emit_span(
            dc::NO_AUTO_DEREFERENCE_THROUGH_RAW_POINTER,
            sp,
            format(
                "no auto-dereference through a raw pointer: write '(*{}).{}{}' inside 'unsafe'",
                diag::span_str(self.source, sp.start, sp.end),
                diag::span_str(self.source, name.start, name.end),
                form,
            ),
        );
    }

    // Typecheck a `.` member access `id` on receiver `(obj_node, obj)` (`prefer_method` set when
    // `id` is the callee of a `NODE_CALL`; `crossed` marks an auto-deref hop).
    // Handles reflection field projections, variant pattern downcasts, tuple/struct/generative/SoA
    // fields, inherent and interface methods, auto-deref chains (`DerefUse`), and header-type errors.
    fn check_member_of(
        self: &mut Self,
        id: NodeId,
        obj_node: NodeId,
        obj: TypeId,
        prefer_method: bool,
        want: TypeId,
        crossed: bool,
    ) TypeId {
        let mname = self.ast_ref().at_const(id).as_data.member.member;
        let name = self.name_span(mname);
        let base = self.strip(obj);
        if self.type_at(base).kind == TypeKind::TYPE_FIELD_PROJECTION {
            let blid = self.ast_ref().resolution(obj_node);
            if blid != NODE_NONE {
                switch self.proj_cbase.get(&blid) {
                    Some(cb) => {
                        if self.icx.closure_depth > *cb {
                            let csp2 = self.ast_ref().at_const(id).span;
                            self.errors.emit_span(
                                dc::CLOSURE_CANNOT_CAPTURE_FIELD_BINDER_TYPE,
                                csp2,
                                format("a closure cannot capture the field binder (its type differs per field)"),
                            );
                            return TYPE_NONE;
                        }
                    },
                    None => {},
                }
            }
            if span_is(self.source, name, "value") {
                return base;
            }
            if span_is(self.source, name, "name") {
                return self.prelude_str_type();
            }
            if span_is(self.source, name, "index") {
                return Ast::builtin(BuiltinType::BT_USIZE);
            }
            let mut vmode = false;
            if blid != NODE_NONE && self.ast_ref().at_const(blid).kind == NodeKind::NODE_INLINE_FOR {
                let vit = self.ast_ref().ext(blid).for_stmt.iterable;
                if self.ast_ref().at_const(vit).kind == NodeKind::NODE_CALL {
                    let mut vcl = self.ast_ref().at_const(vit).as_data.call.callee;
                    if self.ast_ref().at_const(vcl).kind == NodeKind::NODE_MEMBER {
                        vcl = self.ast_ref().at_const(vcl).as_data.member.member;
                    }
                    vmode = self.ast_ref().at_const(vcl).kind == NodeKind::NODE_IDENTIFIER && span_is(
                        self.source,
                        self.ast_ref().at_const(vcl).as_data.name.text,
                        "variants",
                    );
                }
            }
            if !vmode && span_is(self.source, name, "other") {
                if self.tc_binder_nsubj(blid) != 2 {
                    let osp = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::OTHER_REQUIRES_TWO_SUBJECT_LOOP_WRITE,
                        osp,
                        format("'.other' requires a two-subject loop: write fields(&a, &b)"),
                    );
                    return TYPE_NONE;
                }
                return base;
            }
            if vmode && span_is(self.source, name, "other_active") {
                if self.tc_binder_nsubj(blid) != 2 {
                    let osp = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::OTHER_ACTIVE_REQUIRES_TWO_SUBJECT_LOOP_WRITE,
                        osp,
                        format("'.other_active' requires a two-subject loop: write variants(&a, &b)"),
                    );
                    return TYPE_NONE;
                }
                return Ast::builtin(BuiltinType::BT_BOOL);
            }
            if !vmode && (span_is(self.source, name, "offset") || span_is(self.source, name, "size")) {
                return Ast::builtin(BuiltinType::BT_USIZE);
            }
            if !vmode && span_is(self.source, name, "kind") {
                let th2 = self.pkg().prelude_lookup("TypeTag", true);
                if th2.node != NODE_NONE {
                    return self.named_type_of(th2.mid, th2.node);
                }
                return TYPE_NONE;
            }
            if vmode && span_is(self.source, name, "tag") {
                return Ast::builtin(BuiltinType::BT_I32);
            }
            if vmode && (span_is(self.source, name, "payload") || span_is(self.source, name, "size")) {
                return Ast::builtin(BuiltinType::BT_USIZE);
            }
            if vmode && span_is(self.source, name, "is_active") {
                return Ast::builtin(BuiltinType::BT_BOOL);
            }
            let sp0 = self.ast_ref().at_const(id).span;
            if vmode {
                self.errors.emit_span(
                    dc::VARIANT_BINDER_HAS_NAME_INDEX_TAG,
                    sp0,
                    format(
                        "a variant binder has '.name', '.index', '.tag', '.payload', '.size', '.is_active', '.value', and '.other_active' (two subjects) -- nothing else",
                    ),
                );
            } else {
                self.errors.emit_span(
                    dc::FIELD_BINDER_HAS_NAME_INDEX_VALUE,
                    sp0,
                    format(
                        "a field binder has '.name', '.index', '.value', '.offset', '.size', '.kind', and '.other' (two subjects) -- nothing else",
                    ),
                );
            }
            return TYPE_NONE;
        }
        let mut bmod: ModuleId = 0;
        let mut bdecl = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        let bp = self.type_at(base).pat();
        if !prefer_method && bp != TYPE_NONE && (self.type_at(bp).qualifier & PK_VARIANT) != 0 && self.aggregate_of(
            base,
            &mut bmod,
            &mut bdecl,
            &mut gp,
            &mut ga,
            &mut gn,
        ) {
            let k = self.type_at(self.type_at(bp).as_data.arr.elem).as_data.value as u32;
            let vid = self.mod_ast_ref(bmod).list(self.mod_ast_ref(bmod).ext(bdecl).aggregate.members)[k as usize];
            let vd = self.mod_ast_ref(bmod).at_const(vid).as_variant();
            let ms = self.source.slice(name.start as usize, name.end as usize);
            for i in 0..vd.payload.len {
                let pid = self.mod_ast_ref(bmod).list(vd.payload)[i as usize];
                let hit = if vd.struct_payload {
                    let fs = self.mod_ast_ref(bmod).at_const(self.mod_ast_ref(bmod).at_const(pid).as_data.field.name).as_data.name.text;
                    self.mod_src(bmod).slice(fs.start as usize, fs.end as usize) == ms
                } else {
                    format("{}", i).as_str() == ms
                };
                if hit {
                    self.ast_mut().set_resolution_def(mname, DefId { module: bmod, node: pid });
                    let pt = if vd.struct_payload {
                        self.decl_type_in(bmod, pid)
                    } else {
                        self.node_type_in(bmod, pid)
                    };
                    return self.subst_type(pt, &gp[0], &ga[0], gn);
                }
            }
            self.errors.emit_span(
                dc::PATTERN_TYPE_VALUE,
                name,
                format("'{}' has no payload member '{}'", self.type_str(base).as_str(), ms),
            );
            return TYPE_NONE;
        }
        // Aggregate field lookup (regular structs, tuple fields, generative structs, and SoA column projections).
        if self.aggregate_of(base, &mut bmod, &mut bdecl, &mut gp, &mut ga, &mut gn) {
            if self.has_gen_syntax && self.cur_module() != bmod && self.gen_origin_mod != bmod && !prefer_method && gn >= 1 {
                let sk = self.pkg().soa_kind(bmod, bdecl);
                if sk == loader::SOA_DYN || sk == loader::SOA_SLICE || sk == loader::SOA_SLICE_MUT || sk == loader::SOA_AOSOA {
                    let elem_ty = ga[0];
                    let mut fty = TYPE_NONE;
                    let mut fidx: u32 = 0;
                    let mut is_tup = false;
                    if self.tc_soa_find_elem_field(elem_ty, name, &mut fty, &mut fidx, &mut is_tup) {
                        if sk == loader::SOA_AOSOA {
                            let ms = self.source.slice(name.start as usize, name.end as usize);
                            self.errors.emit_span(
                                dc::SOA_AOSOA_NO_FLAT_SLICE,
                                name,
                                format(
                                    "cannot project flat column slice '.{}' from 'AoSoA' (fields are stored per tile); use 'a[i].{}', 'for p in &a', or 'a.full_tiles()'",
                                    ms,
                                    ms,
                                ),
                            );
                            return TYPE_ERROR;
                        }
                        self.tc_soa_record_col(
                            SoaColProj {
                                node: id,
                                kind: sk,
                                is_mut: false,
                                is_tuple: is_tup,
                                field_idx: fidx,
                                elem_ty: elem_ty,
                                field_ty: fty,
                            },
                        );
                        return self.prelude_slice_type(fty, false);
                    }
                }
            }
            if self.tc_is_gen_struct(bmod, bdecl) {
                let mut mhit_g = DefId { module: 0, node: NODE_NONE };
                let mut dconf_g = TYPE_NONE;
                if prefer_method {
                    mhit_g = self.tc_call_method(base, bmod, bdecl, name, want, &mut dconf_g);
                    if mhit_g.node == NODE_NONE {
                        let gm_ty = self.tc_gen_ext_lookup(base, mname, name, true);
                        if gm_ty != TYPE_NONE {
                            return gm_ty;
                        }
                    }
                }
                if mhit_g.node == NODE_NONE {
                    let gi = self.tc_gen_expand(base, name, true);
                    if gi >= 0 {
                        let ms = self.source.slice(name.start as usize, name.end as usize);
                        let mut g_digits = name.end > name.start && name.end - name.start <= 2;
                        let mut gdi = name.start;
                        while gdi < name.end && g_digits {
                            if self.source[gdi as usize] < b'0' || self.source[gdi as usize] > b'9' {
                                g_digits = false;
                            }
                            gdi += 1;
                        }
                        let alt = if g_digits {
                            format("_{}", ms)
                        } else {
                            String::new()
                        };
                        let nf = self.gen_infos[gi as usize].fields.len();
                        let mut ghit: i32 = -1;
                        for k in 0..nf {
                            let fnm = self.gen_infos[gi as usize].fields.at(k).name.as_str();
                            if fnm == ms || g_digits && fnm == alt.as_str() {
                                ghit = k as i32;
                                break;
                            }
                        }
                        if ghit >= 0 {
                            let gf = self.gen_infos[gi as usize].fields.at(ghit as usize);
                            let fty = gf.ty;
                            let fidx = gf.index;
                            let tmod = gf.tmpl_mod;
                            let tvis = gf.tmpl_vis;
                            let smod = gf.src_mod;
                            let svis = gf.src_vis;
                            let evis = gf.vis;
                            if !self.vis_seen(tmod, tvis) || !self.vis_seen(smod, svis) {
                                self.errors.emit_span(
                                    dc::INACCESSIBLE_FIELD,
                                    name,
                                    format(
                                        "field '{}' is {}",
                                        ms,
                                        if evis == VIS_PRIVATE {
                                            "private"
                                        } else {
                                            "not visible here"
                                        },
                                    ),
                                );
                            }
                            let ib = self.strip(base);
                            self.ast_mut().gen_field_refs.push(
                                GenFieldRef { node: mname, inst_ty: ib, field_idx: fidx },
                            );
                            return fty;
                        }
                    }
                    if !prefer_method {
                        mhit_g = self.tc_applicable_method(bmod, bdecl, name, base);
                    }
                }
                if mhit_g.node != NODE_NONE {
                    self.ast_mut().set_resolution_def(mname, mhit_g);
                    if dconf_g == TYPE_ERROR {
                        return TYPE_ERROR;
                    }
                    if dconf_g != TYPE_NONE {
                        self.dflt_conf.insert(mname, dconf_g);
                    }
                    return self.subst_type(self.decl_type_in(mhit_g.module, mhit_g.node), &gp[0], &ga[0], gn);
                }
            }
            let mut mhit = DefId { module: 0, node: NODE_NONE };
            let mut fhit = NODE_NONE;
            let mut digits = name.end > name.start && name.end - name.start <= 2;
            let mut di = name.start;
            while di < name.end && digits {
                if self.source[di as usize] < b'0' || self.source[di as usize] > b'9' {
                    digits = false;
                }
                di = di + 1;
            }
            if digits {
                let bd0 = self.mod_ast_ref(bmod).at_const(bdecl);
                if bd0.kind == NodeKind::NODE_STRUCT && self.mod_ast_ref(bmod).ext_agg(bdecl).is_tuple {
                    let mut idx: u32 = 0;
                    let mut k = name.start;
                    while k < name.end {
                        idx = idx * 10 + (self.source[k as usize] - b'0') as u32;
                        k = k + 1;
                    }
                    if idx >= self.mod_ast_ref(bmod).ext(bdecl).aggregate.members.len {
                        self.errors.emit_span(
                            dc::TUPLE_STRUCT_HAS_NO_ELEMENT,
                            name,
                            format("tuple struct has no element {}", idx),
                        );
                        return TYPE_NONE;
                    }
                    let tnode = self.mod_ast_ref(bmod).list(self.mod_ast_ref(bmod).ext(bdecl).aggregate.members)[idx as usize];
                    self.ast_mut().set_resolution_def(mname, DefId { module: bmod, node: tnode });
                    return self.subst_type(self.node_type_in(bmod, tnode), &gp[0], &ga[0], gn);
                }
                let fld = format("_{}", self.source.slice(name.start as usize, name.end as usize));
                fhit = self.find_member_cstr(bmod, bdecl, &fld);
            }
            let mut dconf = TYPE_NONE;
            if fhit == NODE_NONE && prefer_method {
                mhit = self.tc_call_method(base, bmod, bdecl, name, want, &mut dconf);
                if mhit.node == NODE_NONE {
                    let gm_ty = self.tc_gen_ext_lookup(base, mname, name, true);
                    if gm_ty != TYPE_NONE {
                        return gm_ty;
                    }
                    fhit = self.find_member(bmod, bdecl, name);
                }
            } else if fhit == NODE_NONE {
                fhit = self.find_member(bmod, bdecl, name);
                if fhit == NODE_NONE {
                    mhit = self.tc_applicable_method(bmod, bdecl, name, base);
                }
            }
            if fhit == NODE_NONE && mhit.node == NODE_NONE {
                fhit = self.find_ghost_field(bmod, bdecl, name);
                if fhit != NODE_NONE && self.run_clause != 0 {
                    self.tc_not_checkable(name, "reads a ghost field");
                } else if fhit != NODE_NONE && self.ghost == 0 {
                    self.errors.emit_span(
                        dc::GHOST_VAR_OUTSIDE_GHOST,
                        name,
                        format("a ghost field can only be read or written by ghost code"),
                    );
                }
            }
            if mhit.node != NODE_NONE {
                self.ast_mut().set_resolution_def(mname, mhit);
                if dconf == TYPE_ERROR {
                    return TYPE_ERROR;
                }
                if dconf != TYPE_NONE {
                    self.dflt_conf.insert(mname, dconf);
                }
                return self.subst_type(self.decl_type_in(mhit.module, mhit.node), &gp[0], &ga[0], gn);
            }
            if fhit != NODE_NONE && self.type_at(base).is_vec() {
                let tb = self.type_str(base);
                self.errors.emit_span(dc::HAS_NO_FIELDS, name, format("`{}` has no fields", tb.as_str()));
                return TYPE_NONE;
            }
            if fhit != NODE_NONE {
                self.ast_mut().set_resolution_def(mname, DefId { module: bmod, node: fhit });
                let fty = self.subst_type(self.decl_type_in(bmod, fhit), &gp[0], &ga[0], gn);
                if self.mod_ast_ref(bmod).at_const(fhit).kind == NodeKind::NODE_FIELD {
                    self.check_field_visibility(bmod, fhit, name);
                    let fty_is_ref = fty != TYPE_NONE && self.type_at(fty).kind == TypeKind::TYPE_REFERENCE;
                    let owner_is_union = self.mod_ast_ref(bmod).ext_agg(bdecl).is_union;
                    if fty_is_ref && owner_is_union && self.tc_needs_unsafe() {
                        self.err_unsafe(
                            self.ast_ref().at_const(id).span,
                            "accessing a reference-typed field of a union",
                        );
                    }
                    if !fty_is_ref && (owner_is_union || crossed) && id != self.icx.store_node && self.tc_has_invalid(
                        fty,
                        0,
                    ) {
                        if id == self.icx.member_obj {
                            self.icx.union_cross = true;
                        } else if self.tc_needs_unsafe() {
                            let ft = self.type_str(fty);
                            self.err_unsafe(
                                self.ast_ref().at_const(id).span,
                                format("reading a union field of type '{}'", ft.as_str()).as_str(),
                            );
                        }
                    }
                    if id == self.icx.write_node && self.tc_is_view_decl(bmod, bdecl) && self.tc_needs_unsafe() {
                        self.err_unsafe(self.ast_ref().at_const(id).span, "writing a field of a slice view");
                    }
                }
                return fty;
            }
        }
        let bty = *self.type_at(base);
        if bty.kind == TypeKind::TYPE_BUILTIN {
            let bd = self.pkg().builtin_decl(bty.builtin());
            if bd != NODE_NONE {
                let cm = self.pkg().core_module;
                let mut bconf = TYPE_NONE;
                let mut mhit = if prefer_method {
                    self.tc_call_method(base, cm, bd, name, want, &mut bconf)
                } else {
                    self.find_method(cm, bd, name)
                };
                if mhit.node == NODE_NONE && !prefer_method {
                    mhit = self.find_default_method(cm, bd, name);
                }
                if mhit.node != NODE_NONE {
                    self.ast_mut().set_resolution_def(mname, mhit);
                    if bconf == TYPE_ERROR {
                        return TYPE_ERROR;
                    }
                    if bconf != TYPE_NONE {
                        self.dflt_conf.insert(mname, bconf);
                    }
                    return self.decl_type_in(mhit.module, mhit.node);
                }
            }
        }
        let bt2 = *self.type_at(base);
        if bt2.kind == TypeKind::TYPE_GENERIC || bt2.kind == TypeKind::TYPE_DYN {
            let bdecl = if bt2.kind == TypeKind::TYPE_DYN {
                self.ast_ref().dyn_decl_of(&bt2)
            } else {
                bt2.as_data.decl
            };
            let gd = self.mod_ast_ref(bt2.module).at_const(bdecl);
            if gd.kind == NodeKind::NODE_INTERFACE {
                let m = self.find_interface_method(
                    bt2.module,
                    bdecl,
                    self.source.slice(name.start as usize, name.end as usize),
                    0,
                );
                if m.node != NODE_NONE && (bt2.kind != TypeKind::TYPE_DYN || self.tc_takes_self(m)) {
                    self.ast_mut().set_resolution_def(mname, m);
                    return self.decl_type_in(m.module, m.node);
                }
            } else {
                let mut iface = DefId { module: 0, node: NODE_NONE };
                let mut m = self.find_bound_method(bt2.module, bt2.as_data.decl, name, &mut iface);
                if m.node == NODE_NONE {
                    m = self.tc_blanket_method(base, self.source.slice(name.start as usize, name.end as usize));
                    if m.node != NODE_NONE {
                        self.ast_mut().set_resolution_def(mname, m);
                        return self.decl_type_in(m.module, m.node);
                    }
                }
                if m.node != NODE_NONE {
                    self.ast_mut().set_resolution_def(mname, m);
                    if prefer_method {
                        let bc = self.tc_pick_bound_conf(bt2.module, bt2.as_data.decl, m, name, want);
                        if bc == TYPE_ERROR {
                            return TYPE_ERROR;
                        }
                        if bc != TYPE_NONE {
                            self.dflt_conf.insert(mname, bc);
                        }
                    }
                    return self.decl_type_in(m.module, m.node);
                }
            }
        }
        // Method lookup (inherent, interface, generic-bound, `dyn`, and auto-deref fallback).
        if prefer_method {
            let conv = self.resolve_conversion(name, want);
            if conv.node != NODE_NONE {
                self.ast_mut().set_resolution_def(mname, conv);
                return self.decl_type_in(conv.module, conv.node);
            }
        }
        let mut deref_capped = false;
        {
            let mut du = DerefUse { node: mname, n: 0 };
            let mut cur = base;
            let mut seen = Tys8 {};
            seen[0] = base;
            let mut nseen: i32 = 1;
            for _ in 0..8 {
                let mut cm: ModuleId = 0;
                let mut cd = NODE_NONE;
                if !self.aggregate_decl(cur, &mut cm, &mut cd) {
                    break;
                }
                let dm = self.find_method_cstr(cm, cd, "deref");
                if dm.node == NODE_NONE {
                    break;
                }
                let dret = self.tc_method_ret(cur, dm);
                if dret == TYPE_NONE {
                    break;
                }
                let dry = *self.type_at(dret);
                if dry.kind != TypeKind::TYPE_REFERENCE {
                    break;
                }
                let target = dry.as_data.elem;
                let mut cyc = false;
                for z in 0..nseen {
                    if seen[z as usize] == target {
                        cyc = true;
                    }
                }
                if cyc {
                    self.errors.emit_span(
                        dc::CYCLIC_DEREF_CHAIN_WHILE_RESOLVING,
                        name,
                        format(
                            "cyclic deref chain while resolving '{}'",
                            diag::span_str(self.source, name.start, name.end),
                        ),
                    );
                    return TYPE_NONE;
                }
                du.recv[du.n as usize] = cur;
                du.method[du.n as usize] = dm;
                du.n = du.n + 1;
                seen[nseen as usize] = target;
                nseen = nseen + 1;
                let mut tm: ModuleId = 0;
                let mut td = NODE_NONE;
                let mut tgp = Defs8 {};
                let mut tga = Tys8 {};
                let mut tgn: i32 = 0;
                let mut mhit = DefId { module: 0, node: NODE_NONE };
                let mut tconf = TYPE_NONE;
                let mut tfhit = NODE_NONE;
                let tty = *self.type_at(target);
                if self.aggregate_of(target, &mut tm, &mut td, &mut tgp, &mut tga, &mut tgn) {
                    if prefer_method {
                        mhit = self.tc_call_method(target, tm, td, name, want, &mut tconf);
                    }
                    if mhit.node == NODE_NONE {
                        tfhit = self.find_member(tm, td, name);
                    }
                } else if tty.kind == TypeKind::TYPE_BUILTIN && prefer_method {
                    let bd = self.pkg().builtin_decl(tty.builtin());
                    if bd != NODE_NONE {
                        mhit = self.tc_call_method(target, self.pkg().core_module, bd, name, want, &mut tconf);
                    }
                }
                if mhit.node != NODE_NONE && tconf == TYPE_ERROR {
                    self.ast_mut().set_resolution_def(mname, mhit);
                    return TYPE_ERROR;
                }
                if mhit.node != NODE_NONE {
                    let sk = self.method_self_kind(mhit);
                    if sk == 0 && tty.kind != TypeKind::TYPE_BUILTIN {
                        self.errors.emit_span(
                            dc::CANNOT_CALL_VALUE_SELF_METHOD_THROUGH,
                            name,
                            format("cannot call a by-value 'self' method through auto-deref"),
                        );
                        return TYPE_NONE;
                    }
                    du.target = target;
                    self.ast_mut().add_deref_use(&du);
                    if sk == 2 {
                        let bad = self.tc_deref_hops_mut(mname);
                        if bad != TYPE_NONE {
                            let tn = self.type_str(bad);
                            self.errors.emit_span(
                                dc::CANNOT_CALL_MUT_SELF_METHOD_THROUGH,
                                name,
                                format(
                                    "cannot call a '&mut self' method through '{}': it has 'deref' but no 'deref_mut'",
                                    tn.as_str(),
                                ),
                            );
                            return TYPE_NONE;
                        }
                    }
                    self.ast_mut().set_resolution_def(mname, mhit);
                    if tconf != TYPE_NONE {
                        self.dflt_conf.insert(mname, tconf);
                    }
                    return self.subst_type(self.decl_type_in(mhit.module, mhit.node), &tgp[0], &tga[0], tgn);
                }
                if tfhit != NODE_NONE {
                    du.target = target;
                    self.ast_mut().add_deref_use(&du);
                    self.ast_mut().set_resolution_def(mname, DefId { module: tm, node: tfhit });
                    if self.mod_ast_ref(tm).at_const(tfhit).kind == NodeKind::NODE_FIELD {
                        self.check_field_visibility(tm, tfhit, name);
                    }
                    return self.subst_type(self.decl_type_in(tm, tfhit), &tgp[0], &tga[0], tgn);
                }
                cur = target;
            }
            deref_capped = du.n == 8;
        }
        let gmd = self.tc_blanket_named(self.source.slice(name.start as usize, name.end as usize));
        if gmd.node != NODE_NONE {
            self.err_method_extend_bounds(name, base, gmd);
            self.note_decl_site(
                "the generic conformance is declared here",
                DefId { module: gmd.module, node: self.enclosing(gmd.module, gmd.node, NodeKind::NODE_EXTEND) },
            );
            return TYPE_NONE;
        }
        let ty = self.type_str(base);
        self.errors.emit_span(
            dc::NO_FIELD_METHOD,
            name,
            format("no field or method '{}' on '{}'", diag::span_str(self.source, name.start, name.end), ty.as_str()),
        );
        let mut bm: ModuleId = 0;
        let mut bd = NODE_NONE;
        if deref_capped {
            self.errors.note(format("auto-deref stopped after its maximum of 8 hops"));
        } else if self.aggregate_decl(base, &mut bm, &mut bd) && self.find_method(bm, bd, name).node != NODE_NONE {
            self.errors.note(format("the extend that declares it has a target these generic arguments do not match"));
        } else if self.tc_header_type(self.strip(base)) {
            self.tc_note_header_fields();
        } else {
            self.errors.note(
                format(
                    "fields are accessed as 'value.name'; methods must be declared in an 'extend' block or provided by a bound",
                ),
            );
        }
        return TYPE_NONE;
    }

    // Typecheck a `::` path member `id` (`T::item`, `Enum::Variant`, `Iface::method`, or `Mod::item`).
    // Resolves direct module-qualified items first, then type-associated functions, enum variants
    // (including generic inference from `expected`), associated constants, and interface-qualified calls.
    pub(module) fn check_path_member(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        let direct = self.ast_ref().resolution_def(id);
        let mem = self.ast_ref().at_const(id).as_data.member.member;
        // Direct module-qualified value or type path already bound by the resolver.
        if direct.node != NODE_NONE {
            let dnk = self.mod_ast_ref(direct.module).at_const(direct.node).kind;
            if dnk == NodeKind::NODE_FUNCTION || dnk == NodeKind::NODE_CONST || dnk == NodeKind::NODE_LET {
                self.ast_mut().set_resolution_def(mem, direct);
                self.tc_static_mut_use(id, direct);
                return self.decl_type_in(direct.module, direct.node);
            }
            return self.named_type_of(direct.module, direct.node);
        }
        let obj = self.ast_ref().at_const(id).as_data.member.object;
        let on_kind = self.ast_ref().at_const(obj).kind;
        let mut bmod: ModuleId = 0;
        let mut bdecl = NODE_NONE;
        let mut inst_ty = TYPE_NONE;
        if on_kind == NodeKind::NODE_IDENTIFIER {
            let b = self.ast_ref().resolution_def(obj);
            bmod = b.module;
            bdecl = b.node;
            if bdecl == NODE_NONE {
                let bb = bt_of_name(self.source, self.ast_ref().at_const(obj).span);
                let mut bnd = NODE_NONE;
                if bb >= 0 {
                    bnd = self.pkg().builtin_decl(bb as BuiltinType);
                }
                if bnd != NODE_NONE {
                    bmod = self.pkg().core_module;
                    bdecl = bnd;
                    inst_ty = Ast::builtin(bb as BuiltinType);
                }
            }
            if bdecl != NODE_NONE && self.mod_ast_ref(bmod).at_const(bdecl).kind == NodeKind::NODE_TYPE_ALIAS {
                let at = if self.mod_ast_ref(bmod).at_const(bdecl).as_data.type_alias.generics.len > 0 {
                    self.tc_bare_alias(obj, b)
                } else {
                    self.named_type_of(bmod, bdecl)
                };
                if at == TYPE_ERROR {
                    return TYPE_ERROR;
                }
                if at != TYPE_NONE {
                    let aty = *self.type_at(at);
                    let mut ai = TyInstance {};
                    if aty.kind == TypeKind::TYPE_BUILTIN {
                        bmod = self.pkg().core_module;
                        bdecl = self.pkg().builtin_decl(aty.builtin());
                        inst_ty = at;
                    } else if aty.kind == TypeKind::TYPE_STRUCT || aty.kind == TypeKind::TYPE_ENUM {
                        bmod = aty.module;
                        bdecl = aty.as_data.decl;
                    } else if self.ast_ref().targs_of(at, &mut ai) {
                        bmod = ai.module;
                        bdecl = ai.decl;
                        inst_ty = at;
                        self.ast_mut().set_type(obj, at);
                    }
                }
            }
            if bdecl != NODE_NONE {
                let bdn = self.mod_ast_ref(bmod).at_const(bdecl);
                let generic = (bdn.kind == NodeKind::NODE_STRUCT || bdn.kind == NodeKind::NODE_ENUM) && self.mod_ast_ref(
                    bmod,
                ).ext(bdecl).aggregate.generics.len > 0;
                let sext = if generic && inst_ty == TYPE_NONE && self.tc_self_path(id) {
                    self.self_extend_of(obj, DefId { module: bmod, node: bdecl })
                } else {
                    NODE_NONE
                };
                if sext != NODE_NONE {
                    inst_ty = self.resolve_type(self.ast_ref().ext(sext).extend_def.target_type);
                    self.ast_mut().set_type(obj, inst_ty);
                } else if generic && self.agg_has_default_at(bmod, bdecl, 0) {
                    let mut ta = Tys8 {};
                    let mut tn: u8 = 0;
                    self.apply_default_args(bmod, bdecl, &mut ta, &mut tn);
                    if tn == self.mod_ast_ref(bmod).ext(bdecl).aggregate.generics.len as u8 {
                        inst_ty = self.ast_mut().intern_instance(bmod, bdecl, ta.as_slice()[0..tn as usize]);
                        self.ast_mut().set_type(obj, inst_ty);
                    }
                }
            }
        } else {
            let bt = self.check_expr(obj);
            if bt == TYPE_ERROR {
                return TYPE_ERROR;
            }
            let ty = *self.type_at(bt);
            let mut it = TyInstance {};
            if self.ast_ref().targs_of(bt, &mut it) {
                bmod = it.module;
                bdecl = it.decl;
                inst_ty = bt;
            } else if ty.kind == TypeKind::TYPE_BUILTIN {
                bmod = self.pkg().core_module;
                bdecl = self.pkg().builtin_decl(ty.builtin());
                inst_ty = bt;
            } else {
                bmod = ty.module;
                bdecl = pick(
                    bt != TYPE_NONE && (ty.kind == TypeKind::TYPE_STRUCT || ty.kind == TypeKind::TYPE_ENUM),
                    ty.as_data.decl,
                    NODE_NONE,
                );
            }
        }
        let mname = self.name_span(mem);
        let mut bd_kind = NodeKind::NODE_NONE_KIND;
        if bdecl != NODE_NONE {
            bd_kind = self.mod_ast_ref(bmod).at_const(bdecl).kind;
        }
        if bdecl != NODE_NONE && (bd_kind == NodeKind::NODE_GENERIC_PARAM || bd_kind == NodeKind::NODE_INTERFACE && self.tc_self_path(
            id,
        )) {
            let mut iface = DefId { module: 0, node: NODE_NONE };
            let m = self.find_bound_method(bmod, bdecl, mname, &mut iface);
            if m.node != NODE_NONE {
                self.ast_mut().set_resolution_def(mem, m);
                if self.tc_is_callee(id) {
                    let bc = self.tc_pick_bound_conf(bmod, bdecl, m, mname, expected);
                    if bc == TYPE_ERROR {
                        return TYPE_ERROR;
                    }
                    if bc != TYPE_NONE {
                        self.dflt_conf.insert(mem, bc);
                    }
                }
                return self.decl_type_in(m.module, m.node);
            }
        }
        if bdecl != NODE_NONE && bd_kind == NodeKind::NODE_INTERFACE && self.tc_is_callee(id) && self.icx.call_args.len != 0 {
            let m = self.tc_iface_path_impl(mem, DefId { module: bmod, node: bdecl }, mname, expected);
            if m.node != NODE_NONE {
                self.ast_mut().set_resolution_def(mem, m);
                return self.decl_type_in(m.module, m.node);
            }
        }
        if bdecl != NODE_NONE && bd_kind == NodeKind::NODE_INTERFACE && expected != TYPE_NONE {
            let mut emod: ModuleId = 0;
            let mut edecl = NODE_NONE;
            let ey = *self.type_at(self.strip(expected));
            if ey.kind == TypeKind::TYPE_GENERIC && self.tc_is_callee(id) {
                let mut iface = DefId { module: 0, node: NODE_NONE };
                let m = self.find_bound_method(ey.module, ey.as_data.decl, mname, &mut iface);
                if m.node != NODE_NONE {
                    self.ast_mut().set_resolution_def(mem, m);
                    let sexp = self.strip(expected);
                    self.ast_mut().set_type(obj, sexp);
                    let bc = self.tc_pick_bound_conf(ey.module, ey.as_data.decl, m, mname, expected);
                    if bc == TYPE_ERROR {
                        return TYPE_ERROR;
                    }
                    if bc != TYPE_NONE {
                        self.dflt_conf.insert(mem, bc);
                    }
                    return self.decl_type_in(m.module, m.node);
                }
            }
            if self.aggregate_decl(self.strip(expected), &mut emod, &mut edecl) {
                let m = self.find_method(emod, edecl, mname);
                if m.node != NODE_NONE {
                    self.ast_mut().set_resolution_def(mem, m);
                    return self.decl_type_in(m.module, m.node);
                }
            }
        }
        if bdecl == NODE_NONE || bd_kind != NodeKind::NODE_STRUCT && bd_kind != NodeKind::NODE_ENUM {
            let sp = self.ast_ref().at_const(id).span;
            if bdecl != NODE_NONE && bd_kind == NodeKind::NODE_INTERFACE {
                self.errors.emit_span(
                    dc::CANNOT_INFER_IMPLEMENTING_TYPE_INTERFACE_CALL,
                    sp,
                    format("cannot infer the implementing type for this interface call"),
                );
            } else {
                self.errors.emit_span(
                    dc::BASE_MUST_STRUCT_ENUM_TYPE,
                    sp,
                    format("'::' base must be a struct or enum type"),
                );
            }
            return TYPE_NONE;
        }
        // Enum variant lookup or type-associated method/const resolution on `bdecl`.
        if bd_kind == NodeKind::NODE_ENUM {
            let variant = self.find_member(bmod, bdecl, mname);
            if variant != NODE_NONE && self.mod_ast_ref(bmod).at_const(variant).kind == NodeKind::NODE_VARIANT {
                self.ast_mut().set_resolution_def(mem, DefId { module: bmod, node: variant });
                if inst_ty == TYPE_NONE && expected != TYPE_NONE && self.type_at(expected).kind == TypeKind::TYPE_INSTANCE {
                    let ei = *self.ast_ref().instance(self.type_at(expected).as_data.inst);
                    if ei.module == bmod && ei.decl == bdecl {
                        inst_ty = expected;
                    }
                }
                let bgens = self.mod_ast_ref(bmod).ext(bdecl).aggregate.generics;
                if inst_ty == TYPE_NONE && bgens.len > 0 && self.mod_ast_ref(bmod).at_const(variant).as_data.variant.payload.len == 0 {
                    if expected == TYPE_ERROR {
                        return TYPE_ERROR;
                    }
                    if self.tc_dfr_root(id) {
                        let mut hs = Tys8 {};
                        for k in 0..bgens.len {
                            hs[k as usize] = self.tc_dfr_hole(
                                self.dfr_let,
                                DefId { module: bmod, node: self.mod_ast_ref(bmod).list(bgens)[k as usize] },
                            );
                        }
                        return self.ast_mut().intern_instance(bmod, bdecl, hs.as_slice()[0..bgens.len as usize]);
                    }
                    let gnm = self.mod_ast_ref(bmod).ext(self.mod_ast_ref(bmod).list(bgens)[0]).generic_param.name;
                    let gsp = self.mod_ast_ref(bmod).at_const(gnm).as_data.name.text;
                    let sp = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::CANNOT_INFER_GENERIC_ARGUMENT_VARIANT_GIVE,
                        sp,
                        format(
                            "cannot infer the generic argument '{}' of this variant; give it an expected type or explicit type arguments",
                            diag::span_str(self.mod_src(bmod), gsp.start, gsp.end),
                        ),
                    );
                    return TYPE_NONE;
                }
                return pick(inst_ty != TYPE_NONE, inst_ty, self.named_type_of(bmod, bdecl));
            }
        }
        self.mark(inst_ty);
        let precv = if inst_ty != TYPE_NONE {
            inst_ty
        } else if self.mod_ast_ref(bmod).ext(bdecl).aggregate.generics.len == 0 {
            self.named_type_of(bmod, bdecl)
        } else {
            TYPE_NONE
        };
        let mut pconf = TYPE_NONE;
        let mut cands = Cands {};
        let picked = self.tc_overloaded(bmod, bdecl, mname) && (precv != TYPE_NONE || self.find_method_all(
            bmod,
            bdecl,
            mname,
            "",
            &mut cands,
        ) > 1);
        let mut method = if picked {
            self.tc_pick_conf_method(precv, bmod, bdecl, mname, expected, self.tc_is_callee(id), 0, &mut pconf)
        } else {
            self.find_method(bmod, bdecl, mname)
        };
        if picked && precv == TYPE_NONE && pconf != TYPE_ERROR && method.node != NODE_NONE && !self.tc_is_own(method) {
            let bg = self.mod_ast_ref(bmod).ext(bdecl).aggregate.generics;
            self.err_unresolved_generic(self.ast_ref().at_const(id).span, bmod, self.mod_ast_ref(bmod).list(bg)[0]);
            return TYPE_ERROR;
        }
        if !picked {
            if method.node != NODE_NONE && inst_ty != TYPE_NONE && !self.tc_method_applies(inst_ty, method) {
                method = self.tc_applicable_method(bmod, bdecl, mname, inst_ty);
            }
            if method.node == NODE_NONE {
                method = self.find_default_method(bmod, bdecl, mname);
                if method.node != NODE_NONE && inst_ty != TYPE_NONE && !self.tc_default_applies(
                    inst_ty,
                    bmod,
                    bdecl,
                    method,
                ) {
                    method = DefId { module: 0, node: NODE_NONE };
                }
            }
        }
        if method.node == NODE_NONE && precv != TYPE_NONE {
            let gm_ty = self.tc_gen_ext_lookup(precv, mem, mname, false);
            if gm_ty != TYPE_NONE {
                return gm_ty;
            }
        }
        if method.node != NODE_NONE {
            self.ast_mut().set_resolution_def(mem, method);
            if pconf == TYPE_ERROR {
                return TYPE_ERROR;
            }
            if pconf != TYPE_NONE {
                self.dflt_conf.insert(mem, pconf);
            }
            if precv != TYPE_NONE && on_kind == NodeKind::NODE_IDENTIFIER && !self.tc_is_own(method) && self.ast_ref().type_of(
                obj,
            ) == TYPE_NONE {
                self.ast_mut().set_type(obj, precv);
            }
            let mext = self.enclosing(method.module, method.node, NodeKind::NODE_EXTEND);
            let mf = self.mod_ast_ref(method.module).ext(method.node).function;
            let mut tm: ModuleId = 0;
            let mut td = NODE_NONE;
            let mut gp = Defs8 {};
            let mut ga = Tys8 {};
            let mut gn: i32 = 0;
            if !self.tc_is_callee(id) && mext != NODE_NONE && mf.generics.len == 0 && self.mod_ast_ref(method.module).ext(
                mext,
            ).extend_def.generics.len != 0 && inst_ty != TYPE_NONE && self.aggregate_of(
                inst_ty,
                &mut tm,
                &mut td,
                &mut gp,
                &mut ga,
                &mut gn,
            ) {
                let mut ps = Defs8 {};
                let mut ts = Tys8 {};
                let mut k: i32 = 0;
                self.frame_ext(method.module, mext, &ga, gn, &mut ps, &mut ts, &mut k);
                self.ast_mut().set_type_args(id, ga.as_slice()[0..gn as usize]);
                return self.tc_sig_subst(id, method, &ps[0], &ts[0], k);
            }
            return self.decl_type_in(method.module, method.node);
        }
        let mut amb = false;
        let ac = self.find_assoc_const(bmod, bdecl, mname, inst_ty, expected, &mut amb);
        if ac.node != NODE_NONE {
            self.ast_mut().set_resolution_def(mem, ac);
            let ext = self.enclosing(ac.module, ac.node, NodeKind::NODE_EXTEND);
            if !amb && self.mod_ast_ref(ac.module).ext(ext).extend_def.generics.len == 0 {
                return self.decl_type_in(ac.module, ac.node);
            }
            let mut tm: ModuleId = 0;
            let mut td = NODE_NONE;
            let mut gp = Defs8 {};
            let mut ga = Tys8 {};
            let mut gn: i32 = 0;
            if inst_ty == TYPE_NONE || !self.aggregate_of(inst_ty, &mut tm, &mut td, &mut gp, &mut ga, &mut gn) {
                let mut cs = Defs8 {};
                let nm = self.source.slice(mname.start as usize, mname.end as usize);
                let n = self.tc_assoc_consts(self.cur_module(), bmod, bdecl, nm, &mut cs);
                self.err_assoc_const_args(mname, nm, &cs, n);
                return TYPE_NONE;
            }
            let mut ea = Tys8 {};
            let en = self.tc_ext_args(ac.module, ext, &ga, gn, &mut ea);
            if en < 0 {
                self.errors.emit_span(
                    dc::NO_ASSOCIATED_METHOD_CONSTANT_TYPE,
                    mname,
                    format(
                        "no associated method or constant '{}' on this type",
                        diag::span_str(self.source, mname.start, mname.end),
                    ),
                );
                return TYPE_NONE;
            }
            if !self.ext_bounds_hold(ac.module, ext, &ea, en, 0) {
                let ty = self.type_str(inst_ty);
                self.errors.emit_span(
                    dc::CANNOT_USE_UNSATISFIED_INTERFACE_BOUNDS,
                    mname,
                    format(
                        "cannot use '{}::{}': unsatisfied interface bounds",
                        ty.as_str(),
                        diag::span_str(self.source, mname.start, mname.end),
                    ),
                );
                self.errors.note(format("these bounds come from the extend block that defines the constant"));
                return TYPE_NONE;
            }
            self.ast_mut().set_type_args(id, ga.as_slice()[0..gn as usize]);
            let mut ps = Defs8 {};
            let mut ts = Tys8 {};
            let mut k: i32 = 0;
            self.frame_ext(ac.module, ext, &ga, gn, &mut ps, &mut ts, &mut k);
            return self.subst_type(self.decl_type_in(ac.module, ac.node), &ps[0], &ts[0], k);
        }
        let mut kindw = "associated method or constant";
        if bd_kind == NodeKind::NODE_ENUM {
            kindw = "variant, method, or constant";
        }
        self.errors.emit_span(
            dc::NO_TYPE,
            mname,
            format("no {} '{}' on this type", kindw, diag::span_str(self.source, mname.start, mname.end)),
        );
        return TYPE_NONE;
    }

    // Typecheck a struct literal `T { fields.., ..base }` (`id`), inferring omitted generic
    // arguments from `expected` or field initializers, validating visibility/duplicates/missing
    // fields (and generative `for`/`if` field clauses), and checking functional update `..base`.
    fn check_struct_init(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        let stn = self.ast_ref().at_const(id).as_data.struct_initializer.ty;
        let base = self.ast_ref().at_const(id).as_data.struct_initializer.base;
        let mut base_checked = false;
        let mut inferred = false;
        let ad = self.tc_lit_generic_alias(stn);
        let mut sty = if ad.node != NODE_NONE {
            self.named_type_of(ad.module, ad.node)
        } else {
            self.type_of_type_node(stn)
        };
        if ad.node != NODE_NONE {
            let gens = self.mod_ast_ref(ad.module).at_const(ad.node).as_data.type_alias.generics;
            let mut ta = Tys8 {};
            if expected == TYPE_NONE || !self.tc_alias_args_from(ad, sty, self.strip(expected), &mut ta) {
                inferred = true;
                if !self.tc_infer_struct_init(id, sty, NODE_NONE, ad.module, gens, expected == TYPE_ERROR, &mut ta) {
                    return TYPE_NONE;
                }
            }
            sty = self.tc_alias_expand(self.cur_module(), stn, ad, &ta[0], gens.len as u8);
            self.ast_mut().set_type(stn, sty);
        } else if self.tc_open_generic_struct(sty) {
            if self.tc_instance_of(expected, self.type_at(sty).module, self.type_at(sty).as_data.decl) {
                sty = expected;
            } else if base != NODE_NONE {
                let bty = self.check_expr(base);
                base_checked = true;
                if self.tc_instance_of(bty, self.type_at(sty).module, self.type_at(sty).as_data.decl) {
                    sty = bty;
                }
            }
            if sty != expected && !base_checked {
                inferred = true;
                let y = *self.type_at(sty);
                let gens = self.mod_ast_ref(y.module).ext(y.as_data.decl).aggregate.generics;
                let mut ta = Tys8 {};
                if !self.tc_infer_struct_init(id, sty, NODE_NONE, y.module, gens, expected == TYPE_ERROR, &mut ta) {
                    return TYPE_NONE;
                }
                sty = self.ast_mut().intern_instance(y.module, y.as_data.decl, ta.as_slice()[0..gens.len as usize]);
            }
            self.ast_mut().set_type(stn, sty);
        }
        let mut smod: ModuleId = 0;
        let mut decl = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(sty, &mut smod, &mut decl, &mut gp, &mut ga, &mut gn) {
            decl = NODE_NONE;
        }
        if decl == NODE_NONE && sty != TYPE_ERROR && sty != TYPE_NONE {
            let sp = self.ast_ref().at_const(stn).span;
            let ts = self.type_str(sty);
            self.errors.emit_span(
                dc::STRUCT_LITERAL_NEEDS_STRUCT_UNION_ENUM,
                sp,
                format(
                    "a struct literal needs a struct, a union or an enum variant; '{}' is '{}'",
                    diag::span_str(self.source, sp.start, sp.end),
                    ts.as_str(),
                ),
            );
            return TYPE_ERROR;
        }
        if self.tc_is_view_decl(smod, decl) && self.tc_needs_unsafe() {
            self.err_unsafe(self.ast_ref().at_const(id).span, "building a slice view from raw parts");
        }
        let mut variant = NODE_NONE;
        if self.ast_ref().at_const(stn).kind == NodeKind::NODE_TYPE_PATH {
            let tp = self.ast_ref().at_const(stn).as_data.type_path;
            if tp.parts.len >= 2 {
                let last = self.ast_ref().list(tp.parts)[(tp.parts.len - 1) as usize];
                let vd = self.ast_ref().resolution_def(last);
                if vd.node != NODE_NONE && self.mod_ast_ref(vd.module).at_const(vd.node).kind == NodeKind::NODE_VARIANT {
                    variant = vd.node;
                }
            }
            if variant != NODE_NONE && tp.args.len != 0 {
                let vn = self.name_span(self.ast_ref().list(tp.parts)[(tp.parts.len - 1) as usize]);
                if self.ast_ref().at_const(self.ast_ref().list(tp.args)[0]).span.start > vn.start {
                    let en = self.name_span(self.ast_ref().list(tp.parts)[(tp.parts.len - 2) as usize]);
                    self.err_variant_targs(self.ast_ref().at_const(stn).span, en, vn);
                    return TYPE_NONE;
                }
            }
            let gens = if variant != NODE_NONE {
                self.mod_ast_ref(smod).ext(decl).aggregate.generics
            } else {
                NodeList { start: 0, len: 0 }
            };
            if gens.len != 0 && tp.args.len == 0 {
                if self.tc_instance_of(expected, smod, decl) {
                    sty = expected;
                } else {
                    inferred = true;
                    let mut ta = Tys8 {};
                    if !self.tc_infer_struct_init(
                        id,
                        self.named_type_of(smod, decl),
                        variant,
                        smod,
                        gens,
                        expected == TYPE_ERROR,
                        &mut ta,
                    ) {
                        return TYPE_NONE;
                    }
                    sty = self.ast_mut().intern_instance(smod, decl, ta.as_slice()[0..gens.len as usize]);
                }
                self.ast_mut().set_type(stn, sty);
                self.aggregate_of(sty, &mut smod, &mut decl, &mut gp, &mut ga, &mut gn);
            }
        }
        if inferred {
            self.tc_inst_bounds(id, sty);
        }
        let fields = self.ast_ref().at_const(id).as_data.struct_initializer.fields;
        if decl != NODE_NONE && variant == NODE_NONE {
            let is_gen = self.tc_is_gen_struct(smod, decl);
            let mut has_ff = false;
            for i in 0..fields.len {
                let fk = self.ast_ref().at_const(self.ast_ref().list(fields)[i as usize]).kind;
                if fk == NodeKind::NODE_FIELD_FOR || fk == NodeKind::NODE_FIELD_IF {
                    has_ff = true;
                    break;
                }
            }
            if is_gen || has_ff {
                return self.check_gen_struct_init(id, sty, smod, decl, &gp[0], &ga, gn, is_gen, has_ff, inferred);
            }
        }
        let fm = self.lt_env.len();
        let mut pf = self.tc_frame_of(id);
        let pend = pf >= 0 && self.lt_env.at(pf as usize).node == NODE_NONE && self.lt_env.at(pf as usize).parent <= -2;
        if (pf < 0 || pend) && self.ast_ref().at_const(stn).kind == NodeKind::NODE_TYPE_PATH && self.ast_ref().at_const(
            stn,
        ).as_data.type_path.args.len != 0 {
            self.tc_frame_push(id, self.cur_module(), stn, NODE_NONE, NODE_NONE, -1);
            pf = self.tc_frame_of(id);
        } else if pend && decl != NODE_NONE {
            let mut f = *self.lt_env.at(pf as usize);
            f.owner = decl;
            f.m = smod;
            self.lt_env.set(pf as usize, f);
            let p = (-2 - f.parent) as usize;
            let mut pd = *self.lt_pend.at(p);
            pd.owner = decl;
            pd.m = smod;
            self.lt_pend.set(p, pd);
        }
        for i in 0..fields.len {
            let fid = self.ast_ref().list(fields)[i as usize];
            let fnn = self.ast_ref().at_const(fid).as_data.field_initializer.name;
            let fval = self.ast_ref().at_const(fid).as_data.field_initializer.value;
            let fname = self.name_span(fnn);
            let field = if variant != NODE_NONE {
                self.variant_field(smod, variant, fname)
            } else if decl != NODE_NONE {
                self.find_member(smod, decl, fname)
            } else {
                NODE_NONE
            };
            let fm2 = self.lt_env.len();
            if field != NODE_NONE {
                self.tc_frame_member(fval, pf, smod, self.mod_ast_ref(smod).member_type_node(field, false), decl);
            }
            let ft = pick(
                field != NODE_NONE,
                self.subst_type(self.decl_type_in(smod, field), &gp[0], &ga[0], gn),
                TYPE_NONE,
            );
            if !inferred {
                self.check_expr_w(fval, ft);
            }
            if variant == NODE_NONE && decl == NODE_NONE {
                self.lt_env.truncate(fm2);
                continue;
            }
            if field == NODE_NONE {
                if !inferred {
                    self.err_no_field(fname, sty);
                }
                self.lt_env.truncate(fm2);
                continue;
            }
            for j in 0..i {
                let pn = self.ast_ref().at_const(self.ast_ref().list(fields)[j as usize]).as_data.field_initializer.name;
                if self.ast_ref().resolution_def(pn).node == field {
                    self.errors.emit_span(
                        dc::FIELD_INITIALIZED_TWICE,
                        fname,
                        format("field '{}' is initialized twice", diag::span_str(self.source, fname.start, fname.end)),
                    );
                    break;
                }
            }
            self.ast_mut().set_resolution_def(fnn, DefId { module: smod, node: field });
            if variant == NODE_NONE {
                self.check_field_visibility(smod, field, fname);
                if smod != self.cur_module() {
                    let fn3 = self.mod_ast_ref(smod).at_const(field);
                    if fn3.kind == NodeKind::NODE_FIELD && fn3.as_data.field.vis == VIS_PUB_READ {
                        self.errors.emit_span(
                            dc::PUB_READ_FIELD_CONSTRUCT,
                            fname,
                            format(
                                "cannot initialize 'pub(read)' field '{}' outside its declaring file",
                                diag::span_str(self.source, fname.start, fname.end),
                            ),
                        );
                    }
                }
            }
            if !self.compatible(ft, fval) {
                self.err_mismatch_ann(fval, ft, smod, self.mod_ast_ref(smod).member_type_node(field, false));
            }
            self.lt_env.truncate(fm2);
        }
        self.lt_env.truncate(fm);
        if base != NODE_NONE {
            let mut is_plain_struct = decl != NODE_NONE && variant == NODE_NONE;
            if is_plain_struct {
                is_plain_struct = self.mod_ast_ref(smod).at_const(decl).kind == NodeKind::NODE_STRUCT && !self.mod_ast_ref(
                    smod,
                ).ext_agg(decl).is_union;
            }
            if !is_plain_struct && sty != TYPE_ERROR && sty != TYPE_NONE {
                self.errors.emit_span(
                    dc::STRUCT_LITERAL_NEEDS_STRUCT_UNION_ENUM,
                    self.ast_ref().at_const(base).span,
                    format("struct update '..' is only supported on structs"),
                );
            } else if is_plain_struct && self.tc_free_extend(smod, decl).node != NODE_NONE {
                self.errors.emit_span(
                    dc::STRUCT_LITERAL_NEEDS_STRUCT_UNION_ENUM,
                    self.ast_ref().at_const(base).span,
                    format("cannot use struct update '..' on a type with a custom Free implementation"),
                );
            }
            let bty = if base_checked {
                self.ast_ref().type_of(base)
            } else {
                self.check_expr_w(base, sty)
            };
            if is_plain_struct && !untyped(bty) && !untyped(sty) && !self.compatible(sty, base) {
                self.err_mismatch(base, sty);
            }
        }
        if decl != NODE_NONE && sty != TYPE_ERROR {
            self.tc_omitted_fields(id, smod, decl, variant, &gp[0], &ga, gn);
        }
        return sty;
    }

    fn tc_omitted_fields(
        self: &mut Self,
        id: NodeId,
        m: ModuleId,
        decl: NodeId,
        variant: NodeId,
        gp: *const DefId,
        ga: &Tys8,
        gn: i32,
    ) {
        if variant == NODE_NONE && (self.mod_ast_ref(m).at_const(decl).kind != NodeKind::NODE_STRUCT || self.mod_ast_ref(
            m,
        ).ext_agg(decl).is_union) {
            return;
        }
        let members = if variant != NODE_NONE {
            self.mod_ast_ref(m).at_const(variant).as_data.variant.payload
        } else {
            self.mod_ast_ref(m).ext(decl).aggregate.members
        };
        let fields = self.ast_ref().at_const(id).as_data.struct_initializer.fields;
        let base = self.ast_ref().at_const(id).as_data.struct_initializer.base;
        let zeroable = self.tc_zeroable(m, decl, ga, gn);
        for j in 0..members.len {
            let mid = self.mod_ast_ref(m).list(members)[j as usize];
            let mn = *self.mod_ast_ref(m).at_const(mid);
            if mn.kind != NodeKind::NODE_FIELD {
                continue;
            }
            let mut given = false;
            for i in 0..fields.len {
                let fnn = self.ast_ref().at_const(self.ast_ref().list(fields)[i as usize]).as_data.field_initializer.name;
                if self.ast_ref().resolution_def(fnn).node == mid {
                    given = true;
                    break;
                }
            }
            if given {
                continue;
            }
            let ft = self.subst_type(self.decl_type_in(m, mid), gp, &ga[0], gn);
            let writable = m == self.cur_module() || mn.as_data.field.vis != VIS_PUB_READ && self.vis_seen(
                m,
                mn.as_data.field.vis,
            );
            if base != NODE_NONE {
                if writable {
                    continue;
                }
                let nm = self.mod_ast_ref(m).at_const(mn.as_data.field.name).as_data.name.text;
                self.errors.emit_span(
                    dc::MISSING_FIELD_OMITTED_FIELD_ZERO_FILLED,
                    self.ast_ref().at_const(id).span,
                    format(
                        "cannot copy field '{}' in struct update: field is not writable here",
                        diag::span_str(self.mod_src(m), nm.start, nm.end),
                    ),
                );
                continue;
            }
            if (writable || zeroable || variant != NODE_NONE) && self.tc_zero_ok(ft, 0) {
                continue;
            }
            let nm = self.mod_ast_ref(m).at_const(mn.as_data.field.name).as_data.name.text;
            self.errors.emit_span(
                dc::MISSING_FIELD_OMITTED_FIELD_ZERO_FILLED,
                self.ast_ref().at_const(id).span,
                format(
                    "missing field '{}': an omitted field is zero-filled, and zero is not a valid value of its type here",
                    diag::span_str(self.mod_src(m), nm.start, nm.end),
                ),
            );
        }
    }

    const fn tc_instance_of(self: &Self, ty: TypeId, m: ModuleId, decl: NodeId) bool {
        if ty == TYPE_NONE || self.type_at(ty).kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = self.ast_ref().instance(self.type_at(ty).as_data.inst);
        return it.module == m && it.decl == decl;
    }

    fn variant_field(self: &Self, m: ModuleId, variant: NodeId, name: tok::Span) NodeId {
        let va = self.mod_ast_ref(m);
        let vpl = va.at_const(variant).as_data.variant.payload;
        for j in 0..vpl.len {
            let pfid = va.list(vpl)[j as usize];
            let pf = va.at_const(pfid);
            if pf.kind == NodeKind::NODE_FIELD && spans_eq2(
                self.source,
                name,
                self.mod_src(m),
                va.at_const(pf.as_data.field.name).as_data.name.text,
            ) {
                return pfid;
            }
        }
        return NODE_NONE;
    }

    fn tc_variant_path(self: &Self, n: NodeId) bool {
        let a = self.ast_ref();
        let nn = a.at_const(n);
        if nn.kind != NodeKind::NODE_MEMBER || !nn.as_member().path {
            return false;
        }
        let d = a.resolution_def(nn.as_data.member.object);
        if d.node == NODE_NONE || self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_ENUM {
            return false;
        }
        let sp = self.name_span(nn.as_data.member.member);
        let v = self.find_member_cstr(d.module, d.node, self.source.slice(sp.start as usize, sp.end as usize));
        return v != NODE_NONE && self.mod_ast_ref(d.module).at_const(v).kind == NodeKind::NODE_VARIANT;
    }

    fn err_variant_targs(self: &mut Self, sp: tok::Span, en: tok::Span, vn: tok::Span) {
        self.errors.emit_span(
            dc::TYPE_ARGUMENTS_GENERIC_ENUM_FOLLOW_ENUM,
            sp,
            format(
                "type arguments of a generic enum follow the enum name: write '{}::<..>::{}'",
                diag::span_str(self.source, en.start, en.end),
                diag::span_str(self.source, vn.start, vn.end),
            ),
        );
    }

    pub(module) const fn tc_open_generic_struct(self: &Self, ty: TypeId) bool {
        if ty == TYPE_NONE || self.type_at(ty).kind != TypeKind::TYPE_STRUCT {
            return false;
        }
        let y = *self.type_at(ty);
        let dn = self.mod_ast_ref(y.module).at_const(y.as_data.decl);
        return dn.kind == NodeKind::NODE_STRUCT && self.mod_ast_ref(y.module).ext(y.as_data.decl).aggregate.generics.len != 0;
    }

    pub(module) const fn tc_lit_generic_alias(self: &Self, stn: NodeId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        if self.ast_ref().at_const(stn).kind != NodeKind::NODE_IDENTIFIER {
            return none;
        }
        let d = self.ast_ref().resolution_def(stn);
        if d.node == NODE_NONE || d.module != self.cur_module() && d.module as usize >= self.pkg_count() {
            return none;
        }
        let dn = self.mod_ast_ref(d.module).at_const(d.node);
        if dn.kind != NodeKind::NODE_TYPE_ALIAS || dn.as_data.type_alias.generics.len == 0 {
            return none;
        }
        return d;
    }

    fn tc_infer_struct_init(
        self: &mut Self,
        id: NodeId,
        sty: TypeId,
        variant: NodeId,
        em: ModuleId,
        gens: NodeList,
        want_err: bool,
        ta: &mut Tys8,
    ) bool {
        let mut smod: ModuleId = 0;
        let mut sdecl = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(sty, &mut smod, &mut sdecl, &mut gp, &mut ga, &mut gn) {
            return false;
        }
        let fields = self.ast_ref().at_const(id).as_data.struct_initializer.fields;
        let mut ptys = Vector::<TypeId>::new();
        let mut vals = Vector::<NodeId>::new();
        ptys.reserve(fields.len as usize);
        vals.reserve(fields.len as usize);
        for i in 0..fields.len {
            let fid = self.ast_ref().list(fields)[i as usize];
            let fval = self.ast_ref().at_const(fid).as_data.field_initializer.value;
            let fname = self.name_span(self.ast_ref().at_const(fid).as_data.field_initializer.name);
            let field = if variant != NODE_NONE {
                self.variant_field(smod, variant, fname)
            } else {
                self.find_member(smod, sdecl, fname)
            };
            if field == NODE_NONE {
                self.err_no_field(fname, sty);
            }
            let ft = pick(
                field != NODE_NONE,
                self.subst_type(self.decl_type_in(smod, field), &gp[0], &ga[0], gn),
                TYPE_NONE,
            );
            let fwant = pick(ft != TYPE_NONE && self.ast_ref().type_concrete(ft), ft, TYPE_NONE);
            self.check_expr_w(fval, fwant);
            if ft != TYPE_NONE {
                ptys.push(ft);
                vals.push(fval);
            }
        }
        return self.tc_infer_gen_args(self.ast_ref().at_const(id).span, em, gens, &ptys, &vals, false, want_err, ta);
    }

    pub(module) fn tc_infer_ty_open(self: &mut Self, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        if !self.ast_ref().type_concrete(t) {
            return true;
        }
        if self.type_at(t).kind == TypeKind::TYPE_FUNCTION {
            let sh = self.fn_sig(t);
            for i in 0..sh.np {
                let fp = self.fn_param(&sh, i);
                if !self.ast_ref().type_concrete(fp) {
                    return true;
                }
            }
            if sh.ret != TYPE_NONE && !self.ast_ref().type_concrete(sh.ret) {
                return true;
            }
        }
        return false;
    }

    pub(module) const fn tc_closure_unannotated(self: &Self, cid: NodeId) bool {
        let a = self.ast_ref();
        let ps = a.ext(cid).closure.params;
        for i in 0..ps.len {
            if a.at_const(a.list(ps)[i as usize]).as_data.parameter.ty == NODE_NONE {
                return true;
            }
        }
        return false;
    }

    fn check_closure(self: &mut Self, id: NodeId, cwant: TypeId) TypeId {
        self.icx.closure_depth = self.icx.closure_depth + 1;
        let cres = self.check_closure_in(id, cwant);
        self.icx.closure_depth = self.icx.closure_depth - 1;
        return cres;
    }

    // Typecheck a closure literal `id` against optional contextual signature `cwant`.
    // Infers omitted parameter types from `cwant`, checks the body under an isolated `clos_stack`
    // frame, classifies captured bindings (`mut_caps`/`ref_caps`), and records `ClosureFact`.
    fn check_closure_in(self: &mut Self, id: NodeId, cwant: TypeId) TypeId {
        let params = self.ast_ref().ext(id).closure.params;
        let mut sig = FnShape { m: 0, ps: NodeList { start: 0, len: 0 }, ret: TYPE_NONE, sig: TYPE_NONE, np: 0 };
        let mut have_sig = false;
        for i in 0..params.len {
            let pid = self.ast_ref().list(params)[i as usize];
            if self.ast_ref().at_const(pid).as_data.parameter.ty != NODE_NONE {
                continue;
            }
            if !have_sig {
                have_sig = true;
                if cwant != TYPE_NONE && self.type_at(cwant).kind == TypeKind::TYPE_FUNCTION {
                    sig = self.fn_sig(cwant);
                }
            }
            let mut spt = TYPE_NONE;
            if i < sig.np {
                spt = self.fn_param(&sig, i);
            }
            if self.dfr_again {
                let mut dt = TYPE_NONE;
                if let Some(t) = self.dfr_cparams.get(&pid) {
                    dt = *t;
                }
                if dt != TYPE_NONE {
                    self.ast_mut().set_type(pid, dt);
                    continue;
                }
            }
            if spt == TYPE_NONE && self.tc_dfr_root(id) {
                let dh = self.tc_dfr_hole(pid, DefId { module: 0, node: NODE_NONE });
                self.ast_mut().set_type(pid, dh);
            } else if self.ast_ref().type_of(pid) != TYPE_NONE {} else if spt != TYPE_NONE {
                self.ast_mut().set_type(pid, spt);
            } else {
                let psp = self.ast_ref().at_const(pid).span;
                self.errors.emit_span(
                    dc::CLOSURE_PARAMETER_NEEDS_TYPE_ANNOTATION_NO,
                    psp,
                    format("closure parameter needs a type annotation (no expected function type supplies one)"),
                );
                self.errors.note(
                    format("annotate it (`|x: i32| ..`) or bind the closure where a 'fn' type is expected"),
                );
            }
        }
        for i in 0..params.len {
            self.decl_type(self.ast_ref().list(params)[i as usize]);
        }
        if self.icx.nclos >= 8 {
            let sp = self.ast_ref().at_const(id).span;
            self.errors.emit_span(
                dc::CLOSURES_NESTED_TOO_DEEPLY_MAX_8,
                sp,
                format("closures nested too deeply (max 8)"),
            );
            return TYPE_NONE;
        }
        let cn = self.icx.nclos;
        self.icx.clos_stack[cn as usize] = id;
        self.icx.nclos = cn + 1;
        let saved_lf = self.loop_floor;
        self.loop_floor = self.nloops;
        let saved_gb = replace(&mut self.ghost_blk, 0);
        if self.ast_ref().ext_closure(id).expr_body {
            let body = self.ast_ref().ext(id).closure.body;
            self.check_expr(body);
            if self.ast_ref().at_const(body).kind == NodeKind::NODE_ASSIGNMENT {
                self.ast_mut().set_type(body, Ast::builtin(BuiltinType::BT_VOID));
            }
        } else {
            let saved = self.icx.current_returns;
            let cd = self.ast_ref().ext_closure(id);
            self.icx.current_returns = cd.returns;
            let saved_ret = self.clos_ret;
            let saved_on = self.clos_ret_on;
            self.clos_ret_on = cd.returns.len == 0;
            self.clos_ret = TYPE_NONE;
            if self.clos_ret_on && sig.ret == TYPE_NONE && cwant != TYPE_NONE && self.type_at(cwant).kind == TypeKind::TYPE_FUNCTION {
                sig = self.fn_sig(cwant);
            }
            if self.clos_ret_on && !untyped(sig.ret) && !self.is_void_type(sig.ret) && self.ast_ref().type_concrete(
                sig.ret,
            ) {
                self.clos_ret = sig.ret;
            }
            let ne = self.errors.errors.len();
            self.check_stmt(cd.body);
            let rt = self.clos_ret;
            let infer = self.clos_ret_on && rt != TYPE_NONE;
            self.clos_ret = saved_ret;
            self.clos_ret_on = saved_on;
            self.icx.current_returns = saved;
            let hsp = tok::Span {
                start: self.ast_ref().at_const(id).span.start,
                end: self.ast_ref().at_const(cd.body).span.start,
            };
            if infer {
                self.ast_mut().set_type(cd.body, rt);
                self.ast_mut().ext_mut(id).closure.ret_infer = true;
                if self.errors.errors.len() == ne && !self.stmt_diverges(cd.body, 0) && !self.tc_body_tail(
                    cd.body,
                    "",
                    false,
                ) {
                    self.errors.emit_span(
                        dc::CLOSURE_CAN_REACH_END_BODY_WITHOUT,
                        hsp,
                        format("this closure can reach the end of its body without returning a value"),
                    );
                    self.errors.note(
                        format("return a value on every path, or end the path in a call of a function that returns '!'"),
                    );
                }
            } else if self.errors.errors.len() == ne {
                if cd.returns.len != 0 || !self.tc_body_tail(cd.body, "", true) {
                    self.tc_end_returns(cd.returns, cd.body, hsp, "");
                }
            }
        }
        self.loop_floor = saved_lf;
        self.ghost_blk = saved_gb;
        self.icx.nclos = self.icx.nclos - 1;
        let caps = self.ast_ref().ext(id).closure.captures;
        let mut_caps = self.ast_ref().ext(id).closure.mut_caps as u64;
        let mut cfs = Vector::<CapFact>::new();
        cfs.reserve(caps.len as usize);
        for i in 0..caps.len {
            let cid = self.ast_ref().list(caps)[i as usize];
            let ct = self.decl_type(cid);
            if self.has_reg {
                self.tc_no_reg(id, pick(self.tc_reg_type(ct), ct, self.tc_held_reg(ct, 0)));
            }
            cfs.push(CapFact { name: self.ast_ref().decl_name_span(cid), ty: ct });
        }
        let cparams = self.ast_ref().ext(id).closure.params;
        for i in 0..cparams.len {
            let pid = self.ast_ref().list(cparams)[i as usize];
            let mut anchor = pid;
            if self.ast_ref().at_const(pid).kind == NodeKind::NODE_PARAMETER && self.ast_ref().at_const(pid).as_data.parameter.ty != NODE_NONE {
                anchor = self.ast_ref().at_const(pid).as_data.parameter.ty;
            }
            cfs.push(CapFact { name: tok::Span::empty(), ty: self.ast_ref().type_of(anchor) });
        }
        let crets = self.ast_ref().ext(id).closure.returns;
        let mut nrets: u32 = crets.len;
        for i in 0..crets.len {
            let r0 = self.ast_ref().list(crets)[i as usize];
            let rtn = self.ast_ref().slot_type_node(r0);
            cfs.push(CapFact { name: tok::Span::empty(), ty: self.ast_ref().type_of(rtn) });
        }
        if crets.len == 0 && closure_body_ret(self.ast_ref(), id) {
            nrets = 1;
            cfs.push(
                CapFact { name: tok::Span::empty(), ty: self.ast_ref().type_of(self.ast_ref().ext(id).closure.body) },
            );
        }
        let ref_caps = self.ast_ref().ext(id).closure.ref_caps as u64;
        self.ast_mut().record_closure(id, true, cparams.len, nrets, mut_caps, ref_caps, cfs);
        let cm = self.cur_module();
        let owner = self.icx.current_fn;
        let mut pbuf: [NodeId; 8] = [[0] = NODE_NONE];
        let np = self.ast_ref().fn_enclosing_generics(owner, &mut pbuf);
        if np > 0 && np <= 8 {
            let mut gargs = Tys8 {};
            for i in 0..np {
                gargs[i as usize] = self.ast_mut().intern_type(
                    Ty { kind: TYPE_GENERIC, module: cm, as_data: TyAs { decl: pbuf[i as usize] } },
                );
            }
            return self.ast_mut().intern_closure_inst(cm, id, owner, gargs.as_slice()[0..np as usize]);
        }
        return self.ast_mut().intern_type(Ty { kind: TYPE_FUNCTION, module: cm, as_data: TyAs { decl: id } });
    }

    pub(module) fn check_expr(self: &mut Self, id: NodeId) TypeId {
        return self.check_expr_w(id, TYPE_NONE);
    }

    pub(module) fn check_expr_w(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        let oc = self.lt_conv;
        self.lt_conv = id;
        let want = pick(
            expected != TYPE_NONE && expected != TYPE_ERROR && self.type_at(expected).has_pat(),
            self.ast_mut().pat_base(expected),
            expected,
        );
        let r = self.check_expr_w_i(id, want);
        self.lt_conv = oc;
        return r;
    }

    // Core expression typechecking dispatcher for node `id` with optional bidirectional `expected` type.
    // Switches on `NodeKind`, propagates `TYPE_ERROR` on fresh errors, enforces ghost/region/const
    // context rules, and stores the resolved `TypeId` into `Ast.types`.
    fn check_expr_w_i(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        if id == NODE_NONE {
            return TYPE_NONE;
        }
        // Reject bare uncalled function/type names used outside call callee position.
        if self.ast_ref().at_const(id).kind == NodeKind::NODE_IDENTIFIER && id != self.icx.callee_node && self.tc_bare_name(
            id,
            expected,
        ) {
            self.ast_mut().set_type(id, TYPE_ERROR);
            return TYPE_ERROR;
        }
        let nk = self.ast_ref().at_const(id).kind;
        let addr_ctx = self.icx.addr_ctx;
        self.icx.addr_ctx = false;
        let ne0 = self.errors.errors.len();
        let nx0 = self.err_exprs;
        let mut result = TYPE_NONE;
        switch nk {
            NODE_LITERAL => {
                result = self.check_literal(id, expected);
            },
            NODE_INTERP => {
                result = self.tc_check_interp(id);
            },
            NODE_IDENTIFIER => {
                let d = self.ast_ref().resolution_def(id);
                if self.const_init != 0 {
                    self.tc_const_init_read(id, d);
                }
                if self.in_old != 0 || self.run_clause != 0 {
                    self.tc_spec_name(id, d);
                }
                result = self.decl_type_in(d.module, d.node);
                if d.node != NODE_NONE && self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_FUNCTION {
                    self.tc_check_test_ref(d, self.ast_ref().at_const(id).span);
                    self.tc_init_fn_value(id, d);
                }
                self.tc_local_const_env(id, d, result);
                self.tc_static_mut_use(id, d);
                self.tc_fn_value_use(id, d);
                if self.has_gen_syntax && d.node != NODE_NONE && d.module == self.cur_module() && self.ast_ref().at_const(
                    d.node,
                ).kind == NodeKind::NODE_FOR {
                    let fi = self.ast_ref().soa_for_idx(d.node);
                    if fi >= 0 {
                        let selem = self.ast_ref().soa_fors[fi as usize].elem_ty;
                        let place_ok = addr_ctx || self.ast_ref().peel(self.icx.member_obj, false) == id || self.icx.store_node == id;
                        if !place_ok && !self.tc_copy_marker(selem, 0) {
                            let ty = self.type_str(selem);
                            self.errors.emit_span(
                                dc::SOA_NON_COPY_ELEMENT_READ,
                                self.ast_ref().at_const(id).span,
                                format(
                                    "cannot read non-Copy element '{}' by value in SoA loop; access individual fields (e.g. 'p.field')",
                                    ty.as_str(),
                                ),
                            );
                        }
                    }
                }
            },
            NODE_UNARY => {
                let mut wb: i64 = 0;
                let mut k: u8 = 0;
                if self.ast_ref().at_const(id).as_unary().op == TokenType::Minus && (expected == TYPE_NONE || self.tc_wide_target(
                    expected,
                    &mut wb,
                ) == 0 && !self.tc_unbounded(expected)) {
                    k = self.tc_lit_kind(id);
                }
                result = if k != 0 {
                    self.tc_lit_arith(id, k, expected)
                } else {
                    self.check_unary(id, expected)
                };
            },
            NODE_BINARY => {
                result = self.check_binary(id, expected);
            },
            NODE_ASSIGNMENT => {
                result = self.check_assignment(id);
            },
            NODE_CALL => {
                let pp = self.post_paths.len();
                result = self.check_call(id, expected);
                while self.post_paths.len() > pp {
                    let aid = self.post_paths.pop().unwrap();
                    let _ = self.check_expr(aid);
                }
            },
            NODE_CLOSURE => {
                result = self.check_closure(id, expected);
            },
            NODE_INDEX => {
                result = self.check_index(id, addr_ctx);
            },
            NODE_MEMBER => {
                self.icx.addr_ctx = addr_ctx;
                if self.ast_ref().at_const(id).as_member().path {
                    result = self.check_path_member(id, expected);
                    if self.lint {
                        self.tc_lint_bare_variant(id, expected);
                    }
                    self.tc_fn_value_use(
                        id,
                        self.ast_ref().resolution_def(self.ast_ref().at_const(id).as_data.member.member),
                    );
                } else {
                    result = self.check_member(id, false, expected);
                    let mn = self.ast_ref().at_const(id).as_data.member.member;
                    let md = self.ast_ref().resolution_def(mn);
                    let mtargs = self.ast_ref().at_const(id).as_data.member.targs;
                    let mut mk = NodeKind::NODE_NONE_KIND;
                    if md.node != NODE_NONE && (md.module == self.cur_module() || md.module as usize < self.pkg_count()) {
                        mk = self.mod_ast_ref(md.module).at_const(md.node).kind;
                    }
                    if mtargs.len != 0 && !untyped(result) && mk == NodeKind::NODE_FIELD {
                        self.err_field_targs(mn, mtargs);
                        result = TYPE_ERROR;
                    } else if mk == NodeKind::NODE_FUNCTION {
                        let nsp = self.name_span(mn);
                        self.errors.emit_span(
                            dc::METHOD_NOT_VALUE_CALL,
                            nsp,
                            format(
                                "'{}' is a method, not a value: call it with '()'",
                                diag::span_str(self.source, nsp.start, nsp.end),
                            ),
                        );
                        result = TYPE_NONE;
                    }
                }
            },
            NODE_CAST => {
                if self.ast_ref().at_const(id).as_cast().checked {
                    result = self.tc_checked_cast(id);
                } else {
                    let src = self.check_expr(self.ast_ref().at_const(id).as_data.cast.expression);
                    let tyn = self.ast_ref().at_const(id).as_data.cast.ty;
                    let dst = self.resolve_type(tyn);
                    if self.run_clause != 0 && (self.bt_of(dst) == BuiltinType::BT_INT || self.bt_of(dst) == BuiltinType::BT_NAT) {
                        self.tc_not_checkable(self.ast_ref().at_const(id).span, "converts into 'int' or 'nat'");
                    }
                    let mut alias = false;
                    if self.ast_ref().at_const(tyn).kind == NodeKind::NODE_TYPE_PATH {
                        let td = self.ast_ref().resolution_def(tyn);
                        alias = td.node != NODE_NONE && (td.module == self.cur_module() || td.module as usize < self.pkg_count()) && self.mod_ast_ref(
                            td.module,
                        ).at_const(td.node).kind == NodeKind::NODE_TYPE_ALIAS;
                    }
                    if self.lint && !alias && src != TYPE_NONE && src == dst && self.ast_ref().at_const(
                        self.ast_ref().at_const(id).as_data.cast.expression,
                    ).kind != NodeKind::NODE_LITERAL {
                        let csp = self.ast_ref().at_const(id).span;
                        self.errors.warn_span(
                            dc::UNNECESSARY_CAST_EXPRESSION_ALREADY_HAS_TYPE,
                            csp,
                            format("unnecessary cast: the expression already has this type"),
                        );
                        self.tc_cast_drop_fix(id);
                    }
                    if src != TYPE_NONE && dst != TYPE_NONE && self.type_at(src).kind == TypeKind::TYPE_POINTER && self.type_at(
                        dst,
                    ).kind == TypeKind::TYPE_REFERENCE {
                        if self.tc_needs_unsafe() {
                            let sp = self.ast_ref().at_const(id).span;
                            self.errors.emit_span(
                                dc::CASTING_RAW_POINTER_REFERENCE_REQUIRES_UNSAFE,
                                sp,
                                format("casting a raw pointer to a reference requires 'unsafe'"),
                            );
                        }
                    }
                    if src != TYPE_NONE && dst != TYPE_NONE && self.type_at(src).kind == TypeKind::TYPE_BUILTIN && self.type_at(
                        dst,
                    ).kind == TypeKind::TYPE_REFERENCE {
                        let sp = self.ast_ref().at_const(id).span;
                        self.errors.emit_span(
                            dc::REFERENCE_NEVER_COMES_NUMBER_CAST_RAW,
                            sp,
                            format(
                                "a reference never comes from a number; cast to a raw pointer and dereference it inside 'unsafe'",
                            ),
                        );
                    }
                    if src != TYPE_NONE && dst != TYPE_NONE && self.type_at(src).kind == TypeKind::TYPE_REFERENCE && self.type_at(
                        src,
                    ).qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && self.type_at(dst).kind == TypeKind::TYPE_POINTER && self.type_at(
                        dst,
                    ).qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && !self.in_unsafe_cell() {
                        let sp = self.ast_ref().at_const(id).span;
                        self.errors.emit_span(
                            dc::CANNOT_CAST_IMMUTABLE_REFERENCE_MUT_POINTER,
                            sp,
                            format(
                                "cannot cast an immutable reference to a '*mut' pointer; use '&mut', or 'UnsafeCell' for interior mutability",
                            ),
                        );
                    }
                    if src != TYPE_NONE && dst != TYPE_NONE && self.type_at(src).kind == TypeKind::TYPE_POINTER && self.type_at(
                        src,
                    ).qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && self.type_at(dst).kind == TypeKind::TYPE_POINTER && self.type_at(
                        dst,
                    ).qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && !self.in_unsafe_cell() {
                        let sp = self.ast_ref().at_const(id).span;
                        self.errors.emit_span(
                            dc::CANNOT_CAST_CONST_POINTER_MUT_POINTER,
                            sp,
                            format(
                                "cannot cast a '*const' pointer to a '*mut' pointer; take it from '&mut' ('as_mut_ptr'), use 'UnsafeCell' for interior mutability, or 'std::mem::ptr::cast_mut' for a C interface",
                            ),
                        );
                    }
                    if src != TYPE_NONE && dst != TYPE_NONE && self.is_int(src) && self.type_at(dst).kind == TypeKind::TYPE_POINTER && self.type_at(
                        dst,
                    ).qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                        let sp = self.ast_ref().at_const(id).span;
                        self.errors.emit_span(
                            dc::CANNOT_CAST_NUMBER_MUT_POINTER,
                            sp,
                            format(
                                "cannot cast a number to a '*mut' pointer; keep the '*mut' pointer, or use 'std::mem::ptr::from_addr_mut' for an address that came from one",
                            ),
                        );
                    }
                    if src != TYPE_NONE && dst != TYPE_NONE && self.type_at(src).kind == TypeKind::TYPE_REFERENCE && self.type_at(
                        dst,
                    ).kind == TypeKind::TYPE_POINTER && !self.tc_same_shape(
                        self.type_at(src).as_data.elem,
                        self.type_at(dst).as_data.elem,
                    ) {
                        let sp = self.ast_ref().at_const(id).span;
                        let mut own = *self.type_at(dst);
                        own.as_data.elem = self.type_at(src).as_data.elem;
                        let ot = self.ast_mut().intern_type(own);
                        self.errors.emit_span(
                            dc::REFERENCE_CASTS_ONLY_POINTER_CAST_FIRST,
                            sp,
                            format(
                                "a reference to '{}' casts only to a pointer to '{}': cast to '{}' first, then to '{}'",
                                self.type_str(self.type_at(src).as_data.elem).as_str(),
                                self.type_str(self.type_at(src).as_data.elem).as_str(),
                                self.type_str(ot).as_str(),
                                self.type_str(dst).as_str(),
                            ),
                        );
                    }
                    let vcast = src != TYPE_NONE && dst != TYPE_NONE && src != dst && (self.type_at(src).is_vec() || self.type_at(
                        dst,
                    ).is_vec());
                    if vcast {
                        self.tc_vec_cast(id, src, dst);
                    }
                    let erased = !vcast && src != TYPE_NONE && dst != TYPE_NONE && src != dst && self.type_at(dst).kind == TypeKind::TYPE_DYN && self.compatible_in(
                        dst,
                        self.ast_ref().at_const(id).as_data.cast.expression,
                        false,
                    );
                    let converted = vcast || erased || src != TYPE_NONE && dst != TYPE_NONE && src != dst && self.tc_cast_conv(
                        id,
                        self.ast_ref().at_const(id).as_data.cast.expression,
                        src,
                        dst,
                    );
                    if !converted && src != TYPE_NONE && dst != TYPE_NONE && src != dst {
                        let sk = self.type_at(src).kind;
                        let dk = self.type_at(dst).kind;
                        let mut se = TYPE_NONE;
                        let array_view = sk == TypeKind::TYPE_ARRAY && self.slice_kind(dst, &mut se) != 0;
                        let aggregate = array_view || sk == TypeKind::TYPE_STRUCT || sk == TypeKind::TYPE_ENUM || sk == TypeKind::TYPE_FUNCTION || dk == TypeKind::TYPE_STRUCT || dk == TypeKind::TYPE_ENUM || dk == TypeKind::TYPE_FUNCTION || dk == TypeKind::TYPE_DYN;
                        let enum_int = self.is_plain_enum(src) && self.is_int(dst) || self.is_plain_enum(dst) && self.is_int(
                            src,
                        );
                        let complex_lossy = sk == TypeKind::TYPE_BUILTIN && bt_is_complex(self.type_at(src).builtin()) && dk == TypeKind::TYPE_BUILTIN && !bt_is_complex(
                            self.type_at(dst).builtin(),
                        );
                        let fn_ptr = sk == TypeKind::TYPE_FUNCTION && self.type_at(dst).fn_sig() && self.fn_compatible(
                            dst,
                            src,
                        );
                        let usz = Ast::builtin(BuiltinType::BT_USIZE);
                        let to_fn = src == usz && self.tc_fn_ptr(dst);
                        let fn_addr = to_fn || dst == usz && self.tc_fn_ptr(src);
                        if to_fn && self.tc_needs_unsafe() {
                            self.err_unsafe(
                                self.ast_ref().at_const(id).span,
                                "casting an address to a function pointer",
                            );
                        }
                        if aggregate && !enum_int && !fn_ptr && !fn_addr || complex_lossy {
                            let s = self.type_str(src);
                            let d = self.type_str(dst);
                            let sp = self.ast_ref().at_const(id).span;
                            self.errors.emit_span(
                                dc::INVALID_CAST,
                                sp,
                                format("invalid cast from '{}' to '{}'", s.as_str(), d.as_str()),
                            );
                            if array_view {
                                self.errors.note(format("an array converts to a slice implicitly; drop the cast"));
                            }
                        }
                    }
                    result = dst;
                }
            },
            NODE_SIZEOF | NODE_ALIGNOF => {
                let v = self.ast_ref().at_const(id).as_data.single.value;
                let d = self.ast_ref().resolution_def(v);
                let mut dk = NodeKind::NODE_NONE_KIND;
                if d.node != NODE_NONE && d.module == self.cur_module() {
                    dk = self.ast_ref().at_const(d.node).kind;
                }
                if dk == NodeKind::NODE_LET || dk == NodeKind::NODE_PARAMETER || dk == NodeKind::NODE_FOR || dk == NodeKind::NODE_INLINE_FOR || dk == NodeKind::NODE_IDENTIFIER || dk == NodeKind::NODE_PATTERN_NAME || dk == NodeKind::NODE_CONST {
                    let vt = self.ast_ref().type_of(d.node);
                    if vt == TYPE_NONE {
                        let vsp = self.ast_ref().at_const(v).span;
                        self.errors.emit_span(
                            dc::CANNOT_TAKE_SIZE_VALUE_HERE,
                            vsp,
                            format("cannot take the size of this value here"),
                        );
                    }
                    self.ast_mut().set_type(v, vt);
                } else {
                    let st = self.resolve_type(v);
                    self.tc_size_limit(st, self.ast_ref().at_const(v).span);
                }
                result = Ast::builtin(BuiltinType::BT_USIZE);
            },
            NODE_VA_EXPR => {
                let vo = self.ast_ref().at_const(id).as_data.va_op;
                let apt = self.check_expr(vo.ap);
                if apt != TYPE_NONE {
                    let ay = *self.type_at(apt);
                    if !(ay.kind == TypeKind::TYPE_BUILTIN && ay.builtin() == BuiltinType::BT_VALIST) {
                        let sp = self.ast_ref().at_const(vo.ap).span;
                        let ty = self.type_str(apt);
                        self.errors.emit_span(
                            dc::EXPECTED_VA_LIST_FOUND,
                            sp,
                            format("expected a 'va_list', found '{}'", ty.as_str()),
                        );
                    }
                }
                if vo.op == VA_ARG {
                    if self.tc_needs_unsafe() {
                        self.err_unsafe(self.ast_ref().at_const(id).span, "reading a variadic argument with 'va_arg'");
                    }
                    result = self.resolve_type(vo.extra);
                } else {
                    if vo.op == VA_START {
                        self.check_expr(vo.extra);
                    }
                    result = Ast::builtin(BuiltinType::BT_VOID);
                }
            },
            NODE_GENERIC_SPECIALIZATION => {
                let inner = self.ast_ref().at_const(id).as_data.specialization.expression;
                let types = self.ast_ref().at_const(id).as_data.specialization.types;
                self.tc_check_targs(self.ast_ref().resolution_def(inner), types);
                let d = self.ast_ref().resolution_def(inner);
                let mut is_agg = false;
                let mut is_alias = false;
                if d.node != NODE_NONE {
                    let dn = self.mod_ast_ref(d.module).at_const(d.node);
                    is_alias = dn.kind == NodeKind::NODE_TYPE_ALIAS && dn.as_data.type_alias.generics.len > 0;
                    is_agg = is_alias || (dn.kind == NodeKind::NODE_ENUM || dn.kind == NodeKind::NODE_STRUCT) && self.mod_ast_ref(
                        d.module,
                    ).ext(d.node).aggregate.generics.len > 0 && types.len > 0;
                }
                if is_agg && !self.tc_targ_count_ok(self.cur_module(), types, d, id) {
                    result = TYPE_ERROR;
                } else if is_agg {
                    if types.len > 8 {
                        let sp = self.ast_ref().at_const(id).span;
                        self.errors.emit_span(
                            dc::TOO_MANY_GENERIC_ARGUMENTS_MAXIMUM_8,
                            sp,
                            format("too many generic arguments ({}; the maximum is 8)", types.len),
                        );
                    }
                    let mut ta = Tys8 {};
                    let mut tn: u8 = 0;
                    let mut j: u32 = 0;
                    while j < types.len && tn < 8 {
                        let tj = self.ast_ref().list(types)[j as usize];
                        j = j + 1;
                        if self.ast_ref().at_const(tj).kind == NodeKind::NODE_LIFETIME {
                            continue;
                        }
                        ta[tn as usize] = if self.tc_arg_is_const(self.cur_module(), tj) {
                            self.ast_ref().type_of(tj)
                        } else {
                            self.resolve_type(tj)
                        };
                        tn = tn + 1;
                    }
                    self.apply_default_args(d.module, d.node, &mut ta, &mut tn);
                    result = if is_alias {
                        self.tc_alias_expand(self.cur_module(), id, d, &ta[0], tn)
                    } else {
                        self.ast_mut().intern_instance(d.module, d.node, ta.as_slice()[0..tn as usize])
                    };
                } else if self.tc_variant_path(inner) {
                    let en = self.ast_ref().at_const(self.ast_ref().at_const(inner).as_data.member.object).span;
                    let vn = self.name_span(self.ast_ref().at_const(inner).as_data.member.member);
                    self.err_variant_targs(self.ast_ref().at_const(id).span, en, vn);
                } else {
                    let mut fsig = TYPE_NONE;
                    if d.node != NODE_NONE && types.len > 0 {
                        let dn = self.mod_ast_ref(d.module).at_const(d.node);
                        if dn.kind == NodeKind::NODE_FUNCTION && self.mod_ast_ref(d.module).ext(d.node).function.generics.len > 0 {
                            let mut ta = Tys8 {};
                            let mut tn: u8 = 0;
                            let mut j: u32 = 0;
                            while j < types.len && tn < 8 {
                                let tj = self.ast_ref().list(types)[j as usize];
                                j = j + 1;
                                if self.ast_ref().at_const(tj).kind == NodeKind::NODE_LIFETIME {
                                    continue;
                                }
                                ta[tn as usize] = self.ast_ref().type_of(tj);
                                tn = tn + 1;
                            }
                            self.ast_mut().set_type_args(id, ta.as_slice()[0..tn as usize]);
                            if tn as u32 == self.mod_ast_ref(d.module).ext(d.node).function.generics.len && id != self.icx.callee_node {
                                fsig = self.tc_fn_value_sig(id, d, &ta[0], tn);
                            }
                        }
                    }
                    result = self.check_expr(inner);
                    let vd = self.ast_ref().resolution_def(inner);
                    if id != self.icx.callee_node && !untyped(result) && vd.node != NODE_NONE && (vd.module == self.cur_module() || vd.module as usize < self.pkg_count()) && self.mod_ast_ref(
                        vd.module,
                    ).at_const(vd.node).kind == NodeKind::NODE_FUNCTION && !self.tc_targ_arity_ok(vd, types) {
                        result = TYPE_ERROR;
                        fsig = TYPE_NONE;
                    }
                    if fsig != TYPE_NONE {
                        result = fsig;
                    }
                }
            },
            NODE_MATCH => {
                result = self.check_match_expr(id, expected, self.icx.stmt_match == id);
            },
            NODE_ARRAY_LITERAL => {
                result = self.check_array_literal(id, expected);
            },
            NODE_STRUCT_INITIALIZER => {
                result = self.check_struct_init(id, expected);
            },
            NODE_BLOCK => {
                result = self.check_block_value(id, expected);
            },
            NODE_FORALL | NODE_EXISTS => {
                result = self.tc_quantifier(id);
            },
            NODE_OLD => {
                result = self.tc_old(id, expected);
            },
            NODE_WHILE => {
                self.loop_depth = self.loop_depth + 1;
                let le = self.tc_loop_push(tok::Span { start: 0, end: 0 }, id, true);
                self.tc_contracts(id, TYPE_NONE);
                self.check_stmt(self.ast_ref().at_const(id).as_data.while_stmt.body);
                if le >= 0 {
                    result = self.loop_stack[le as usize].break_ty;
                    self.tc_loop_pop(le, self.ast_ref().at_const(id).span);
                }
                if result == TYPE_NONE {
                    result = self.ast_mut().intern_type(Ty { kind: TYPE_NEVER });
                }
                self.loop_depth = self.loop_depth - 1;
            },
            NODE_IF => {
                result = self.check_if_value(id, expected);
            },
            NODE_TUPLE => {
                result = self.check_tuple_value(id, expected);
            },
            NODE_RANGE => {
                let mut want = TYPE_NONE;
                if self.prelude_instance_args_hit(expected, self.ph_range, &mut want, 1) != 1 {
                    want = TYPE_NONE;
                }
                let rs = self.ast_ref().at_const(id).as_data.pattern_range.start;
                let re = self.ast_ref().at_const(id).as_data.pattern_range.end;
                let s = self.check_expr_w(rs, want);
                let e = self.check_expr_w(re, want);
                let mut elem = self.range_type(id, s, e);
                if want != TYPE_NONE && elem != TYPE_NONE && elem != want && self.compatible(want, rs) && self.compatible(
                    want,
                    re,
                ) {
                    elem = want;
                    if self.ast_ref().coerce_of(rs) == null && self.ast_ref().dyn_use_at(rs) == null {
                        self.ast_mut().set_type(rs, want);
                    }
                    if self.ast_ref().coerce_of(re) == null && self.ast_ref().dyn_use_at(re) == null {
                        self.ast_mut().set_type(re, want);
                    }
                }
                if self.ast_ref().at_const(id).as_data.pattern_range.start == NODE_NONE || self.ast_ref().at_const(id).as_data.pattern_range.end == NODE_NONE {
                    let sp = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::RANGE_VALUE_NEEDS_BOTH_START_END,
                        sp,
                        format("a range value needs both a start and an end"),
                    );
                } else {
                    result = pick(elem != TYPE_NONE, self.prelude_range_type(elem), TYPE_NONE);
                }
            },
            _ => {},
        }
        // Post-check fixups: projection misuse, error propagation, operator/region/const marking.
        if nk == NodeKind::NODE_IDENTIFIER && result != TYPE_NONE && self.type_at(result).kind == TypeKind::TYPE_FIELD_PROJECTION && !self.icx.proj_obj_ok {
            let bsp2 = self.ast_ref().at_const(id).span;
            self.errors.emit_span(
                dc::FIELD_BINDER_ONLY_USED_THROUGH_NAME,
                bsp2,
                format("the field binder is only used through '.name', '.index', or '.value'"),
            );
        }
        if result == TYPE_NONE && (self.errors.errors.len() != ne0 || self.err_exprs != nx0) {
            result = TYPE_ERROR;
        }
        if result == TYPE_ERROR {
            self.err_exprs += 1;
        }
        if (nk == NodeKind::NODE_BINARY || nk == NodeKind::NODE_UNARY && self.ast_ref().at_const(id).as_unary().op != TokenType::Star && self.ast_ref().at_const(
            id,
        ).as_unary().op != TokenType::Ampersand) && result != TYPE_NONE && result != TYPE_ERROR && self.type_at(result).has_pat() {
            result = self.ast_mut().pat_base(result);
        }
        self.ast_mut().set_type(id, result);
        if self.has_reg && (nk == NodeKind::NODE_ARRAY_LITERAL || nk == NodeKind::NODE_TUPLE || nk == NodeKind::NODE_UNARY || nk == NodeKind::NODE_CAST) {
            self.tc_no_held_reg(id, result);
        }
        if (nk == NodeKind::NODE_BINARY || nk == NodeKind::NODE_UNARY || nk == NodeKind::NODE_ASSIGNMENT) && self.err_exprs == nx0 {
            self.tc_ct_check(id);
        }
        return result;
    }

    pub(module) fn tc_array_lit_extent(self: &mut Self, id: NodeId, sparse: &mut bool) i64 {
        let elements = self.ast_ref().at_const(id).as_data.array_literal.elements;
        let mut cursor: i64 = 0;
        let mut extent: i64 = 0;
        for i in 0..elements.len {
            let eid = self.ast_ref().list(elements)[i as usize];
            let el = self.ast_ref().at_const(eid);
            let mut pos = cursor;
            if el.kind == NodeKind::NODE_FIELD_INITIALIZER {
                *sparse = true;
                if self.cir() == null {
                    return -1;
                }
                let lv = self.ev(self.cur_module(), el.as_data.field_initializer.name);
                if lv.kind != iri::IV_INT || lv.i < 0 {
                    return -1;
                }
                pos = lv.i;
                if pos > 0xFFFFFFFFi64 {
                    pos = 0xFFFFFFFFi64;
                }
            }
            if pos + 1 > extent {
                extent = pos + 1;
            }
            cursor = pos + 1;
        }
        return extent;
    }

    fn tc_check_elem(self: &mut Self, eid: NodeId, we: TypeId) TypeId {
        if we == TYPE_NONE {
            return self.check_expr(eid);
        }
        if self.tc_generic_fn_named(eid).node != NODE_NONE {
            let et = self.check_expr(eid);
            if et != TYPE_NONE && self.type_at(we).kind == TypeKind::TYPE_FUNCTION && self.type_at(et).kind == TypeKind::TYPE_FUNCTION && !self.fn_compatible(
                we,
                et,
            ) && self.tc_coerce_generic_fn(we, eid) {
                return we;
            }
            return et;
        }
        let ek = self.ast_ref().at_const(eid).kind;
        if ek == NodeKind::NODE_CLOSURE || ek == NodeKind::NODE_TUPLE || self.tc_bare_generic_variant(eid) || self.tc_bare_generic_struct_lit(
            eid,
        ) || self.tc_needs_want(eid, true) {
            return self.check_expr_w(eid, we);
        }
        if ek == NodeKind::NODE_ARRAY_LITERAL && self.type_at(we).kind == TypeKind::TYPE_ARRAY {
            if self.check_expr_w(eid, we) == TYPE_NONE {
                return TYPE_NONE;
            }
            if !self.compatible(we, eid) {
                self.err_mismatch(eid, we);
            }
            return we;
        }
        let wy = *self.type_at(we);
        if wy.kind == TypeKind::TYPE_BUILTIN && (bt_is_int(wy.builtin()) || bt_is_float(wy.builtin())) {
            return self.check_expr_w(eid, we);
        }
        return self.check_expr(eid);
    }

    const fn wanted_elem(self: &mut Self, expected: TypeId) TypeId {
        if expected == TYPE_NONE {
            return TYPE_NONE;
        }
        let ex = *self.type_at(expected);
        if ex.kind == TypeKind::TYPE_ARRAY || ex.kind == TypeKind::TYPE_SIMD {
            return ex.as_data.arr.elem;
        }
        let mut se = TYPE_NONE;
        let _ = self.slice_kind(expected, &mut se);
        return se;
    }

    fn elements_fit(self: &mut Self, elements: NodeList, we: TypeId) bool {
        for i in 0..elements.len {
            let eid = self.ast_ref().list(elements)[i as usize];
            let el = self.ast_ref().at_const(eid);
            let vid = if el.kind == NodeKind::NODE_FIELD_INITIALIZER {
                el.as_data.field_initializer.value
            } else {
                eid
            };
            if !self.compatible_in(we, vid, true) {
                return false;
            }
        }
        return true;
    }

    fn check_array_literal(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        self.eng_hold(true);
        let fm = self.lt_env.len();
        if !self.ast_ref().at_const(id).as_array_literal().repeat {
            self.tc_frame_parts(
                id,
                self.ast_ref().at_const(id).as_data.array_literal.elements,
                NodeKind::NODE_ARRAY_TYPE,
            );
        }
        let r9 = self.check_array_literal_i(id, expected);
        self.lt_env.truncate(fm);
        self.eng_hold(false);
        return r9;
    }

    fn check_array_literal_i(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        let elements = self.ast_ref().at_const(id).as_data.array_literal.elements;
        if self.ast_ref().at_const(id).as_array_literal().repeat {
            return self.check_array_repeat(elements, expected);
        }
        if elements.len == 0 {
            let ee = self.wanted_elem(expected);
            if ee != TYPE_NONE {
                return self.ast_mut().intern_type(
                    Ty { kind: TYPE_ARRAY, as_data: TyAs { arr: TyArr { elem: ee, len: 0 } } },
                );
            }
            let sp = self.ast_ref().at_const(id).span;
            self.errors.emit_span(
                dc::CANNOT_INFER_ELEMENT_TYPE_EMPTY_ARRAY,
                sp,
                format("cannot infer the element type of an empty array literal"),
            );
            return TYPE_NONE;
        }
        let mut elem = TYPE_NONE;
        let mut mis = NODE_NONE;
        let mut mis_t = TYPE_NONE;
        let we = self.wanted_elem(expected);
        for i in 0..elements.len {
            let eid = self.ast_ref().list(elements)[i as usize];
            let ew = pick(we != TYPE_NONE || elem == TYPE_NONE || self.tc_lit_len_differs(eid, elem), we, elem);
            let el = *self.ast_ref().at_const(eid);
            let mut et = TYPE_NONE;
            if el.kind == NodeKind::NODE_FIELD_INITIALIZER {
                let it = self.check_expr(el.as_data.field_initializer.name);
                if !untyped(it) {
                    let iy = *self.type_at(it);
                    if !(iy.kind == TypeKind::TYPE_BUILTIN && (bt_is_int(iy.builtin()) || iy.builtin() == BuiltinType::BT_CHAR)) {
                        let sp = self.ast_ref().at_const(el.as_data.field_initializer.name).span;
                        self.errors.emit_span(
                            dc::ARRAY_DESIGNATOR_INDEX_MUST_INTEGER,
                            sp,
                            format("array designator index must be an integer"),
                        );
                    } else {
                        self.ev_err = false;
                        if self.cir() != null && self.ev(self.cur_module(), el.as_data.field_initializer.name).kind == iri::IV_NONE && !self.ev_err {
                            let sp = self.ast_ref().at_const(el.as_data.field_initializer.name).span;
                            if self.cir_mut().trap_get().len() != 0 {
                                self.errors.emit_span(
                                    dc::ARRAY_DESIGNATOR_INDEX_MUST_CONSTANT_EXPRESSION,
                                    sp,
                                    format(
                                        "array designator index must be a constant expression: {}",
                                        self.cir_mut().trap_detail(),
                                    ),
                                );
                            } else {
                                self.errors.emit_span(
                                    dc::ARRAY_DESIGNATOR_INDEX_MUST_CONSTANT_EXPRESSION,
                                    sp,
                                    format("array designator index must be a constant expression"),
                                );
                            }
                        }
                    }
                }
                et = self.tc_check_elem(el.as_data.field_initializer.value, ew);
            } else {
                et = self.tc_check_elem(eid, ew);
            }
            if elem == TYPE_NONE {
                elem = et;
            } else if et != elem && et != TYPE_NONE {
                let e0 = self.type_at(elem).kind;
                let ei = self.type_at(et).kind;
                if !(e0 == TypeKind::TYPE_FUNCTION && ei == TypeKind::TYPE_FUNCTION && self.fn_compatible(elem, et)) && mis == NODE_NONE {
                    mis = eid;
                    mis_t = et;
                }
            }
        }
        if elem == TYPE_NONE && we != TYPE_NONE && self.elements_fit(elements, we) {
            elem = we;
        }
        if elem == TYPE_NONE && self.tc_all_null(elements) {
            let sp = self.ast_ref().at_const(id).span;
            self.errors.emit_span(
                dc::CANNOT_INFER_ELEMENT_TYPE_ARRAY_LITERAL,
                sp,
                format("cannot infer the element type of an array literal of 'null'; annotate the pointer type"),
            );
            return TYPE_NONE;
        }
        if elem != TYPE_NONE {
            if we != TYPE_NONE && (we != elem || mis != NODE_NONE) && self.elements_fit(elements, we) {
                elem = we;
                mis = NODE_NONE;
                self.tc_retype_array_elems(elements, we);
                self.tc_view_array_elems(elements, we);
                self.tc_erase_array_elems(elements, we);
            } else if mis != NODE_NONE && we == TYPE_NONE && self.elements_fit(elements, elem) {
                mis = NODE_NONE;
                self.tc_retype_array_elems(elements, elem);
            }
            if mis != NODE_NONE {
                let ey = *self.type_at(elem);
                let my = *self.type_at(mis_t);
                if ey.kind == TypeKind::TYPE_ARRAY && my.kind == TypeKind::TYPE_ARRAY && !ey.arr_sym() && !my.arr_sym() && ey.as_data.arr.len != my.as_data.arr.len {
                    self.errors.emit_span(
                        dc::ARRAY_LITERAL_ELEMENT_HAS_LENGTH_BUT,
                        self.ast_ref().at_const(mis).span,
                        format(
                            "array literal element has length {}, but the first element has length {}",
                            my.as_data.arr.len,
                            ey.as_data.arr.len,
                        ),
                    );
                } else {
                    self.err_mismatch(mis, elem);
                }
                return TYPE_NONE;
            }
            let mut sparse = false;
            let ext = self.tc_array_lit_extent(id, &mut sparse);
            if ext > 0xFFFFFFFFi64 {
                self.errors.emit_span(
                    dc::ARRAY_LITERAL_EXTENT_EXCEEDS_MAXIMUM_ARRAY,
                    self.ast_ref().at_const(id).span,
                    format("array literal extent exceeds the maximum array length 4294967295"),
                );
                return TYPE_NONE;
            }
            if ext < 0 {
                return TYPE_NONE;
            }
            return self.ast_mut().intern_type(
                Ty { kind: TYPE_ARRAY, as_data: TyAs { arr: TyArr { elem: elem, len: ext as u32 } } },
            );
        }
        return TYPE_NONE;
    }

    fn tc_lit_len_differs(self: &Self, eid: NodeId, t: TypeId) bool {
        let ty = *self.type_at(t);
        let n = self.ast_ref().at_const(eid);
        if ty.kind != TypeKind::TYPE_ARRAY || ty.arr_sym() || n.kind != NodeKind::NODE_ARRAY_LITERAL || n.as_array_literal().repeat {
            return false;
        }
        let els = n.as_data.array_literal.elements;
        for i in 0..els.len {
            if self.ast_ref().at_const(self.ast_ref().list(els)[i as usize]).kind == NodeKind::NODE_FIELD_INITIALIZER {
                return false;
            }
        }
        return els.len != ty.as_data.arr.len;
    }

    fn tc_all_null(self: &Self, elements: NodeList) bool {
        for i in 0..elements.len {
            let mut v = self.ast_ref().list(elements)[i as usize];
            if self.ast_ref().at_const(v).kind == NodeKind::NODE_FIELD_INITIALIZER {
                v = self.ast_ref().at_const(v).as_data.field_initializer.value;
            }
            let n = self.ast_ref().at_const(v);
            if n.kind != NodeKind::NODE_LITERAL || n.as_literal().token_type != TokenType::Null {
                return false;
            }
        }
        return true;
    }

    fn tc_view_array_elems(self: &mut Self, elements: NodeList, we: TypeId) {
        let mut se = TYPE_NONE;
        if self.slice_kind(we, &mut se) == 0 && self.type_at(we).kind != TypeKind::TYPE_SIMD {
            return;
        }
        for i in 0..elements.len {
            let mut v = self.ast_ref().list(elements)[i as usize];
            if self.ast_ref().at_const(v).kind == NodeKind::NODE_FIELD_INITIALIZER {
                v = self.ast_ref().at_const(v).as_data.field_initializer.value;
            }
            let vt = self.ast_ref().type_of(v);
            if vt != TYPE_NONE && self.type_at(vt).kind == TypeKind::TYPE_ARRAY {
                let _ = self.compatible(we, v);
            }
        }
    }

    fn tc_erase_array_elems(self: &mut Self, elements: NodeList, we: TypeId) {
        if self.type_at(we).kind != TypeKind::TYPE_DYN {
            return;
        }
        for i in 0..elements.len {
            let mut v = self.ast_ref().list(elements)[i as usize];
            if self.ast_ref().at_const(v).kind == NodeKind::NODE_FIELD_INITIALIZER {
                v = self.ast_ref().at_const(v).as_data.field_initializer.value;
            }
            if self.ast_ref().type_of(v) != we {
                let _ = self.compatible(we, v);
            }
        }
    }

    fn tc_retype_array_elems(self: &mut Self, elements: NodeList, we: TypeId) {
        let wy = *self.type_at(we);
        let flt = wy.kind == TypeKind::TYPE_BUILTIN && bt_is_float(wy.builtin());
        if wy.kind != TypeKind::TYPE_ARRAY && !flt {
            return;
        }
        for i in 0..elements.len {
            let mut v = self.ast_ref().list(elements)[i as usize];
            if self.ast_ref().at_const(v).kind == NodeKind::NODE_FIELD_INITIALIZER {
                v = self.ast_ref().at_const(v).as_data.field_initializer.value;
            }
            let vn = *self.ast_ref().at_const(v);
            if flt {
                if self.tc_float_lit_unpinned(v) {
                    let _ = self.compatible(we, v);
                }
            } else if vn.kind == NodeKind::NODE_ARRAY_LITERAL && !vn.as_array_literal().repeat {
                self.ast_mut().set_type(v, we);
                self.tc_retype_array_elems(vn.as_data.array_literal.elements, wy.as_data.arr.elem);
            }
        }
    }

    fn check_array_repeat(self: &mut Self, elements: NodeList, expected: TypeId) TypeId {
        let vid = self.ast_ref().list(elements)[0];
        let nid = self.ast_ref().list(elements)[1];
        let we = self.wanted_elem(expected);
        let mut elem = self.tc_check_elem(vid, we);
        if we != TYPE_NONE && we != elem && elem != TYPE_NONE && self.compatible_in(we, vid, true) {
            if self.type_at(elem).kind == TypeKind::TYPE_ARRAY || self.type_at(we).kind == TypeKind::TYPE_DYN || self.tc_float_lit_unpinned(
                vid,
            ) {
                let _ = self.compatible(we, vid);
            }
            elem = we;
        }
        let ct0 = self.ct_n;
        let cnt = self.check_expr(nid);
        let sp = self.ast_ref().at_const(nid).span;
        if cnt == TYPE_ERROR || self.ct_n != ct0 {
            return TYPE_ERROR;
        }
        if cnt != TYPE_NONE {
            let cy = *self.type_at(cnt);
            if !(cy.kind == TypeKind::TYPE_BUILTIN && bt_is_int(cy.builtin())) {
                self.errors.emit_span(
                    dc::ARRAY_REPEAT_COUNT_MUST_INTEGER,
                    sp,
                    format("an array repeat count must be an integer"),
                );
                return TYPE_NONE;
            }
        }
        let mut n: i64 = -1;
        let mut slen = TYPE_NONE;
        if self.cir() != null {
            self.ev_err = false;
            let cv = self.ev(self.cur_module(), nid);
            if self.ev_err {
                return TYPE_ERROR;
            }
            if cv.kind == iri::IV_INT {
                n = cv.i;
            } else if cv.kind == iri::IV_NONE {
                slen = self.tc_sym_len(self.cur_module(), nid);
                if self.lin_err {
                    return TYPE_NONE;
                }
            }
        }
        if n < 0 && slen == TYPE_NONE {
            if self.cir() != null && self.cir_mut().trap_get().len() != 0 {
                self.errors.emit_span(
                    dc::ARRAY_REPEAT_COUNT_CANNOT_EVALUATED,
                    sp,
                    format("an array repeat count cannot be evaluated: {}", self.cir_mut().trap_detail()),
                );
            } else {
                self.errors.emit_span(
                    dc::ARRAY_REPEAT_COUNT_MUST_CONSTANT_EXPRESSION,
                    sp,
                    format("an array repeat count must be a constant expression"),
                );
            }
            return TYPE_NONE;
        }
        if n > 0xFFFFFFFFi64 {
            self.errors.emit_span(
                dc::ARRAY_REPEAT_COUNT_EXCEEDS_MAXIMUM_ARRAY,
                sp,
                format("an array repeat count of {} exceeds the maximum array length 4294967295", n),
            );
            return TYPE_NONE;
        }
        if elem == TYPE_NONE {
            return TYPE_NONE;
        }
        if (n > 1 || slen != TYPE_NONE) && !self.tc_copy_marker(elem, 0) {
            let vsp = self.ast_ref().at_const(vid).span;
            if self.tc_type_is_free(elem) {
                self.errors.emit_span(
                    dc::ARRAY_REPEAT_NEEDS_VALUE_CAN_COPIED,
                    vsp,
                    format("an array repeat needs a value that can be copied; this one owns resources"),
                );
            } else {
                let tb = self.type_str(elem);
                self.errors.emit_span(
                    dc::ARRAY_REPEAT_NEEDS_VALUE_CAN_COPIED,
                    vsp,
                    format("an array repeat needs a value that can be copied; '{}' is not 'Copy'", tb.as_str()),
                );
            }
            return TYPE_NONE;
        }
        if slen != TYPE_NONE {
            return self.ast_mut().intern_array(TypeKind::TYPE_ARRAY, elem, slen);
        }
        return self.ast_mut().intern_type(
            Ty { kind: TYPE_ARRAY, as_data: TyAs { arr: TyArr { elem: elem, len: n as u32 } } },
        );
    }

    pub(module) fn tc_effective_ty(self: &Self, n: NodeId) TypeId {
        let dy = self.ast_ref().dyn_use_at(n);
        if dy != null {
            let dt = (unsafe &*dy).dyn_ty;
            if dt != TYPE_NONE {
                return dt;
            }
        }
        let co = self.ast_ref().coerce_of(n);
        if co != null {
            let ct = (unsafe &*co).target;
            if ct != TYPE_NONE {
                return ct;
            }
        }
        return self.ast_ref().type_of(n);
    }

    pub(module) fn tc_tail_adapt(self: &mut Self, expected: TypeId, lv: NodeId) bool {
        if expected == TYPE_NONE || lv == NODE_NONE {
            return false;
        }
        let mut vid = lv;
        let v0 = self.ast_ref().at_const(lv);
        if v0.kind == NodeKind::NODE_UNARY && v0.as_unary().op == TokenType::Minus {
            vid = v0.as_data.unary.operand;
        }
        let vk = self.ast_ref().at_const(vid).kind;
        if vk != NodeKind::NODE_LITERAL && !(vk == NodeKind::NODE_ARRAY_LITERAL && self.type_at(expected).kind == TypeKind::TYPE_SIMD) {
            if self.lint && self.ast_ref().valid(lv) && self.ast_ref().type_of(lv) == expected {
                self.tc_lint_redundant_coalesce(expected, lv);
            }
            return false;
        }
        if self.compatible(expected, lv) {
            if self.ast_ref().type_of(lv) != expected {
                let lk = self.tc_lit_kind(lv);
                if lk != 0 {
                    let _ = self.lit_adopt(lv, lk, expected);
                }
            }
            return true;
        }
        return false;
    }

    fn check_block_value(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        let stmts = self.ast_ref().at_const(id).as_data.block.statements;
        let ub_track = id == self.unsafe_blk_id;
        for i in 0..stmts.len {
            let sid = self.ast_ref().list(stmts)[i as usize];
            let tv = tail_value(self.ast_ref().at_const(sid), sid);
            let ub_u0 = self.icx.unsafe_used;
            let ub_f0 = self.icx.unsafe_feat;
            if i == stmts.len - 1 && tv != NODE_NONE {
                self.ast_mut().wl_yield();
                let _bt = self.check_expr_w(tv, expected);
            } else {
                self.check_stmt(sid);
            }
            if ub_track {
                self.unsafe_blk_total += 1;
                if self.icx.unsafe_used != ub_u0 || self.icx.unsafe_feat != ub_f0 {
                    self.unsafe_blk_used += 1;
                }
            }
        }
        if stmts.len > 0 {
            let lastid = self.ast_ref().list(stmts)[(stmts.len - 1) as usize];
            let lv = tail_value(self.ast_ref().at_const(lastid), lastid);
            if lv != NODE_NONE && self.ast_ref().at_const(lv).kind != NodeKind::NODE_ASSIGNMENT {
                let _ = self.tc_tail_adapt(expected, lv);
                return self.tc_effective_ty(lv);
            }
            if self.stmt_diverges(lastid, 0) {
                return self.ast_mut().intern_type(Ty { kind: TYPE_NEVER });
            }
            let ln = self.ast_ref().at_const(lastid);
            if ln.kind == NodeKind::NODE_EXPRESSION_STATEMENT && !untyped(expected) && !self.is_void_type(expected) {
                let vt = self.ast_ref().type_of(ln.as_data.single.value);
                if !untyped(vt) && !self.is_void_type(vt) {
                    self.err_semi_tail(ln.span.end);
                    return TYPE_ERROR;
                }
            }
            return Ast::builtin(BuiltinType::BT_VOID);
        }
        return Ast::builtin(BuiltinType::BT_VOID);
    }

    fn check_if_value(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        let ifd = self.ast_ref().at_const(id).as_data.if_stmt;
        self.check_cond(ifd.condition, "if");
        self.lint_const_cond(id, ifd.condition, false, false);
        let dead = self.tc_dead_branch(ifd.condition);
        self.ct_dead += (dead == 1) as u32;
        let then_ty = self.check_expr_w(ifd.then_branch, expected);
        self.ct_dead -= (dead == 1) as u32;
        if ifd.else_branch == NODE_NONE {
            let sp = self.ast_ref().at_const(id).span;
            self.errors.emit_span(
                dc::IF_USED_VALUE_MUST_HAVE_ELSE,
                sp,
                format("an 'if' used as a value must have an 'else' branch"),
            );
            return TYPE_NONE;
        }
        self.ct_dead += (dead == 2) as u32;
        let else_ty = self.check_expr_w(ifd.else_branch, expected);
        self.ct_dead -= (dead == 2) as u32;
        let then_never = then_ty != TYPE_NONE && self.type_at(then_ty).kind == TypeKind::TYPE_NEVER;
        let else_never = else_ty != TYPE_NONE && self.type_at(else_ty).kind == TypeKind::TYPE_NEVER;
        if then_never || else_never {
            return pick(then_never, else_ty, then_ty);
        }
        if expected != TYPE_NONE {
            if then_ty != TYPE_NONE && !self.compatible(expected, ifd.then_branch) {
                self.err_mismatch(ifd.then_branch, expected);
            }
            if else_ty != TYPE_NONE && !self.compatible(expected, ifd.else_branch) {
                self.err_mismatch(ifd.else_branch, expected);
            }
            return expected;
        }
        if then_ty != else_ty && then_ty != TYPE_NONE && else_ty != TYPE_NONE {
            let elit = self.tc_branch_lit(ifd.else_branch);
            if elit != NODE_NONE && self.tc_branch_adopt(ifd.else_branch, elit, then_ty, false) {
                return then_ty;
            }
            let tlit = self.tc_branch_lit(ifd.then_branch);
            if tlit != NODE_NONE && self.tc_branch_adopt(ifd.then_branch, tlit, else_ty, false) {
                return else_ty;
            }
            if elit == NODE_NONE && self.tc_value_adopt(ifd.else_branch, then_ty) {
                return then_ty;
            }
            if tlit == NODE_NONE && self.tc_value_adopt(ifd.then_branch, else_ty) {
                return else_ty;
            }
            if self.tc_tuple_adopt(ifd.else_branch, then_ty, false) {
                return then_ty;
            }
            if self.tc_tuple_adopt(ifd.then_branch, else_ty, false) {
                return else_ty;
            }
            if self.type_at(then_ty).kind == TypeKind::TYPE_FUNCTION && self.type_at(else_ty).kind == TypeKind::TYPE_FUNCTION && self.compatible(
                then_ty,
                ifd.else_branch,
            ) {
                return then_ty;
            }
            if !self.tc_semi_void(ifd.then_branch) && !self.tc_semi_void(ifd.else_branch) {
                self.err_mismatch(ifd.else_branch, then_ty);
            }
            return TYPE_NONE;
        }
        if then_ty == TYPE_NONE && else_ty != TYPE_NONE && self.tc_branch_takes(ifd.then_branch, else_ty) {
            return else_ty;
        }
        return then_ty;
    }

    fn check_tuple_value(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        let elems = self.ast_ref().at_const(id).as_data.array_literal.elements;
        if elems.len > TUPLE_MAX {
            let sp = self.ast_ref().at_const(id).span;
            self.errors.emit_span(
                dc::TUPLE_ARITY_LIMITED_4_ELEMENTS,
                sp,
                format("a tuple has at most {} elements: use a struct", TUPLE_MAX),
            );
            return TYPE_NONE;
        }
        let fm = self.lt_env.len();
        self.tc_frame_parts(id, elems, NodeKind::NODE_TUPLE_TYPE);
        let mut wargs = Tys8 {};
        let mut wn: i32 = -1;
        if expected != TYPE_NONE {
            wn = self.tuple_args_of(self.strip(expected), &mut wargs[0], TUPLE_MAX as i32);
        }
        let mut targs = Tys8 {};
        let mut own = TYPE_NONE;
        for i in 0..elems.len {
            let eid = self.ast_ref().list(elems)[i as usize];
            let et = self.tc_check_elem(
                eid,
                if i as i32 < wn {
                    wargs[i as usize]
                } else {
                    TYPE_NONE
                },
            );
            targs[i as usize] = et;
            if i == 1 {
                own = et;
            }
            if i as i32 < wn && et != wargs[i as usize] && self.compatible(wargs[i as usize], eid) {
                targs[i as usize] = wargs[i as usize];
                let num = self.is_numeric(et) && self.is_numeric(wargs[i as usize]);
                if self.ast_ref().dyn_use_at(eid) == null && self.ast_ref().coerce_of(eid) == null && !num {
                    self.ast_mut().set_type(eid, wargs[i as usize]);
                }
            }
        }
        self.lt_env.truncate(fm);
        if elems.len == 2 {
            self.tc_feature_row(self.ast_ref().list(elems)[0], self.ast_ref().list(elems)[1], targs[0], own);
        }
        return self.prelude_tuple_type(targs.as_slice()[0..elems.len as usize]);
    }
}
