// Function/method/variant call checking (`check_call*`), generic argument inference worklist,
// deferred type holes (`tc_dfr_*`), and `-s` simplify pass (`tc_simplify`).
import typechecker::typechecker::core as *;
import typechecker::typechecker::const_eval as *;
import typechecker::typechecker::lifetimes as *;
import typechecker::typechecker::types as *;
import typechecker::typechecker::methods as *;
import typechecker::typechecker::gen_reflect as *;
import typechecker::typechecker::satisfaction as *;
import typechecker::typechecker::obligations as *;
import typechecker::typechecker::compat as *;
import typechecker::typechecker::ops_fmt as *;
import typechecker::typechecker::exprs as *;
import typechecker::typechecker::stmts_pats as *;
import typechecker::typechecker::decls as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import module::loader as loader;
import ir::interp as iri;
import utils::errors as diag;
import typechecker::render as *;
import utils::diag_codes as dc;

extend TypeChecker {
    fn check_variant_call(self: &mut Self, id: NodeId, vmod: ModuleId, variant: NodeId, callee_ty: TypeId) TypeId {
        let args = self.ast_ref().at_const(id).as_data.call.args;
        let payload = self.mod_ast_ref(vmod).at_const(variant).as_data.variant.payload;
        let mut amod0: ModuleId = 0;
        let mut adecl0 = NODE_NONE;
        let mut gp0 = Defs8 {};
        let mut ga0 = Tys8 {};
        let mut gn0: i32 = 0;
        let _ = self.aggregate_of(callee_ty, &mut amod0, &mut adecl0, &mut gp0, &mut ga0, &mut gn0);
        let fm = self.lt_env.len();
        let pf = self.tc_frame_of(id);
        for i in 0..args.len.min(payload.len) {
            self.tc_frame_member(
                self.ast_ref().list(args)[i as usize],
                pf,
                vmod,
                self.mod_ast_ref(vmod).list(payload)[i as usize],
                adecl0,
            );
        }
        for i in 0..args.len {
            let mut want = TYPE_NONE;
            if i < payload.len {
                let pw = self.subst_type(
                    self.node_type_in(vmod, self.mod_ast_ref(vmod).list(payload)[i as usize]),
                    &gp0[0],
                    &ga0[0],
                    gn0,
                );
                want = pick(pw != TYPE_NONE && self.ast_ref().type_concrete(pw), pw, TYPE_NONE);
            }
            self.check_expr_w(self.ast_ref().list(args)[i as usize], want);
        }
        let sp = self.ast_ref().at_const(id).span;
        let mut enum_ty = callee_ty;
        if enum_ty != TYPE_NONE && self.type_at(enum_ty).kind == TypeKind::TYPE_ENUM {
            enum_ty = self.tc_infer_variant_instance(id, vmod, variant, enum_ty);
            if enum_ty == TYPE_NONE {
                self.lt_env.truncate(fm);
                return TYPE_NONE;
            }
        }
        let mut amod: ModuleId = 0;
        let mut adecl = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        let inst = self.aggregate_of(enum_ty, &mut amod, &mut adecl, &mut gp, &mut ga, &mut gn);
        if args.len != payload.len {
            let s2 = plural(payload.len);
            self.errors.emit_span(
                dc::VARIANT_EXPECTS_ARGUMENT_FOUND,
                sp,
                format("variant expects {} argument{}, found {}", payload.len, s2, args.len),
            );
        } else {
            for k in 0..args.len {
                let pid = self.mod_ast_ref(vmod).list(payload)[k as usize];
                let raw = self.node_type_in(vmod, pid);
                let mut pt = raw;
                if inst {
                    pt = self.subst_type(raw, &gp[0], &ga[0], gn);
                }
                let aid = self.ast_ref().list(args)[k as usize];
                if !self.compatible(pt, aid) {
                    self.err_mismatch_ann(aid, pt, vmod, pid);
                }
            }
        }
        self.lt_env.truncate(fm);
        return enum_ty;
    }

    fn tc_infer_ctor_instance(self: &mut Self, id: NodeId, agg_ty: TypeId, m: ModuleId, slots: NodeList) TypeId {
        let args = self.ast_ref().at_const(id).as_data.call.args;
        if args.len != slots.len {
            return agg_ty;
        }
        let mut ptys = Vector::<TypeId>::new();
        let mut vals = Vector::<NodeId>::new();
        ptys.reserve(args.len as usize);
        vals.reserve(args.len as usize);
        for k in 0..args.len {
            ptys.push(self.node_type_in(m, self.mod_ast_ref(m).list(slots)[k as usize]));
            vals.push(self.ast_ref().list(args)[k as usize]);
        }
        let odh = replace(&mut self.dfr_here, self.tc_dfr_root(id));
        let inst = self.tc_infer_agg_instance(self.ast_ref().at_const(id).span, agg_ty, &ptys, &vals, true);
        self.dfr_here = odh;
        if inst != TYPE_NONE {
            let cid = self.ast_ref().at_const(id).as_data.call.callee;
            self.ast_mut().set_type(cid, inst);
            self.tc_inst_bounds(id, inst);
        }
        return inst;
    }

    fn tc_infer_variant_instance(self: &mut Self, id: NodeId, vmod: ModuleId, variant: NodeId, enum_ty: TypeId) TypeId {
        let et = *self.type_at(enum_ty);
        let gens = self.mod_ast_ref(et.module).ext(et.as_data.decl).aggregate.generics;
        if gens.len == 0 || gens.len > 8 {
            return enum_ty;
        }
        let payload = self.mod_ast_ref(vmod).at_const(variant).as_data.variant.payload;
        return self.tc_infer_ctor_instance(id, enum_ty, vmod, payload);
    }

    fn tc_tuple_ctor_generic(self: &Self, ct: &Ty) bool {
        let sd = self.mod_ast_ref(ct.module).at_const(ct.as_data.decl);
        return sd.kind == NodeKind::NODE_STRUCT && self.mod_ast_ref(ct.module).ext_agg(ct.as_data.decl).is_tuple && self.mod_ast_ref(
            ct.module,
        ).ext(ct.as_data.decl).aggregate.generics.len != 0;
    }

    fn tc_infer_tuple_ctor_instance(self: &mut Self, id: NodeId, st: TypeId) TypeId {
        let y = *self.type_at(st);
        let members = self.mod_ast_ref(y.module).ext(y.as_data.decl).aggregate.members;
        return self.tc_infer_ctor_instance(id, st, y.module, members);
    }

    fn tc_infer_agg_instance(
        self: &mut Self,
        sp: tok::Span,
        ety: TypeId,
        ptys: &Vector<TypeId>,
        vals: &Vector<NodeId>,
        call: bool,
    ) TypeId {
        let et = *self.type_at(ety);
        let gens = self.mod_ast_ref(et.module).ext(et.as_data.decl).aggregate.generics;
        let mut ta = Tys8 {};
        if !self.tc_infer_gen_args(sp, et.module, gens, ptys, vals, call, false, &mut ta) {
            return TYPE_NONE;
        }
        return self.ast_mut().intern_instance(et.module, et.as_data.decl, ta.as_slice()[0..gens.len as usize]);
    }

    pub(module) fn tc_infer_gen_args(
        self: &mut Self,
        sp: tok::Span,
        em: ModuleId,
        gens: NodeList,
        ptys: &Vector<TypeId>,
        vals: &Vector<NodeId>,
        call: bool,
        want_err: bool,
        ta: &mut Tys8,
    ) bool {
        for k in 0..vals.len() {
            if self.ast_ref().type_of(*vals.at(k)) == TYPE_NONE {
                return false;
            }
        }
        let outer = self.icx.sv.session_open();
        for k in 0..gens.len {
            let gid = self.mod_ast_ref(em).list(gens)[k as usize];
            let _ = self.icx.sv.map_param(
                DefId { module: em, node: gid },
                self.mod_ast_ref(em).ext_gparam(gid).is_const,
            );
        }
        for k in 0..vals.len() {
            let v = *vals.at(k);
            let mut rd: u32 = 0;
            if self.tc_peek_lit_class(v) == 0 && self.tc_ref_lit(v, &mut rd) == NODE_NONE {
                self.tc_infer_ev(*ptys.at(k), self.ast_ref().type_of(v), true);
            }
        }
        for k in 0..gens.len {
            ta[k as usize] = self.icx.sv.s_resolve(k, it_conv_join);
            if ta[k as usize] == TYPE_NONE {
                ta[k as usize] = self.tc_default_arg(em, gens, k as u8, ta);
            }
        }
        let mut lits = false;
        for k in 0..vals.len() {
            if self.tc_lit_default(*vals.at(k), *ptys.at(k), ta) {
                lits = true;
            }
        }
        for k in 0..gens.len {
            if ta[k as usize] == TYPE_NONE && lits {
                ta[k as usize] = self.icx.sv.s_resolve(k, it_conv_join);
            }
        }
        self.tc_report_const_conflicts(sp);
        self.tc_report_type_conflicts(sp);
        let mut all = true;
        for k in 0..gens.len {
            if ta[k as usize] != TYPE_NONE {
                continue;
            }
            if want_err {
                ta[k as usize] = TYPE_ERROR;
                continue;
            }
            let gid = self.mod_ast_ref(em).list(gens)[k as usize];
            if self.dfr_here {
                ta[k as usize] = self.tc_dfr_hole(self.dfr_let, DefId { module: em, node: gid });
                continue;
            }
            all = false;
            if call {
                self.err_unresolved_generic(sp, em, gid);
            } else {
                let gsp = self.mod_ast_ref(em).at_const(self.mod_ast_ref(em).ext_name(gid)).as_data.name.text;
                self.errors.emit_span(
                    dc::CANNOT_INFER_GENERIC_ARGUMENT_STRUCT_LITERAL,
                    sp,
                    format(
                        "cannot infer the generic argument '{}' of this struct literal; give it an expected type or explicit type arguments",
                        diag::span_str(self.mod_src(em), gsp.start, gsp.end),
                    ),
                );
            }
        }
        self.icx.sv.session_close(&outer);
        return all;
    }

    pub(module) fn tc_alias_args_from(self: &mut Self, d: DefId, body: TypeId, want: TypeId, ta: &mut Tys8) bool {
        let gens = self.mod_ast_ref(d.module).at_const(d.node).as_data.type_alias.generics;
        let outer = self.icx.sv.session_open();
        for k in 0..gens.len {
            let gid = self.mod_ast_ref(d.module).list(gens)[k as usize];
            let _ = self.icx.sv.map_param(
                DefId { module: d.module, node: gid },
                self.mod_ast_ref(d.module).ext_gparam(gid).is_const,
            );
        }
        self.tc_infer_ev(body, want, false);
        let mut all = true;
        for k in 0..gens.len {
            ta[k as usize] = self.icx.sv.s_resolve(k, it_conv_join);
            all = all && ta[k as usize] != TYPE_NONE;
        }
        self.icx.sv.session_close(&outer);
        return all;
    }

    pub(module) const fn tc_is_iface_assoc_call(self: &Self, e: NodeId) bool {
        let a = self.ast_ref();
        let en = a.at_const(e);
        if en.kind != NodeKind::NODE_CALL {
            return false;
        }
        let cn = a.at_const(en.as_data.call.callee);
        if cn.kind != NodeKind::NODE_MEMBER || !cn.as_member().path {
            return false;
        }
        let ob = a.resolution_def(cn.as_data.member.object);
        return ob.node != NODE_NONE && (ob.module == self.cur_module() || ob.module as usize < self.pkg_count()) && self.mod_ast_ref(
            ob.module,
        ).at_const(ob.node).kind == NodeKind::NODE_INTERFACE;
    }

    fn tc_tuple_ctor_elem(self: &mut Self, callee: TypeId, i: u32) TypeId {
        if callee == TYPE_NONE || self.type_at(callee).kind != TypeKind::TYPE_STRUCT && self.type_at(callee).kind != TypeKind::TYPE_INSTANCE {
            return TYPE_NONE;
        }
        let mut tmod: ModuleId = 0;
        let mut tdecl = NODE_NONE;
        let mut tgp = Defs8 {};
        let mut tga = Tys8 {};
        let mut tgn: i32 = 0;
        if !self.aggregate_of(callee, &mut tmod, &mut tdecl, &mut tgp, &mut tga, &mut tgn) {
            return TYPE_NONE;
        }
        let sd = self.mod_ast_ref(tmod).at_const(tdecl);
        if sd.kind != NodeKind::NODE_STRUCT || !self.mod_ast_ref(tmod).ext_agg(tdecl).is_tuple || i >= self.mod_ast_ref(
            tmod,
        ).ext(tdecl).aggregate.members.len {
            return TYPE_NONE;
        }
        let mt = self.node_type_in(
            tmod,
            self.mod_ast_ref(tmod).list(self.mod_ast_ref(tmod).ext(tdecl).aggregate.members)[i as usize],
        );
        let et = self.subst_type(mt, &tgp[0], &tga[0], tgn);
        return pick(et != TYPE_NONE && self.ast_ref().type_concrete(et), et, TYPE_NONE);
    }

    fn tc_param_expected(self: &mut Self, callee: TypeId, callee_node: NodeId, argi: u32) TypeId {
        if callee == TYPE_NONE {
            return TYPE_NONE;
        }
        let ct = *self.type_at(callee);
        if ct.kind != TypeKind::TYPE_FUNCTION {
            let mut cd = self.ast_ref().resolution_def(callee_node);
            if cd.node == NODE_NONE && self.ast_ref().at_const(callee_node).kind == NodeKind::NODE_MEMBER {
                cd = self.ast_ref().resolution_def(self.ast_ref().at_const(callee_node).as_data.member.member);
            }
            if cd.node != NODE_NONE && cd.module as usize < self.pkg_count() && self.mod_ast_ref(cd.module).at_const(
                cd.node,
            ).kind == NodeKind::NODE_FUNCTION {
                let fd = self.mod_ast_ref(cd.module).ext(cd.node).function;
                if fd.generics.len > 0 && argi < fd.params.len {
                    let pn = self.mod_ast_ref(cd.module).list(fd.params)[argi as usize];
                    let ptn = self.mod_ast_ref(cd.module).at_const(pn).as_data.parameter.ty;
                    if ptn != NODE_NONE {
                        let pt0 = self.tc_targs_subst(callee_node, cd, self.decl_type_in(cd.module, pn));
                        if self.tc_expected_known(pt0) || pt0 != TYPE_NONE && !self.tc_names_fn_generics(pt0, cd) {
                            return pt0;
                        }
                    }
                }
            }
            return TYPE_NONE;
        }
        if ct.fn_sig() {
            if argi >= self.ast_ref().sig_len(&ct, false) {
                return TYPE_NONE;
            }
            return self.ast_ref().sig_at(&ct, false, argi);
        }
        let fnn = self.mod_ast_ref(ct.module).at_const(ct.as_data.decl);
        if fnn.kind != NodeKind::NODE_FUNCTION {
            return TYPE_NONE;
        }
        let cnn = *self.ast_ref().at_const(callee_node);
        let mut skip: u32 = 0;
        if cnn.kind == NodeKind::NODE_MEMBER && !cnn.as_member().path && self.mod_ast_ref(ct.module).ext(
            ct.as_data.decl,
        ).function.params.len > 0 {
            let md = self.ast_ref().resolution_def(cnn.as_data.member.member);
            if md.node != NODE_NONE && self.mod_ast_ref(md.module).at_const(md.node).kind == NodeKind::NODE_FUNCTION {
                skip = 1;
            }
        }
        if argi + skip >= self.mod_ast_ref(ct.module).ext(ct.as_data.decl).function.params.len {
            return TYPE_NONE;
        }
        let mut pt = self.decl_type_in(
            ct.module,
            self.mod_ast_ref(ct.module).list(self.mod_ast_ref(ct.module).ext(ct.as_data.decl).function.params)[(argi + skip) as usize],
        );
        if pt != TYPE_NONE && self.type_at(pt).kind == TypeKind::TYPE_GENERIC {
            let g = *self.type_at(pt);
            let fb = self.generic_fn_bound(g.module, g.as_data.decl);
            if fb != NODE_NONE {
                pt = self.lower_type_in(ct.module, fb);
            }
        }
        let qual = skip != 0 || cnn.kind == NodeKind::NODE_MEMBER && cnn.as_member().path;
        if pt != TYPE_NONE && !self.ast_ref().type_concrete(pt) && qual {
            let md = self.ast_ref().resolution_def(cnn.as_data.member.member);
            let mut extnode = NODE_NONE;
            if md.node != NODE_NONE {
                extnode = self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND);
            }
            let mut rm: ModuleId = 0;
            let mut rd = NODE_NONE;
            let mut gp = Defs8 {};
            let mut ga = Tys8 {};
            let mut gn: i32 = 0;
            let agok = extnode != NODE_NONE && self.aggregate_of(
                self.strip(self.ast_ref().type_of(cnn.as_data.member.object)),
                &mut rm,
                &mut rd,
                &mut gp,
                &mut ga,
                &mut gn,
            );
            if agok && gn > 0 {
                let mut sp2 = Defs8 {};
                let mut sa = Tys8 {};
                let mut ns: i32 = 0;
                self.frame_ext(md.module, extnode, &ga, gn, &mut sp2, &mut sa, &mut ns);
                pt = self.subst_type(pt, &sp2[0], &sa[0], ns);
            }
            let ry = *self.type_at(self.strip(self.ast_ref().type_of(cnn.as_data.member.object)));
            if extnode == NODE_NONE && md.node != NODE_NONE && skip != 0 && ry.kind == TypeKind::TYPE_GENERIC {
                let mut bp = Defs8 {};
                let mut ba = Tys8 {};
                let mut disp = TYPE_NONE;
                let nb = self.bound_method_subst(ry.module, ry.as_data.decl, md, &mut bp, &mut ba, false, &mut disp);
                pt = self.subst_type(pt, &bp[0], &ba[0], nb);
            }
        }
        let cdef = DefId { module: ct.module, node: ct.as_data.decl };
        pt = self.tc_targs_subst(callee_node, cdef, pt);
        if self.tc_expected_known(pt) || pt != TYPE_NONE && !self.tc_names_fn_generics(pt, cdef) {
            return pt;
        }
        return TYPE_NONE;
    }

    fn tc_names_fn_generics(self: &mut Self, t: TypeId, f: DefId) bool {
        let ext = self.enclosing(f.module, f.node, NodeKind::NODE_EXTEND);
        let ifc = self.enclosing(f.module, f.node, NodeKind::NODE_INTERFACE);
        let lists = [
            self.mod_ast_ref(f.module).ext(f.node).function.generics,
            if ext != NODE_NONE {
                self.mod_ast_ref(f.module).ext(ext).extend_def.generics
            } else if ifc != NODE_NONE {
                self.mod_ast_ref(f.module).ext(ifc).interface_def.generics
            } else {
                NodeList { start: 0, len: 0 }
            },
        ];
        for gens in lists {
            for k in 0..gens.len {
                if self.tc_ty_names_param(t, f.module, self.mod_ast_ref(f.module).list(gens)[k as usize], 0) {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn tc_targs_subst(self: &mut Self, callee_node: NodeId, fd: DefId, pt: TypeId) TypeId {
        let tas = self.tc_call_targs(callee_node);
        if tas.len == 0 || pt == TYPE_NONE || self.ast_ref().type_concrete(pt) {
            return pt;
        }
        let gens = self.mod_ast_ref(fd.module).ext(fd.node).function.generics;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut n: u32 = 0;
        for i in 0..tas.len {
            let tid = self.ast_ref().list(tas)[i as usize];
            if self.ast_ref().at_const(tid).kind == NodeKind::NODE_LIFETIME {
                continue;
            }
            if n >= gens.len || n >= 8 {
                break;
            }
            let gid = self.mod_ast_ref(fd.module).list(gens)[n as usize];
            let mut at = self.ast_ref().type_of(tid);
            if self.mod_ast_ref(fd.module).ext_gparam(gid).is_const {
                at = self.tc_const_as(at, self.pkg().const_param_bt(fd.module, gid), true);
            }
            if untyped(at) {
                return pt;
            }
            gp[n as usize] = DefId { module: fd.module, node: gid };
            ga[n as usize] = at;
            n += 1;
        }
        return self.subst_type(pt, &gp[0], &ga[0], n as i32);
    }

    const fn tc_expected_known(self: &Self, pt: TypeId) bool {
        if pt == TYPE_NONE {
            return false;
        }
        let y = *self.type_at(pt);
        return y.concrete || y.kind == TypeKind::TYPE_FUNCTION || y.arr_sym() && self.type_at(y.as_data.arr.elem).concrete;
    }

    fn tc_infer_worklist(
        self: &mut Self,
        fmod: ModuleId,
        fdecl: NodeId,
        gens: NodeList,
        bound: &mut Tys8,
        g: i32,
        processed: &mut u32,
        ambig: &mut u32,
    ) {
        let mut making_progress = true;
        while making_progress {
            making_progress = false;
            for k in 0..g {
                if bound[k as usize] == TYPE_NONE {
                    bound[k as usize] = self.icx.sv.s_resolve(k as u32, it_conv_join);
                }
                if bound[k as usize] == TYPE_NONE || (*processed & 1u32 << k as u32) != 0 {
                    continue;
                }
                *processed = *processed | 1u32 << k as u32;
                making_progress = true;
                let gid9 = self.mod_ast_ref(fmod).list(gens)[k as usize];
                let mut fev = bound[k as usize];
                let fy = *self.type_at(fev);
                if fy.kind == TypeKind::TYPE_GENERIC {
                    let cfb = self.generic_fn_bound(fy.module, fy.as_data.decl);
                    fev = if cfb != NODE_NONE {
                        self.lower_type_in(fy.module, cfb)
                    } else {
                        TYPE_NONE
                    };
                }
                if fev != TYPE_NONE && self.type_at(fev).kind == TypeKind::TYPE_FUNCTION {
                    let fb = self.generic_fn_bound_in(fmod, gid9, fdecl);
                    if fb != NODE_NONE {
                        self.tc_infer_ev(self.lower_type_in(fmod, fb), fev, false);
                    }
                }
                if self.tc_slot_obligations(
                    fmod,
                    fdecl,
                    gid9,
                    bound[k as usize],
                    gens,
                    bound,
                    g,
                    false,
                    tok::Span::empty(),
                ) {
                    *ambig = *ambig | 1u32 << k as u32;
                }
            }
            if !making_progress {
                for k in 0..g {
                    if (*ambig & 1u32 << k as u32) == 0 {
                        continue;
                    }
                    let gid9 = self.mod_ast_ref(fmod).list(gens)[k as usize];
                    if !self.tc_slot_obligations(
                        fmod,
                        fdecl,
                        gid9,
                        bound[k as usize],
                        gens,
                        bound,
                        g,
                        false,
                        tok::Span::empty(),
                    ) {
                        *ambig = *ambig & ~(1u32 << k as u32);
                        for j in 0..g {
                            if bound[j as usize] == TYPE_NONE && self.icx.sv.s_resolve(j as u32, it_conv_join) != TYPE_NONE {
                                making_progress = true;
                            }
                        }
                    }
                }
            }
        }
    }

    fn tc_report_ambiguous(
        self: &mut Self,
        fmod: ModuleId,
        fdecl: NodeId,
        gens: NodeList,
        bound: &mut Tys8,
        g: i32,
        ambig: u32,
        sp: tok::Span,
    ) {
        for k in 0..g {
            if (ambig & 1u32 << k as u32) != 0 {
                let gid9 = self.mod_ast_ref(fmod).list(gens)[k as usize];
                let _ = self.tc_slot_obligations(fmod, fdecl, gid9, bound[k as usize], gens, bound, g, true, sp);
            }
        }
    }

    // Check all interface and `where`-clause bounds attached to generic parameter `gid` (`g`-th slot)
    // of callee `(fmod, fdecl)` once `bound[g]` is concrete, emitting deferred `ProjOb` obligations
    // when checking inside a generic caller.
    fn tc_slot_obligations(
        self: &mut Self,
        fmod: ModuleId,
        fdecl: NodeId,
        gid: NodeId,
        self_ty: TypeId,
        gens: NodeList,
        bound: &mut Tys8,
        g: i32,
        last: bool,
        sp: tok::Span,
    ) bool {
        let mut bs = BoundArr8 {};
        let mut nb: i32 = 0;
        let gty = self.named_type_of(fmod, gid);
        self.add_bound_ifaces_full(fmod, self.mod_ast_ref(fmod).ext(gid).generic_param.bounds, gty, &mut bs, &mut nb);
        let wc = self.mod_ast_ref(fmod).ext(fdecl).function.where_clause;
        for w in 0..wc.len {
            let wid = self.mod_ast_ref(fmod).list(wc)[w as usize];
            let wp = self.mod_ast_ref(fmod).at_const(wid).as_data.where_predicate;
            if self.mod_ast_ref(fmod).resolution(wp.ty) == gid {
                self.add_bound_ifaces_full(fmod, wp.bounds, gty, &mut bs, &mut nb);
            }
        }
        let mut cp = Defs8 {};
        let mut ca = Tys8 {};
        let mut cn: i32 = 0;
        for k in 0..g {
            if bound[k as usize] != TYPE_NONE && bound[k as usize] != TYPE_ERROR {
                cp[cn as usize] = DefId { module: fmod, node: self.mod_ast_ref(fmod).list(gens)[k as usize] };
                ca[cn as usize] = bound[k as usize];
                cn += 1;
            }
        }
        let mut ambiguous = false;
        for b in 0..nb {
            let n = bs[b as usize].n as i32;
            if n == 0 {
                continue;
            }
            let iface = bs[b as usize].iface;
            let mut want = Tys8 {};
            for kk in 0..n {
                want[kk as usize] = self.subst_type(bs[b as usize].args[kk as usize], &cp[0], &ca[0], cn);
            }
            let mut known = Tys8 {};
            for kk in 0..n {
                let mut open = false;
                for k in 0..g {
                    open = open || bound[k as usize] == TYPE_NONE && self.tc_ty_names_param(
                        want[kk as usize],
                        fmod,
                        self.mod_ast_ref(fmod).list(gens)[k as usize],
                        0,
                    );
                }
                known[kk as usize] = pick(open, TYPE_NONE, want[kk as usize]);
            }
            let mut cands = Vector::<Tys8>::new();
            let mut open_cand = false;
            let sy = *self.type_at(self.strip(self_ty));
            if sy.kind == TypeKind::TYPE_GENERIC {
                let mut pb = BoundArr8 {};
                let pn = self.collect_param_bounds_full(sy.module, sy.as_data.decl, &mut pb);
                for q in 0..pn {
                    let mut ga = Tys8 {};
                    let gnum = self.tc_super_args(
                        pb[q as usize].iface,
                        pb[q as usize].args.as_slice()[0..pb[q as usize].n as usize],
                        self.strip(self_ty),
                        iface,
                        &mut ga,
                        0,
                    );
                    if gnum >= n {
                        cands.push(ga);
                    }
                }
                let _ = self.ext_begin(self.cur_module(), NODE_NONE);
                for i in 0..self.ext_blankets.len() {
                    let h = self.ext_blankets[i];
                    let itn = self.mod_ast_ref(h.m).ext(h.node).extend_def.interface_type;
                    let hr = self.mod_ast_ref(h.m).resolution_def(itn);
                    if hr.module != iface.module || hr.node != iface.node {
                        continue;
                    }
                    let mut ka = Tys8 {};
                    let kn = self.tc_ext_bind(h.m, h.node, self.strip(self_ty), &mut ka);
                    let mut ita = Tys8 {};
                    let cr = if kn >= 0 {
                        self.tc_conf_cand(h.m, h.node, itn, iface, &mut ka, kn, &known, n, &mut ita)
                    } else {
                        0
                    };
                    open_cand = open_cand || cr == 2;
                    if cr == 1 {
                        cands.push(ita);
                    }
                }
            } else {
                let mut tm: ModuleId = 0;
                let mut td = NODE_NONE;
                let mut tgp = Defs8 {};
                let mut sa = Tys8 {};
                let mut sn: i32 = 0;
                if sy.kind == TypeKind::TYPE_BUILTIN {
                    tm = self.pkg().core_module;
                    td = self.pkg().builtin_decl(sy.builtin());
                } else if !self.aggregate_of(self.strip(self_ty), &mut tm, &mut td, &mut tgp, &mut sa, &mut sn) {
                    td = NODE_NONE;
                }
                if td != NODE_NONE {
                    let mut c = self.ext_begin(tm, td);
                    for _ in 0..self.ext_bound() {
                        let e = self.ext_next(&mut c);
                        if e.node == NODE_NONE {
                            break;
                        }
                        let itn = self.mod_ast_ref(e.module).ext(e.node).extend_def.interface_type;
                        if itn == NODE_NONE || self.mod_ast_ref(e.module).at_const(itn).kind != NodeKind::NODE_TYPE_PATH {
                            continue;
                        }
                        let tr = self.mod_ast_ref(e.module).resolution_def(itn);
                        if tr.module != iface.module || tr.node != iface.node {
                            continue;
                        }
                        let mut ega = Tys8 {};
                        let egn = self.tc_ext_args_for(e.module, e.node, self.strip(self_ty), &sa, sn, &mut ega);
                        let mut ita = Tys8 {};
                        let cr = if egn >= 0 {
                            self.tc_conf_cand(e.module, e.node, itn, iface, &mut ega, egn, &known, n, &mut ita)
                        } else {
                            0
                        };
                        open_cand = open_cand || cr == 2;
                        if cr == 1 {
                            cands.push(ita);
                        }
                    }
                }
            }
            if open_cand {
                continue;
            }
            let mut fit = Tys8 {};
            let mut nfit: u32 = 0;
            let mut differ = -1;
            for ci in 0..cands.len() {
                let ita = *cands.at(ci);
                let mut ok = true;
                for kk in 0..n {
                    ok = ok && self.tc_bound_arg_fits(want[kk as usize], ita[kk as usize], fmod, gens, bound, g, 0);
                }
                if !ok {
                    continue;
                }
                if nfit == 0 {
                    fit = ita;
                } else {
                    for kk in 0..n {
                        if differ < 0 && fit[kk as usize] != ita[kk as usize] {
                            differ = kk;
                        }
                    }
                }
                nfit += 1;
            }
            if nfit == 0 {
                continue;
            }
            if differ >= 0 {
                ambiguous = true;
                if last {
                    self.tc_err_ambiguous_conf(fmod, gens, bound, g, want[differ as usize], self_ty, iface, sp);
                }
                continue;
            }
            for kk in 0..n {
                self.tc_infer_ev(bs[b as usize].args[kk as usize], fit[kk as usize], false);
            }
        }
        return ambiguous;
    }

    fn tc_conf_cand(
        self: &mut Self,
        m: ModuleId,
        ext: NodeId,
        itn: NodeId,
        iface: DefId,
        ea: &mut Tys8,
        g: i32,
        known: &Tys8,
        n: i32,
        out: &mut Tys8,
    ) i32 {
        if self.tc_path_args(m, itn, iface, out) as i32 < n {
            return 0;
        }
        let mut open = false;
        for k in 0..g {
            open = open || ea[k as usize] == TYPE_NONE;
        }
        if open {
            self.tc_solve_open(m, ext, ea, g, out.as_slice()[0..n as usize], known.as_slice()[0..n as usize]);
        }
        let gids = self.mod_ast_ref(m).ext(ext).extend_def.generics;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        for k in 0..g {
            let gid = self.mod_ast_ref(m).list(gids)[k as usize];
            if ea[k as usize] != TYPE_NONE && ea[k as usize] != TYPE_ERROR {
                gp[gn as usize] = DefId { module: m, node: gid };
                ga[gn as usize] = ea[k as usize];
                gn += 1;
                continue;
            }
            for kk in 0..n {
                if self.tc_ty_names_param(out[kk as usize], m, gid, 0) {
                    return pick(known[kk as usize] == TYPE_NONE, 2, 0);
                }
            }
        }
        for kk in 0..n {
            out[kk as usize] = self.subst_type(out[kk as usize], &gp[0], &ga[0], gn);
        }
        return 1;
    }

    fn tc_bound_arg_fits(
        self: &Self,
        w: TypeId,
        c: TypeId,
        fmod: ModuleId,
        gens: NodeList,
        bound: &Tys8,
        g: i32,
        depth: i32,
    ) bool {
        if w == c {
            return true;
        }
        if depth > 16 || w == TYPE_NONE || c == TYPE_NONE {
            return false;
        }
        let wy = *self.type_at(w);
        if wy.kind == TypeKind::TYPE_GENERIC && wy.module == fmod {
            let fa = self.mod_ast_ref(fmod);
            for k in 0..g {
                if fa.list(gens)[k as usize] == wy.as_data.decl {
                    return bound[k as usize] == TYPE_NONE;
                }
            }
        }
        let cy = *self.type_at(c);
        if wy.kind != cy.kind || wy.qualifier != cy.qualifier {
            return false;
        }
        if wy.kind == TypeKind::TYPE_POINTER || wy.kind == TypeKind::TYPE_REFERENCE || wy.kind == TypeKind::TYPE_SLICE {
            return self.tc_bound_arg_fits(wy.as_data.elem, cy.as_data.elem, fmod, gens, bound, g, depth + 1);
        }
        if wy.rec() != NO_REC {
            if wy.fn_inst() && wy.as_data.fnp.decl != cy.as_data.fnp.decl {
                return false;
            }
            let wi = *self.ast_ref().instance(wy.rec());
            let ci = *self.ast_ref().instance(cy.rec());
            if wi.module != ci.module || wi.decl != ci.decl || wi.n != ci.n || wi.lts != ci.lts {
                return false;
            }
            for i in 0..wi.n {
                if !self.tc_bound_arg_fits(wi.args[i as usize], ci.args[i as usize], fmod, gens, bound, g, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        return false;
    }

    pub(module) fn tc_ty_names_param(self: &Self, t: TypeId, m: ModuleId, gid: NodeId, depth: i32) bool {
        if t == TYPE_NONE || depth > 16 || self.ast_ref().type_concrete(t) {
            return false;
        }
        let y = *self.type_at(t);
        if y.kind == TypeKind::TYPE_GENERIC {
            return y.module == m && y.as_data.decl == gid;
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let l = self.ast_ref().const_lin_at(y.as_data.inst);
            for i in 0..l.n {
                if !l.c[i as usize].is_zero() && l.p[i as usize].module == m && l.p[i as usize].node == gid {
                    return true;
                }
            }
            return false;
        }
        if y.arr_like() {
            let el = y.kind != TypeKind::TYPE_MASK && self.tc_ty_names_param(y.as_data.arr.elem, m, gid, depth + 1);
            return el || (y.is_vec() || y.arr_sym()) && self.tc_ty_names_param(y.as_data.arr.len, m, gid, depth + 1);
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
            return self.tc_ty_names_param(y.as_data.elem, m, gid, depth + 1);
        }
        if y.rec() != NO_REC {
            let it = *self.ast_ref().instance(y.rec());
            for i in 0..it.n {
                if self.tc_ty_names_param(it.args[i as usize], m, gid, depth + 1) {
                    return true;
                }
            }
        }
        return false;
    }

    fn tc_err_ambiguous_conf(
        self: &mut Self,
        fmod: ModuleId,
        gens: NodeList,
        bound: &mut Tys8,
        g: i32,
        w: TypeId,
        self_ty: TypeId,
        iface: DefId,
        sp: tok::Span,
    ) {
        for k in 0..g {
            let gid = self.mod_ast_ref(fmod).list(gens)[k as usize];
            if bound[k as usize] != TYPE_NONE || !self.tc_ty_names_param(w, fmod, gid, 0) {
                continue;
            }
            let nsp = self.mod_ast_ref(fmod).at_const(self.mod_ast_ref(fmod).ext_name(gid)).as_data.name.text;
            let tb = self.type_str(self_ty);
            let isp = self.mod_ast_ref(iface.module).at_const(self.mod_ast_ref(iface.module).ext_name(iface.node)).as_data.name.text;
            self.errors.emit_span(
                dc::CANNOT_INFER_CONFORMS_SEVERAL_ARGUMENTS,
                sp,
                format(
                    "cannot infer '{}': '{}' conforms to '{}' with several arguments",
                    diag::span_str(self.mod_src(fmod), nsp.start, nsp.end),
                    tb.as_str(),
                    diag::span_str(self.mod_src(iface.module), isp.start, isp.end),
                ),
            );
            self.note_conformances(self_ty, iface);
            self.errors.note(
                format("give '{}' an explicit argument", diag::span_str(self.mod_src(fmod), nsp.start, nsp.end)),
            );
            bound[k as usize] = TYPE_ERROR;
            return;
        }
    }

    fn tc_defer_inst_asserts(self: &mut Self, fmod: ModuleId, fdecl: NodeId, gens: NodeList, ga: *const TypeId, gn: i32) {
        if self.cir() == null || gn == 0 || gn > 8 {
            return;
        }
        let mut has = false;
        for i in 0..self.mod_ast_ref(fmod).assert_fns.len() {
            has = has || self.mod_ast_ref(fmod).assert_fns[i] == fdecl;
        }
        if !has {
            return;
        }
        let mut r = iri::InstAssert { f: DefId { module: fmod, node: fdecl }, np: gn as u8 };
        for k in 0..gn {
            let t = unsafe ga[k as usize];
            if untyped(t) || !self.ast_ref().type_concrete(t) {
                return;
            }
            r.prm[k as usize] = self.mod_ast_ref(fmod).list(gens)[k as usize];
            r.ams[k as usize] = self.cur_module();
            r.ats[k as usize] = t;
        }
        self.cir_mut().defer_inst_assert(r);
    }

    @cold
    pub(module) fn err_unresolved_generic(self: &mut Self, sp: tok::Span, gmod: ModuleId, gid: NodeId) {
        let nsp = self.mod_ast_ref(gmod).at_const(self.mod_ast_ref(gmod).ext_name(gid)).as_data.name.text;
        self.errors.emit_span(
            dc::CANNOT_INFER_GENERIC_ARGUMENT_CALL_ADD,
            sp,
            format(
                "cannot infer the generic argument '{}' for this call; add an explicit argument",
                diag::span_str(self.mod_src(gmod), nsp.start, nsp.end),
            ),
        );
    }

    pub(module) fn fn_compatible_subst(
        self: &mut Self,
        exid: TypeId,
        acid: TypeId,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        rp: *const DefId,
        ra: *const TypeId,
        rn: i32,
    ) bool {
        if exid != acid && self.fn_owns(acid) {
            let exy = *self.type_at(exid);
            if !exy.fn_sig() || (exy.qualifier & FN_MOVE) == 0 {
                return false;
            }
        }
        let es = self.fn_sig(exid);
        let as2 = self.fn_sig(acid);
        if es.np != as2.np {
            return false;
        }
        let er2 = self.subst_type(self.subst_type(es.ret, rp, ra, rn), gp, ga, gn);
        if !self.ret_eq(er2, as2.ret) && !self.tc_same_shape(er2, as2.ret) {
            return false;
        }
        for i in 0..es.np {
            let ep2 = self.subst_type(self.subst_type(self.fn_param(&es, i), rp, ra, rn), gp, ga, gn);
            if !self.tc_same_shape(ep2, self.fn_param(&as2, i)) {
                return false;
            }
        }
        return self.tc_lt_value_fits(self.subst_type(self.subst_type(exid, rp, ra, rn), gp, ga, gn), acid);
    }

    pub(module) fn check_call(self: &mut Self, id: NodeId, want: TypeId) TypeId {
        let callee = self.ast_ref().at_const(id).as_data.call.callee;
        if self.ast_ref().at_const(callee).kind == NodeKind::NODE_IDENTIFIER && self.tc_bare_name(callee, want) {
            return TYPE_ERROR;
        }
        let fm = self.lt_env.len();
        let lem = self.tc_lemma_callee(id) as u32;
        let ok = lem & (!self.tc_in_ghost_fn()) as u32;
        self.ghost += lem;
        self.old_ok += ok;
        let r = self.check_call_i(id, want);
        self.old_ok -= ok;
        self.ghost -= lem;
        self.lt_env.truncate(fm);
        self.tc_ghost_call(id);
        return r;
    }

    pub(module) fn tc_not_checkable(self: &mut Self, sp: tok::Span, what: str) {
        self.errors.emit_span(
            dc::GHOST_NOT_CHECKABLE,
            sp,
            format("this contract {}: '-fcontract-checks' cannot check it at run time", what),
        );
        self.errors.note(format("state it as a 'const fn' over the fixed integer types, or build without the flag"));
    }

    pub(module) fn tc_has_eq(self: &mut Self, t: TypeId) bool {
        let y = *self.type_at(t);
        if y.kind == TypeKind::TYPE_GENERIC {
            return self.tc_param_bound_provides(y.module, y.as_data.decl, "eq");
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        if !self.aggregate_decl(t, &mut om, &mut od) {
            return false;
        }
        let md = self.find_method_cstr(om, od, "eq");
        if md.node != NODE_NONE {
            return self.method_extend_bounds_hold(t, md);
        }
        let dm = self.find_default_method_cstr(om, od, "eq");
        if dm.node == NODE_NONE || !self.method_extend_bounds_hold(t, dm) {
            return false;
        }
        let ic = self.mod_ast_ref(dm.module).container_of(dm.node);
        return ic == NODE_NONE || self.type_satisfies(t, DefId { module: dm.module, node: ic }, 0);
    }

    // Entry point for typechecking a call expression `id` with optional expected return type `want`.
    // Resolves compiler-intrinsic reflection/annotation/SoA calls, method/path/value callees,
    // auto-deref callable objects (`Fn`/`FnMut`), `unsafe` / `@target_feature` call-site gates,
    // and delegates argument/generic checking to `check_call_finish`.
    fn check_call_i(self: &mut Self, id: NodeId, want: TypeId) TypeId {
        let callee_id = self.ast_ref().at_const(id).as_data.call.callee;
        let pck = self.ast_ref().at_const(callee_id).kind;
        // Fast-path reflection intrinsics (`has_meta`, `meta`, `annotated_types`/`annotated_fns`, etc.).
        let cmem = if pck == NodeKind::NODE_MEMBER {
            self.ast_ref().at_const(callee_id).as_data.member.member
        } else {
            NODE_NONE
        };
        let mut callee = TYPE_NONE;
        let intr_ok = pck == NodeKind::NODE_MEMBER && self.ast_ref().at_const(callee_id).as_data.member.targs.len == 0;
        if intr_ok && !self.ast_ref().at_const(callee_id).as_member().path {
            let mobj = self.ast_ref().at_const(callee_id).as_data.member.object;
            if self.ast_ref().at_const(mobj).kind == NodeKind::NODE_IDENTIFIER {
                let blid = self.ast_ref().resolution(mobj);
                if blid != NODE_NONE && self.ast_ref().at_const(blid).kind == NodeKind::NODE_INLINE_FOR && self.ast_ref().type_of(
                    blid,
                ) != TYPE_NONE && self.type_at(self.ast_ref().type_of(blid)).kind == TypeKind::TYPE_FIELD_PROJECTION {
                    let mnm = self.name_span(cmem);
                    let is_has = span_is(self.source, mnm, "has_meta");
                    let is_b = span_is(self.source, mnm, "meta_bool");
                    let is_i = span_is(self.source, mnm, "meta_int");
                    let is_s = span_is(self.source, mnm, "meta_str");
                    if is_has || is_b || is_i || is_s {
                        if !self.tc_check_binder_capture(id, blid) {
                            return TYPE_NONE;
                        }
                        let margs = self.ast_ref().at_const(id).as_data.call.args;
                        let mut lit_ok = margs.len == 1;
                        if lit_ok {
                            let a0 = self.ast_ref().at_const(self.ast_ref().list(margs)[0]);
                            lit_ok = a0.kind == NodeKind::NODE_LITERAL && a0.as_literal().token_type == TokenType::StringLiteral;
                        }
                        if !lit_ok {
                            let sp4 = self.ast_ref().at_const(id).span;
                            self.errors.emit_span(
                                dc::BINDER_METADATA_READ_TAKES_EXACTLY_ONE,
                                sp4,
                                format("a binder metadata read takes exactly one string literal key"),
                            );
                            return TYPE_NONE;
                        }
                        let kt = self.prelude_str_type();
                        let a0 = self.ast_ref().list(margs)[0];
                        self.ast_mut().set_type(a0, kt);
                        if is_i {
                            let rt4 = Ast::builtin(BuiltinType::BT_I64);
                            self.ast_mut().set_type(id, rt4);
                            return rt4;
                        }
                        if is_s {
                            let rt5 = self.prelude_str_type();
                            self.ast_mut().set_type(id, rt5);
                            return rt5;
                        }
                        let rt6 = Ast::builtin(BuiltinType::BT_BOOL);
                        self.ast_mut().set_type(id, rt6);
                        return rt6;
                    }
                }
            }
        }
        if pck == NodeKind::NODE_MEMBER && !self.ast_ref().at_const(callee_id).as_member().path && self.ast_ref().at_const(
            callee_id,
        ).as_data.member.targs.len == 1 {
            let mobj = self.ast_ref().at_const(callee_id).as_data.member.object;
            if self.ast_ref().at_const(mobj).kind == NodeKind::NODE_IDENTIFIER {
                let blid = self.ast_ref().resolution(mobj);
                if blid != NODE_NONE && self.ast_ref().at_const(blid).kind == NodeKind::NODE_INLINE_FOR && self.ast_ref().type_of(
                    blid,
                ) != TYPE_NONE && self.type_at(self.ast_ref().type_of(blid)).kind == TypeKind::TYPE_FIELD_PROJECTION {
                    let mnm = self.name_span(cmem);
                    let is_ha = span_is(self.source, mnm, "has_attr");
                    let is_at = span_is(self.source, mnm, "attr");
                    let is_ats = span_is(self.source, mnm, "attrs");
                    if is_ha || is_at || is_ats {
                        if !self.tc_check_binder_capture(id, blid) {
                            return TYPE_NONE;
                        }
                        let sp4 = self.ast_ref().at_const(id).span;
                        if self.ast_ref().at_const(id).as_data.call.args.len != 0 {
                            self.errors.emit_span(
                                dc::TAKES_EXACTLY_ONE_TYPE_ARGUMENT,
                                sp4,
                                format("a binder custom attribute query takes one type argument and no value arguments"),
                            );
                            return TYPE_NONE;
                        }
                        let mt0 = self.ast_ref().list(self.ast_ref().at_const(callee_id).as_data.member.targs)[0];
                        let at = self.resolve_type(mt0);
                        if !self.tc_check_attr_type_arg(at, self.ast_ref().at_const(mt0).span) {
                            return TYPE_NONE;
                        }
                        {
                            let a1 = [at];
                            self.ast_mut().set_type_args(id, a1[0..1]);
                        }
                        let rt_out = if is_ha {
                            Ast::builtin(BuiltinType::BT_BOOL)
                        } else if is_at {
                            self.tc_option_type(at)
                        } else {
                            self.prelude_slice_type(at, false)
                        };
                        self.ast_mut().set_type(id, rt_out);
                        return rt_out;
                    }
                }
            }
        }
        if intr_ok && !self.ast_ref().at_const(callee_id).as_member().path && self.ast_ref().at_const(id).as_data.call.args.len == 0 {
            let mem = cmem;
            if span_is(self.mod_src(self.cur_module()), self.ast_ref().at_const(mem).as_data.name.text, "free") {
                let obj = self.ast_ref().at_const(callee_id).as_data.member.object;
                let rt = self.check_expr(obj);
                let fname = self.name_span(mem);
                let mut resolvable = false;
                if rt != TYPE_NONE {
                    let rty = *self.type_at(self.strip(rt));
                    if rty.kind == TypeKind::TYPE_STRUCT || rty.kind == TypeKind::TYPE_INSTANCE {
                        let mut om: ModuleId = 0;
                        let mut od = NODE_NONE;
                        if self.aggregate_decl(self.strip(rt), &mut om, &mut od) {
                            let fmd = self.find_method_cstr(om, od, "free");
                            resolvable = fmd.node != NODE_NONE && self.tc_free_covers(self.strip(rt), fmd);
                        }
                    } else if rty.kind == TypeKind::TYPE_GENERIC {
                        let mut iface = DefId { module: 0, node: NODE_NONE };
                        resolvable = self.find_bound_method(rty.module, rty.as_data.decl, fname, &mut iface).node != NODE_NONE;
                    } else if rty.kind == TypeKind::TYPE_DYN && rty.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8 {
                        return Ast::builtin(BuiltinType::BT_VOID);
                    }
                }
                if !resolvable {
                    return Ast::builtin(BuiltinType::BT_VOID);
                }
            }
        }
        {
            let mut rbare = false;
            let mut rkind: u8 = 0;
            let mut r_has_targs = false;
            let mut r_targs = NodeList { start: 0, len: 0 };
            if pck == NodeKind::NODE_GENERIC_SPECIALIZATION {
                let spx = self.ast_ref().at_const(callee_id).as_data.specialization;
                rkind = self.tc_reflect_callee(self.ast, spx.expression, &mut rbare);
                r_has_targs = true;
                r_targs = spx.types;
            } else if pck == NodeKind::NODE_MEMBER && self.ast_ref().at_const(callee_id).as_member().path {
                rkind = self.tc_reflect_callee(self.ast, callee_id, &mut rbare);
            }
            if rkind != 0 && !rbare {
                let sp2 = self.ast_ref().at_const(id).span;
                let args2 = self.ast_ref().at_const(id).as_data.call.args;
                if rkind >= 3 && rkind <= 6 {
                    self.errors.emit_span(
                        dc::FIELDS_V_VARIANTS_E_ONLY_VALID,
                        sp2,
                        if rkind == 6 {
                            format(
                                "Reflect::fields_of::<T>() is only valid as the iterable of a struct or struct-literal 'inline for'",
                            )
                        } else {
                            format(
                                "Reflect::fields(&v)/Reflect::variants(&e) are only valid as the iterable of an 'inline for'",
                            )
                        },
                    );
                    return TYPE_NONE;
                }
                if rkind == 7 {
                    if !r_has_targs || r_targs.len != 1 || args2.len != 0 {
                        self.errors.emit_span(
                            dc::TAKES_EXACTLY_ONE_TYPE_ARGUMENT,
                            sp2,
                            format("Reflect::type_id takes exactly one type argument and no values"),
                        );
                        return TYPE_NONE;
                    }
                    let tt = self.resolve_type(self.ast_ref().list(r_targs)[0]);
                    if untyped(tt) {
                        return TYPE_NONE;
                    }
                    {
                        let a1 = [tt];
                        self.ast_mut().set_type_args(id, a1[0..1]);
                    }
                    let rt_id = Ast::builtin(BuiltinType::BT_U64);
                    self.ast_mut().set_type(id, rt_id);
                    return rt_id;
                }
                if rkind >= 8 && rkind <= 10 {
                    if !r_has_targs || r_targs.len != 2 || args2.len != 0 {
                        let rn = pick(rkind == 8, "has_attr", pick(rkind == 9, "attr", "attrs"));
                        self.errors.emit_span(
                            dc::TAKES_EXACTLY_ONE_TYPE_ARGUMENT,
                            sp2,
                            format("Reflect::{} takes two type arguments '<Target, Attr>' and no values", rn),
                        );
                        return TYPE_NONE;
                    }
                    let tt = self.resolve_type(self.ast_ref().list(r_targs)[0]);
                    let at_node = self.ast_ref().list(r_targs)[1];
                    let at = self.resolve_type(at_node);
                    if untyped(tt) || !self.tc_check_attr_type_arg(at, self.ast_ref().at_const(at_node).span) {
                        return TYPE_NONE;
                    }
                    {
                        let a2 = [tt, at];
                        self.ast_mut().set_type_args(id, a2[0..2]);
                    }
                    let rt_out = if rkind == 8 {
                        Ast::builtin(BuiltinType::BT_BOOL)
                    } else if rkind == 9 {
                        self.tc_option_type(at)
                    } else {
                        self.prelude_slice_type(at, false)
                    };
                    self.ast_mut().set_type(id, rt_out);
                    return rt_out;
                }
                if rkind >= 11 && rkind <= 13 {
                    if !r_has_targs || r_targs.len != 1 || args2.len != 1 {
                        let rn = pick(rkind == 11, "fn_has_attr", pick(rkind == 12, "fn_attr", "fn_attrs"));
                        self.errors.emit_span(
                            dc::TAKES_EXACTLY_ONE_TYPE_ARGUMENT,
                            sp2,
                            format("Reflect::{} takes one type argument '<Attr>' and one function argument", rn),
                        );
                        return TYPE_NONE;
                    }
                    let at_node = self.ast_ref().list(r_targs)[0];
                    let at = self.resolve_type(at_node);
                    if !self.tc_check_attr_type_arg(at, self.ast_ref().at_const(at_node).span) {
                        return TYPE_NONE;
                    }
                    let fn_arg = self.ast_ref().list(args2)[0];
                    let _ = self.check_expr(fn_arg);
                    let fdef = self.ast_ref().resolution_def(fn_arg);
                    let mut fn_ok = fdef.node != NODE_NONE && self.mod_ast_ref(fdef.module).at_const(fdef.node).kind == NodeKind::NODE_FUNCTION;
                    if !fn_ok && self.ast_ref().at_const(fn_arg).kind == NodeKind::NODE_MEMBER && self.ast_ref().at_const(
                        fn_arg,
                    ).as_member().path {
                        let md = self.ast_ref().resolution_def(self.ast_ref().at_const(fn_arg).as_data.member.member);
                        fn_ok = md.node != NODE_NONE && self.mod_ast_ref(md.module).at_const(md.node).kind == NodeKind::NODE_FUNCTION;
                    }
                    if !fn_ok {
                        self.errors.emit_span(
                            dc::SYNTAX_ERROR,
                            self.ast_ref().at_const(fn_arg).span,
                            format("Reflect::fn_* argument must name a function declaration"),
                        );
                        return TYPE_NONE;
                    }
                    {
                        let a1 = [at];
                        self.ast_mut().set_type_args(id, a1[0..1]);
                    }
                    let rt_out = if rkind == 11 {
                        Ast::builtin(BuiltinType::BT_BOOL)
                    } else if rkind == 12 {
                        self.tc_option_type(at)
                    } else {
                        self.prelude_slice_type(at, false)
                    };
                    self.ast_mut().set_type(id, rt_out);
                    return rt_out;
                }
                if rkind == 14 {
                    if !r_has_targs || r_targs.len != 1 || args2.len != 0 {
                        self.errors.emit_span(
                            dc::TAKES_EXACTLY_ONE_TYPE_ARGUMENT,
                            sp2,
                            format("Reflect::annotated takes one type argument '<Attr>' and no values"),
                        );
                        return TYPE_NONE;
                    }
                    let at_node = self.ast_ref().list(r_targs)[0];
                    let at = self.resolve_type(at_node);
                    if !self.tc_check_attr_type_arg(at, self.ast_ref().at_const(at_node).span) {
                        return TYPE_NONE;
                    }
                    if self.ph_annotated_item.node == NODE_NONE {
                        self.errors.emit_span(
                            dc::TYPE_INFO_REQUIRES_STD_PRELUDE,
                            sp2,
                            format("Reflect::annotated requires the std prelude"),
                        );
                        return TYPE_NONE;
                    }
                    {
                        let a1 = [at];
                        self.ast_mut().set_type_args(id, a1[0..1]);
                    }
                    self.ast_mut().annotated_queries.push(
                        AnnQuery { node: id, attr_ty: at, fn_ty: TYPE_NONE, is_fns: false },
                    );
                    let aim = self.ph_annotated_item.mid;
                    let ain = self.ph_annotated_item.node;
                    let item_ty = {
                        let a1 = [at];
                        self.ast_mut().intern_instance(aim, ain, a1[0..1])
                    };
                    let rt_out = self.prelude_slice_type(item_ty, false);
                    self.ast_mut().set_type(id, rt_out);
                    return rt_out;
                }
                if rkind == 15 {
                    if !r_has_targs || r_targs.len != 2 || args2.len != 0 {
                        self.errors.emit_span(
                            dc::TAKES_EXACTLY_ONE_TYPE_ARGUMENT,
                            sp2,
                            format("Reflect::annotated_fns takes two type arguments '<Attr, Fn>' and no values"),
                        );
                        return TYPE_NONE;
                    }
                    let at_node = self.ast_ref().list(r_targs)[0];
                    let ft_node = self.ast_ref().list(r_targs)[1];
                    let at = self.resolve_type(at_node);
                    let ft = self.resolve_type(ft_node);
                    if !self.tc_check_attr_type_arg(at, self.ast_ref().at_const(at_node).span) {
                        return TYPE_NONE;
                    }
                    if untyped(ft) {
                        return TYPE_NONE;
                    }
                    let fty = *self.type_at(ft);
                    if fty.kind != TypeKind::TYPE_GENERIC && (fty.kind != TypeKind::TYPE_FUNCTION || !fty.fn_sig()) {
                        let fts = self.type_str(ft);
                        self.errors.emit_span(
                            dc::SYNTAX_ERROR,
                            self.ast_ref().at_const(ft_node).span,
                            format(
                                "Reflect::annotated_fns second type argument must be a function pointer type, got '{}'",
                                fts.as_str(),
                            ),
                        );
                        return TYPE_NONE;
                    }
                    if self.ph_annotated_fn.node == NODE_NONE {
                        self.errors.emit_span(
                            dc::TYPE_INFO_REQUIRES_STD_PRELUDE,
                            sp2,
                            format("Reflect::annotated_fns requires the std prelude"),
                        );
                        return TYPE_NONE;
                    }
                    {
                        let a2 = [at, ft];
                        self.ast_mut().set_type_args(id, a2[0..2]);
                    }
                    self.ast_mut().annotated_queries.push(AnnQuery { node: id, attr_ty: at, fn_ty: ft, is_fns: true });
                    let afm = self.ph_annotated_fn.mid;
                    let afn = self.ph_annotated_fn.node;
                    let fn_item_ty = {
                        let a2 = [at, ft];
                        self.ast_mut().intern_instance(afm, afn, a2[0..2])
                    };
                    let rt_out = self.prelude_slice_type(fn_item_ty, false);
                    self.ast_mut().set_type(id, rt_out);
                    return rt_out;
                }
                if !r_has_targs || r_targs.len != 1 || args2.len != 0 {
                    let rn = if rkind == 1 {
                        "type_info"
                    } else {
                        "zeroed"
                    };
                    self.errors.emit_span(
                        dc::TAKES_EXACTLY_ONE_TYPE_ARGUMENT,
                        sp2,
                        format("Reflect::{} takes exactly one type argument and no values", rn),
                    );
                    return TYPE_NONE;
                }
                if rkind == 2 {
                    return self.tc_check_zeroed_call(id, self.ast_ref().list(r_targs)[0], sp2, "Reflect::zeroed");
                }
                if rkind == 1 {
                    return self.tc_check_type_info_call(id, self.ast_ref().list(r_targs)[0], sp2, "Reflect::type_info");
                }
            }
        }
        let mut pre: u8 = 0;
        // Resolve callee expression type (path call, receiver method call, bare identifier, or turbofish).
        if pck == NodeKind::NODE_MEMBER && self.ast_ref().at_const(callee_id).as_member().path {
            self.icx.call_args = self.ast_ref().at_const(id).as_data.call.args;
            self.icx.call_targs = NodeList { start: 0, len: 0 };
            self.icx.args_pre = 0;
            self.icx.callee_node = callee_id;
            callee = self.check_expr_w(callee_id, want);
            self.icx.callee_node = NODE_NONE;
            pre = self.icx.args_pre;
            self.icx.args_pre = 0;
            self.icx.call_args = NodeList { start: 0, len: 0 };
            let vd = self.ast_ref().resolution_def(cmem);
            if vd.node != NODE_NONE && self.mod_ast_ref(vd.module).at_const(vd.node).kind == NodeKind::NODE_VARIANT {
                return self.check_variant_call(id, vd.module, vd.node, callee);
            }
        } else if pck == NodeKind::NODE_MEMBER {
            let mtargs = self.ast_ref().at_const(callee_id).as_data.member.targs;
            self.tc_check_targs(DefId { module: 0, node: NODE_NONE }, mtargs);
            self.icx.call_args = self.ast_ref().at_const(id).as_data.call.args;
            self.icx.call_targs = mtargs;
            self.icx.args_pre = 0;
            let ew = self.errors.errors.len();
            callee = self.check_member(callee_id, true, want);
            if self.ghost == 0 && self.tc_lemma_callee(id) {
                self.tc_drop_ghost_errors(ew, self.ast_ref().at_const(callee_id).span);
            }
            pre = self.icx.args_pre;
            self.icx.args_pre = 0;
            self.icx.call_args = NodeList { start: 0, len: 0 };
            self.icx.call_targs = NodeList { start: 0, len: 0 };
            let fd = self.ast_ref().resolution_def(cmem);
            if fd.node != NODE_NONE && (fd.module == self.cur_module() || fd.module as usize < self.pkg_count()) && self.mod_ast_ref(
                fd.module,
            ).at_const(fd.node).kind == NodeKind::NODE_FIELD {
                self.ast_mut().set_type(callee_id, callee);
                if mtargs.len != 0 && !untyped(callee) {
                    self.err_field_targs(cmem, mtargs);
                    return TYPE_ERROR;
                }
            }
        } else {
            self.icx.call_args = self.ast_ref().at_const(id).as_data.call.args;
            self.icx.call_targs = if pck == NodeKind::NODE_GENERIC_SPECIALIZATION {
                self.ast_ref().at_const(callee_id).as_data.specialization.types
            } else {
                NodeList { start: 0, len: 0 }
            };
            self.icx.args_pre = 0;
            self.icx.callee_node = callee_id;
            callee = self.check_expr(callee_id);
            self.icx.callee_node = NODE_NONE;
            pre = self.icx.args_pre;
            self.icx.args_pre = 0;
            self.icx.call_args = NodeList { start: 0, len: 0 };
            self.icx.call_targs = NodeList { start: 0, len: 0 };
        }
        if pck == NodeKind::NODE_MEMBER && self.gen_method_hit_node != NODE_NONE && self.gen_method_hit_node == cmem {
            let gi_hit = self.gen_method_hit_info;
            let idx_hit = self.gen_method_hit_idx;
            self.gen_method_hit_node = NODE_NONE;
            self.gen_method_hit_info = -1;
            self.gen_method_hit_idx = -1;
            return self.tc_check_gen_method_call(
                id,
                callee_id,
                cmem,
                gi_hit,
                idx_hit,
                self.ast_ref().at_const(id).as_data.call.args,
            );
        }
        if pck == NodeKind::NODE_MEMBER {
            let md = self.ast_ref().resolution_def(cmem);
            let addressable = md.module == self.cur_module() || md.module as usize < self.pkg_count();
            if md.node != NODE_NONE && addressable && self.mod_ast_ref(md.module).at_const(md.node).kind == NodeKind::NODE_FUNCTION {
                self.tc_check_test_ref(md, self.ast_ref().at_const(id).span);
            }
        }
        if pck == NodeKind::NODE_IDENTIFIER && self.ast_ref().resolution_def(callee_id).node == NODE_NONE && self.ast_ref().resolution(
            callee_id,
        ) == NODE_NONE {
            let fsp_txt = self.ast_ref().at_const(callee_id).as_data.name.text;
            let fnm = if span_is(self.source, fsp_txt, "fields") {
                "fields"
            } else if span_is(self.source, fsp_txt, "variants") {
                "variants"
            } else if span_is(self.source, fsp_txt, "payloads") {
                "payloads"
            } else {
                ""
            };
            if fnm.len() != 0 {
                let fsp2 = self.ast_ref().at_const(id).span;
                if self.tc_check_reflect_bare(fnm, fsp2) {
                    self.errors.emit_span(
                        dc::FIELDS_V_VARIANTS_E_ONLY_VALID,
                        fsp2,
                        format("fields(&v)/variants(&e) are only valid as the iterable of an 'inline for'"),
                    );
                }
                return TYPE_NONE;
            }
        }
        if pck == NodeKind::NODE_IDENTIFIER {
            let ad = self.ast_ref().resolution_def(callee_id);
            if ad.node != NODE_NONE && ad.module as usize < self.pkg_count() && self.pkg().modules[ad.module as usize].prelude && self.mod_ast_ref(
                ad.module,
            ).at_const(ad.node).kind == NodeKind::NODE_FUNCTION {
                let anm = self.mod_ast_ref(ad.module).at_const(self.mod_ast_ref(ad.module).ext_name(ad.node)).as_data.name.text;
                let mut akind: i32 = 0;
                if span_is(self.mod_src(ad.module), anm, "assert") {
                    akind = 1;
                } else if span_is(self.mod_src(ad.module), anm, "assert_eq") {
                    akind = 2;
                } else if span_is(self.mod_src(ad.module), anm, "assert_ne") {
                    akind = 3;
                } else if span_is(self.mod_src(ad.module), anm, "assert_no_alloc") {
                    akind = 4;
                } else if span_is(self.mod_src(ad.module), anm, "assert_allocs") {
                    akind = 5;
                }
                if akind != 0 {
                    return self.tc_check_assert(id, akind, want);
                }
                if span_is(self.mod_src(ad.module), anm, "format") {
                    return self.tc_check_format_p(id, 0);
                }
                let mut pkind: u32 = 0;
                if span_is(self.mod_src(ad.module), anm, "print") {
                    pkind = 1;
                } else if span_is(self.mod_src(ad.module), anm, "println") {
                    pkind = 2;
                } else if span_is(self.mod_src(ad.module), anm, "eprint") {
                    pkind = 3;
                } else if span_is(self.mod_src(ad.module), anm, "eprintln") {
                    pkind = 4;
                }
                if pkind != 0 {
                    return self.tc_check_format_p(id, pkind);
                }
            }
        }
        if pck == NodeKind::NODE_GENERIC_SPECIALIZATION {
            let spx = self.ast_ref().at_const(callee_id).as_data.specialization;
            let tp_args = spx.types;
            let ex = self.ast_ref().at_const(spx.expression);
            let mut intr = "";
            if ex.kind == NodeKind::NODE_IDENTIFIER && self.ast_ref().resolution_def(spx.expression).node == NODE_NONE {
                intr = self.source.slice(ex.as_data.name.text.start as usize, ex.as_data.name.text.end as usize);
            }
            let sp2 = self.ast_ref().at_const(id).span;
            let args2 = self.ast_ref().at_const(id).as_data.call.args;
            let nvals: u32 = if intr == "dyn_cast" {
                1
            } else {
                0
            };
            if (intr == "dyn_cast" || intr == "zeroed" || intr == "type_info" || intr == "dangling") && (tp_args.len != 1 || args2.len != nvals) {
                let what = pick(nvals == 1, "one value", "no values");
                self.errors.emit_span(
                    dc::TAKES_EXACTLY_ONE_TYPE_ARGUMENT,
                    sp2,
                    format("{} takes exactly one type argument and {}", intr, what),
                );
                return TYPE_NONE;
            }
            if intr == "dyn_cast" {
                let tt = self.resolve_type(self.ast_ref().list(tp_args)[0]);
                let av = self.check_expr(self.ast_ref().list(args2)[0]);
                if av == TYPE_ERROR {
                    return TYPE_NONE;
                }
                let ay = *self.type_at(av);
                if ay.kind != TypeKind::TYPE_DYN || ay.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8 || self.tc_dyn_fn_sig(
                    &ay,
                ) != TYPE_NONE {
                    self.errors.emit_span(
                        dc::DYN_CAST_EXPECTS_DYN_I_MUT_DYN,
                        sp2,
                        format("dyn_cast expects a '&dyn I' or '&mut dyn I' value"),
                    );
                    return TYPE_NONE;
                }
                let mut rq = TypeQualifier::TYPE_QUAL_CONST as u8;
                if ay.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                    rq = TypeQualifier::TYPE_QUAL_MUT as u8;
                }
                let rt2 = self.ast_mut().intern_type(
                    Ty { kind: TYPE_REFERENCE, qualifier: rq, module: 0, as_data: TyAs { elem: tt } },
                );
                let oh = self.ph_option;
                let mut oa = Tys8 {};
                oa[0] = rt2;
                let ot = self.ast_mut().intern_instance(oh.mid, oh.node, oa.as_slice()[0..1]);
                self.ast_mut().set_type(id, ot);
                return ot;
            }
            if intr == "zeroed" {
                if !self.tc_check_reflect_bare("zeroed", sp2) {
                    return TYPE_NONE;
                }
                return self.tc_check_zeroed_call(id, self.ast_ref().list(tp_args)[0], sp2, "zeroed");
            }
            if intr == "type_info" {
                if !self.tc_check_reflect_bare("type_info", sp2) {
                    return TYPE_NONE;
                }
                return self.tc_check_type_info_call(id, self.ast_ref().list(tp_args)[0], sp2, "type_info");
            }
            if intr == "dangling" {
                let tt = self.resolve_type(self.ast_ref().list(tp_args)[0]);
                if untyped(tt) {
                    return TYPE_NONE;
                }
                {
                    let a1 = [tt];
                    self.ast_mut().set_type_args(id, a1[0..1]);
                }
                let rt3 = self.ast_mut().intern_type(
                    Ty { kind: TYPE_POINTER, qualifier: TypeQualifier::TYPE_QUAL_MUT as u8, as_data: TyAs { elem: tt } },
                );
                self.ast_mut().set_type(id, rt3);
                return rt3;
            }
        }
        if callee != TYPE_NONE && want != TYPE_NONE && self.type_at(callee).kind == TypeKind::TYPE_STRUCT && self.type_at(
            want,
        ).kind == TypeKind::TYPE_INSTANCE && self.tc_tuple_ctor_generic(self.type_at(callee)) {
            let mut wm: ModuleId = 0;
            let mut wd = NODE_NONE;
            if self.aggregate_decl(want, &mut wm, &mut wd) && wm == self.type_at(callee).module && wd == self.type_at(
                callee,
            ).as_data.decl {
                callee = want;
                self.ast_mut().set_type(callee_id, want);
            }
        }
        let args = self.ast_ref().at_const(id).as_data.call.args;
        self.tc_frame_call(id, callee, callee_id, args);
        let lm = (pck == NodeKind::NODE_MEMBER && self.tc_lemma_callee(id)) as u32;
        let lok = lm & (!self.tc_in_ghost_fn()) as u32;
        self.ghost += lm;
        self.old_ok += lok;
        for i in 0..args.len {
            if i < 8 && (pre >> i as u8 & 1) != 0 {
                continue;
            }
            let aid = self.ast_ref().list(args)[i as usize];
            let mut awant = TYPE_NONE;
            if self.tc_is_iface_assoc_call(aid) || self.ast_ref().at_const(aid).kind == NodeKind::NODE_CLOSURE || self.ast_ref().at_const(
                aid,
            ).kind == NodeKind::NODE_RANGE || self.tc_wants_param_type(aid) {
                awant = self.tc_param_expected(callee, callee_id, i);
            }
            let lw = self.tc_needs_want(aid, true);
            if awant == TYPE_NONE && lw {
                awant = self.tc_param_expected(callee, callee_id, i);
            }
            if awant == TYPE_NONE {
                awant = self.tc_tuple_ctor_elem(callee, i);
            }
            if self.ast_ref().at_const(aid).kind == NodeKind::NODE_CLOSURE && awant != TYPE_NONE && self.tc_infer_ty_open(
                awant,
            ) && self.tc_closure_unannotated(aid) {
                continue;
            }
            if lw && self.tc_callee_param_open(callee_id, i, args.len) {
                self.post_paths.push(aid);
                continue;
            }
            self.check_expr_w(aid, awant);
        }
        self.ghost -= lm;
        self.old_ok -= lok;
        // Unwrap callable values (function pointers, closures, generic bounds, `dyn Fn`, callable structs)
        // and enforce `unsafe`, `extern`, prelude-builtin, and `@target_feature` call-site rules.
        if untyped(callee) {
            return TYPE_NONE;
        }
        let mut ct = *self.type_at(callee);
        let sp = self.ast_ref().at_const(id).span;
        let mut shared = false;
        for _ in 0..8 {
            if ct.kind != TypeKind::TYPE_REFERENCE || !self.tc_ref_callable(ct.as_data.elem) {
                break;
            }
            shared = shared || ct.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
            callee = ct.as_data.elem;
            ct = *self.type_at(callee);
        }
        let mut writes = ct.kind == TypeKind::TYPE_FUNCTION && self.tc_closure_writes_env(callee);
        if ct.kind == TypeKind::TYPE_GENERIC {
            let fb = self.generic_fn_bound(ct.module, ct.as_data.decl);
            if fb != NODE_NONE {
                writes = self.mod_ast_ref(ct.module).at_const(fb).as_fn_type().is_move;
                callee = self.lower_type_in(ct.module, fb);
                ct = *self.type_at(callee);
            }
        }
        if writes && (shared || self.tc_place_shared(callee_id)) {
            self.errors.emit_span(
                dc::CANNOT_CALL_CLOSURE_THROUGH_SHARED_REFERENCE,
                sp,
                format("cannot call this closure through a shared reference: it may write its captured values"),
            );
            self.errors.note(format("take the closure by '&mut' or by value, or bound it by a plain 'fn(..)'"));
        }
        if ct.kind == TypeKind::TYPE_DYN {
            let ds = self.tc_dyn_fn_sig(&ct);
            if ds != TYPE_NONE {
                callee = ds;
                ct = *self.type_at(callee);
            }
        }
        if ct.fn_sig() && self.tc_lts_wide(&ct) {
            self.errors.emit_span(
                dc::FUNCTION_VALUE_CANNOT_CALLED_SUBSTITUTION_GAVE,
                sp,
                format(
                    "this function value cannot be called: substitution gave its type more lifetimes than a function type can show",
                ),
            );
            self.note_lt_limits();
            return TYPE_ERROR;
        }
        if ct.kind == TypeKind::TYPE_STRUCT || ct.kind == TypeKind::TYPE_INSTANCE {
            if ct.kind == TypeKind::TYPE_STRUCT && self.tc_tuple_ctor_generic(&ct) {
                callee = self.tc_infer_tuple_ctor_instance(id, callee);
                if callee == TYPE_NONE {
                    return TYPE_NONE;
                }
            } else if ct.kind == TypeKind::TYPE_INSTANCE && pck == NodeKind::NODE_GENERIC_SPECIALIZATION {
                self.tc_inst_bounds(id, callee);
            }
            let mut tmod: ModuleId = 0;
            let mut tdecl = NODE_NONE;
            let mut tgp = Defs8 {};
            let mut tga = Tys8 {};
            let mut tgn: i32 = 0;
            if self.aggregate_of(callee, &mut tmod, &mut tdecl, &mut tgp, &mut tga, &mut tgn) {
                let sd = self.mod_ast_ref(tmod).at_const(tdecl);
                if sd.kind == NodeKind::NODE_STRUCT && self.mod_ast_ref(tmod).ext_agg(tdecl).is_tuple {
                    let members = self.mod_ast_ref(tmod).ext(tdecl).aggregate.members;
                    if args.len != members.len {
                        let s2 = plural(members.len);
                        self.errors.emit_span(
                            dc::TUPLE_STRUCT_TAKES_ELEMENT_GOT,
                            sp,
                            format("tuple struct takes {} element{}, got {}", members.len, s2, args.len),
                        );
                        return TYPE_NONE;
                    }
                    for k in 0..args.len {
                        let mt = self.node_type_in(tmod, self.mod_ast_ref(tmod).list(members)[k as usize]);
                        let et = self.subst_type(mt, &tgp[0], &tga[0], tgn);
                        let aid = self.ast_ref().list(args)[k as usize];
                        if !self.compatible(et, aid) {
                            self.err_mismatch(aid, et);
                        }
                    }
                    return callee;
                }
            }
        }
        if ct.kind != TypeKind::TYPE_FUNCTION {
            self.errors.emit_span(dc::CALLED_VALUE_NOT_FUNCTION, sp, format("called value is not a function"));
            return TYPE_NONE;
        }
        if ct.fn_sig() {
            let fts = self.tc_call_targs(callee_id);
            if fts.len != 0 {
                self.errors.emit_span(
                    dc::FUNCTION_POINTER_TAKES_NO_GENERIC_ARGUMENTS,
                    self.ast_ref().at_const(self.ast_ref().list(fts)[0]).span,
                    format("a function pointer takes no generic arguments"),
                );
                return TYPE_ERROR;
            }
            return self.check_sig_call(id, callee, args);
        }
        let fmod = ct.module;
        let fdecl = ct.as_data.decl;
        let fk = self.mod_ast_ref(fmod).at_const(fdecl).kind;
        let named = fk == NodeKind::NODE_FUNCTION;
        if named && self.mod_ast_ref(fmod).ext(fdecl).function.is_extern() && !self.tc_unsafe_claim(
            fmod,
            fdecl,
            UNSAFE_SAFE,
        ) && self.tc_needs_unsafe() {
            self.err_unsafe(sp, "calling an extern \"C\" function");
        } else if named && self.mod_ast_ref(fmod).ext(fdecl).function.is_unsafe() && self.tc_needs_unsafe() {
            self.err_unsafe(sp, "calling an unsafe function");
        }
        let clos = fk == NodeKind::NODE_CLOSURE;
        let mut params = NodeList { start: 0, len: 0 };
        let mut returns = NodeList { start: 0, len: 0 };
        if named {
            params = self.mod_ast_ref(fmod).ext(fdecl).function.params;
            returns = self.mod_ast_ref(fmod).ext(fdecl).function.returns;
        } else if clos {
            params = self.mod_ast_ref(fmod).ext(fdecl).closure.params;
            returns = self.mod_ast_ref(fmod).ext(fdecl).closure.returns;
        }
        let mut fmt_builtin = false;
        if named && fmod as usize < self.pkg_count() && self.pkg().modules[fmod as usize].prelude {
            let fnm = self.mod_ast_ref(fmod).at_const(self.mod_ast_ref(fmod).ext_name(fdecl)).as_data.name.text;
            fmt_builtin = span_is(self.mod_src(fmod), fnm, "format_into") || span_is(self.mod_src(fmod), fnm, "print") || span_is(
                self.mod_src(fmod),
                fnm,
                "println",
            ) || span_is(self.mod_src(fmod), fnm, "eprint") || span_is(self.mod_src(fmod), fnm, "eprintln");
            if fmt_builtin {
                self.mark_format_helpers();
            }
            if fmt_builtin && span_is(self.mod_src(fmod), fnm, "format_into") && pck == NodeKind::NODE_MEMBER {
                return self.tc_check_format_p(id, 5);
            }
        }
        let mut skip: u32 = 0;
        let cn_path = pck == NodeKind::NODE_MEMBER && self.ast_ref().at_const(callee_id).as_member().path;
        if named && !cn_path && params.len > 0 {
            let md = self.ast_ref().resolution_def(cmem);
            if md.node != NODE_NONE && self.mod_ast_ref(md.module).at_const(md.node).kind == NodeKind::NODE_FUNCTION {
                skip = 1;
            }
        }
        let ret = self.check_call_finish(
            id,
            callee_id,
            fmod,
            fdecl,
            named,
            clos,
            params,
            returns,
            args,
            skip,
            want,
            fmt_builtin,
        );
        if fdecl != NODE_NONE && args.len != 0 {
            self.tc_index_list(fmod, fdecl, args);
        }
        if named {
            self.tc_feature_bound_args(fmod, args, params, skip);
        }
        let via_value = self.ast_ref().at_const(callee_id).kind == NodeKind::NODE_IDENTIFIER && self.ast_ref().resolution_def(
            callee_id,
        ).node != fdecl;
        if named && !via_value && self.mod_ast_ref(fmod).ext(fdecl).function.needs_features() {
            self.tc_feature_use(self.ast_ref().at_const(id).span, DefId { module: fmod, node: fdecl });
        }
        return ret;
    }

    fn tc_sig_param_node(self: &Self, id: NodeId, i: u32) NodeId {
        let a = self.ast_ref();
        let tn = self.tc_value_decl_node(a.at_const(id).as_data.call.callee, 0);
        if tn == NODE_NONE || a.at_const(tn).kind != NodeKind::NODE_FUNCTION_TYPE {
            return NODE_NONE;
        }
        let ps = a.at_const(tn).as_data.function_type.params;
        if i >= ps.len {
            return NODE_NONE;
        }
        return a.slot_type_node(a.list(ps)[i as usize]);
    }

    fn check_sig_call(self: &mut Self, id: NodeId, callee: TypeId, args: NodeList) TypeId {
        let fy = *self.type_at(callee);
        let np = self.ast_ref().sig_len(&fy, false);
        if args.len != np {
            let sp = self.ast_ref().at_const(id).span;
            let s2 = plural(np);
            self.errors.emit_span(
                dc::EXPECTED_ARGUMENT_FOUND,
                sp,
                format("expected {} argument{}, found {}", np, s2, args.len),
            );
        } else {
            let none = Defs8 {};
            let nonet = Tys8 {};
            let mut off: u32 = 0;
            for i in 0..self.ast_ref().sig_len(&fy, true) {
                off = off + self.tc_lt_count(self.ast_ref().sig_at(&fy, true, i));
            }
            for i in 0..np {
                let pt = self.ast_ref().sig_at(&fy, false, i);
                let aid = self.ast_ref().list(args)[i as usize];
                self.lt_call = LtCall {
                    span: self.ast_ref().at_const(id).span,
                    m: 0,
                    item: NODE_NONE,
                    ptn: NODE_NONE,
                    sig: callee,
                    slot: pt,
                    off: off,
                };
                let fm = self.lt_env.len();
                self.tc_frame_push(aid, self.cur_module(), self.tc_sig_param_node(id, i), NODE_NONE, NODE_NONE, -1);
                let oc = self.lt_conv;
                self.lt_conv = aid;
                off = off + self.tc_lt_count(pt);
                if self.ast_ref().at_const(aid).kind == NodeKind::NODE_CLOSURE && self.ast_ref().type_of(aid) == TYPE_NONE {
                    let _ct = self.check_expr_w(aid, pt);
                }
                if self.type_at(pt).kind == TypeKind::TYPE_FUNCTION {
                    self.tc_check_fn_arg(
                        pt,
                        aid,
                        self.cur_module(),
                        self.tc_sig_param_node(id, i),
                        &none[0],
                        &nonet[0],
                        0,
                        &none[0],
                        &nonet[0],
                        0,
                    );
                } else if !self.compatible(pt, aid) && !self.tc_view_arg(pt, aid) {
                    self.err_mismatch_ann(aid, pt, self.cur_module(), self.tc_sig_param_node(id, i));
                    self.tc_view_note(pt, aid);
                } else if self.lint && self.tc_lint_view_arg(pt, aid) {}
                self.lt_call.span = tok::Span { start: 0, end: 0 };
                self.lt_conv = oc;
                self.lt_env.truncate(fm);
            }
        }
        let nr = self.ast_ref().sig_len(&fy, true);
        if nr == 1 {
            return self.ast_ref().sig_at(&fy, true, 0);
        }
        if nr == 0 {
            return Ast::builtin(BuiltinType::BT_VOID);
        }
        self.icx.mret_n = pick(nr < 8, nr as u8, 8);
        self.icx.mret_total = nr;
        for i in 0..self.icx.mret_n {
            self.icx.mret_types[i as usize] = self.ast_ref().sig_at(&fy, true, i);
        }
        return self.mret_result(id);
    }

    pub(module) fn note_capturing_fn_ptr(self: &mut Self, found: TypeId, sig: str, include_fix: bool) {
        let fy = self.type_at(found);
        let mut names = String::new();
        if fy.kind == TypeKind::TYPE_FUNCTION {
            let a = self.mod_ast_ref(fy.module);
            let fnn = a.at_const(fy.as_data.decl);
            if fnn.kind == NodeKind::NODE_CLOSURE {
                let caps = a.ext(fy.as_data.decl).closure.captures;
                let src = self.pkg().source_of(fy.module as usize);
                let shown = if caps.len > 4 {
                    4u32
                } else {
                    caps.len
                };
                for i in 0..shown {
                    let cid = a.list(caps)[i as usize];
                    let sp = a.decl_name_span(cid);
                    if sp.end > sp.start && sp.end as usize <= src.len() {
                        if names.len() != 0 {
                            names.push_str(", ");
                        }
                        names.push_byte(b'\'');
                        names.push_str(diag::span_str(src, sp.start, sp.end));
                        names.push_byte(b'\'');
                    }
                }
                if caps.len > 4 && names.len() != 0 {
                    names.push_str(", ...");
                }
            }
        }
        let fn_sig = if sig.len() != 0 {
            sig
        } else {
            "fn(...)"
        };
        if names.len() != 0 {
            self.errors.note(
                format(
                    "this closure captures {}, so it needs an environment; a bare '{}' pointer holds only a code address",
                    names.as_str(),
                    fn_sig,
                ),
            );
        } else {
            self.errors.note(
                format("capturing closures carry an environment; a bare '{}' pointer holds only a code address", fn_sig),
            );
        }
        if include_fix {
            self.errors.note(
                format(
                    "accept a generic '<F: {}>(f: F)' parameter for zero-cost static dispatch, or '&dyn {}' / 'Box<dyn {}>' for dynamic dispatch",
                    fn_sig,
                    fn_sig,
                    fn_sig,
                ),
            );
        }
    }

    fn tc_check_fn_arg(
        self: &mut Self,
        pt: TypeId,
        aid: NodeId,
        ann_mod: ModuleId,
        ann_node: NodeId,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        rp: *const DefId,
        ra: *const TypeId,
        rn: i32,
    ) {
        let at = self.ast_ref().type_of(aid);
        if pt != at && at != TYPE_NONE && self.fn_is_capturing(at) {
            let asp = self.ast_ref().at_const(aid).span;
            let sig = self.tc_type_text(pt, ann_mod, ann_node);
            self.errors.emit_span(
                dc::CAPTURING_CLOSURE_CANNOT_PASSED_BARE_FN,
                asp,
                format("a capturing closure cannot be passed as a bare 'fn' pointer"),
            );
            self.note_capturing_fn_ptr(at, &sig, true);
        } else if at == TYPE_NONE || self.type_at(at).kind != TypeKind::TYPE_FUNCTION || !self.fn_compatible_subst(
            pt,
            at,
            gp,
            ga,
            gn,
            rp,
            ra,
            rn,
        ) && !self.tc_coerce_generic_fn(pt, aid) {
            self.err_mismatch_ann(aid, pt, ann_mod, ann_node);
        }
    }

    fn mret_result(self: &mut Self, id: NodeId) TypeId {
        self.icx.mret_call = id;
        if self.icx.mret_ok != id {
            self.errors.emit_span(
                dc::CALL_SEVERAL_RESULTS_NOT_VALUE_BIND,
                self.ast_ref().at_const(id).span,
                format("a call with several results is not a value: bind them with `let (a, b) = ..`"),
            );
            return TYPE_ERROR;
        }
        return TYPE_NONE;
    }

    fn tc_check_postponed(
        self: &mut Self,
        fmod: ModuleId,
        args: NodeList,
        params: NodeList,
        skip: u32,
        rsubp: *const DefId,
        rsuba: *const TypeId,
        nrsub: i32,
        gparams: *const DefId,
        bound: *const TypeId,
        g: i32,
        final9: bool,
    ) bool {
        let mut checked = false;
        for i in 0..args.len {
            let aid9 = self.ast_ref().list(args)[i as usize];
            if self.ast_ref().type_of(aid9) != TYPE_NONE {
                continue;
            }
            let pid9 = self.mod_ast_ref(fmod).list(params)[(i + skip) as usize];
            let raw9 = self.decl_type_in(fmod, pid9);
            if let Some(pk) = self.post_paths.position(&aid9) {
                let st9 = self.subst_type(self.subst_type(raw9, rsubp, rsuba, nrsub), gparams, bound, g);
                let mut open9 = false;
                for k in 0..g {
                    open9 = open9 || self.tc_ty_names_param(
                        st9,
                        unsafe gparams[k as usize].module,
                        unsafe gparams[k as usize].node,
                        0,
                    );
                }
                if open9 && !final9 {
                    continue;
                }
                let _ = self.post_paths.swap_remove(pk);
                let outer9 = self.icx.sv.session_open();
                let ct9 = self.check_expr_w(aid9, pick(open9, TYPE_NONE, st9));
                self.icx.sv.session_close(&outer9);
                self.tc_infer_ev(raw9, ct9, true);
                checked = true;
                continue;
            }
            if self.ast_ref().at_const(aid9).kind != NodeKind::NODE_CLOSURE {
                continue;
            }
            let mut open9 = false;
            let mut shape9 = raw9;
            if self.type_at(raw9).kind == TypeKind::TYPE_GENERIC {
                let fb9 = self.generic_fn_bound(self.type_at(raw9).module, self.type_at(raw9).as_data.decl);
                if fb9 != NODE_NONE {
                    shape9 = self.lower_type_in(self.type_at(raw9).module, fb9);
                }
            }
            if shape9 != TYPE_NONE && self.type_at(shape9).kind == TypeKind::TYPE_FUNCTION {
                let clp9 = self.ast_ref().ext(aid9).closure.params;
                let fs9 = self.fn_sig(shape9);
                let mut j: u32 = 0;
                while j < clp9.len && j < fs9.np {
                    let cpid = self.ast_ref().list(clp9)[j as usize];
                    if self.ast_ref().at_const(cpid).as_data.parameter.ty == NODE_NONE {
                        let st9 = self.subst_type(
                            self.subst_type(self.fn_param(&fs9, j), rsubp, rsuba, nrsub),
                            gparams,
                            bound,
                            g,
                        );
                        if st9 != TYPE_NONE && !self.tc_infer_ty_open(st9) {
                            self.ast_mut().set_type(cpid, st9);
                        } else {
                            open9 = true;
                        }
                    }
                    j += 1;
                }
            }
            if open9 && !final9 {
                continue;
            }
            let outer9 = self.icx.sv.session_open();
            let ct9 = self.check_expr_w(aid9, raw9);
            self.icx.sv.session_close(&outer9);
            self.tc_infer_ev(raw9, ct9, true);
            checked = true;
        }
        return checked;
    }

    pub(module) fn tc_is_caller_type(self: &Self, ty: TypeId) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let y = *self.type_at(ty);
        if y.kind != TypeKind::TYPE_STRUCT {
            return false;
        }
        let m = self.pkg().modules.at(y.module as usize);
        if m.pkg != loader::PKG_STD {
            return false;
        }
        let ma = self.mod_ast_ref(y.module);
        let nid = ma.ext_name(y.as_data.decl);
        if nid == NODE_NONE {
            return false;
        }
        let sp = ma.at_const(nid).as_data.name.text;
        return m.source.as_str()[sp.start as usize..sp.end as usize] == "Caller";
    }

    // Finish checking a resolved call `id` against callee `(fmod, fdecl)` (or closure/fn-ptr `params`/`returns`).
    // Collects receiver and explicit turbofish generic arguments, runs `infer::Solver` for missing
    // type/const arguments, validates parameter types and variadic/implicit `@caller_location` args,
    // checks receiver mutability and lifetimes, and records `MonoUse`/`call_info` for lowering.
    fn check_call_finish(
        self: &mut Self,
        id: NodeId,
        callee_id: NodeId,
        fmod: ModuleId,
        fdecl: NodeId,
        named: bool,
        clos: bool,
        params: NodeList,
        returns: NodeList,
        args: NodeList,
        skip: u32,
        want: TypeId,
        fmt_builtin: bool,
    ) TypeId {
        if named && fdecl != NODE_NONE {
            self.ast_mut().set_call_info(id, fmod as u64 << 40 | fdecl as u64 << 8 | skip as u64);
        }
        let sp = self.ast_ref().at_const(id).span;
        let cn_kind = self.ast_ref().at_const(callee_id).kind;
        let cn_path = cn_kind == NodeKind::NODE_MEMBER && self.ast_ref().at_const(callee_id).as_member().path;
        let mut unresolved = false;
        let mut cdu_target = TYPE_NONE;
        if cn_kind == NodeKind::NODE_MEMBER && !cn_path {
            if let Some(d) = self.ast_ref().deref_use_ref(self.ast_ref().at_const(callee_id).as_data.member.member) {
                cdu_target = d.target;
            }
        }
        let mut rsubp = Defs8 {};
        let mut rsuba = Tys8 {};
        let mut nrsub: i32 = 0;
        let mut dyn_recv_ty = TYPE_NONE;
        let mut dyn_self_iface = DefId { module: 0, node: NODE_NONE };
        let mut conv_target = TYPE_NONE;
        if cn_kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            let inner = self.ast_ref().at_const(callee_id).as_data.specialization.expression;
            let im = self.ast_ref().at_const(inner);
            if im.kind == NodeKind::NODE_MEMBER && im.as_member().path {
                let md = self.ast_ref().resolution_def(im.as_data.member.member);
                let mut rmod: ModuleId = 0;
                let mut rdecl = NODE_NONE;
                let mut gp = Defs8 {};
                let mut ga = Tys8 {};
                let mut sn: i32 = 0;
                if md.node != NODE_NONE && self.aggregate_of(
                    self.strip(self.ast_ref().type_of(im.as_data.member.object)),
                    &mut rmod,
                    &mut rdecl,
                    &mut gp,
                    &mut ga,
                    &mut sn,
                ) && sn > 0 {
                    let extnode = self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND);
                    if extnode != NODE_NONE {
                        self.frame_ext(md.module, extnode, &ga, sn, &mut rsubp, &mut rsuba, &mut nrsub);
                    }
                }
            }
        }
        if cn_kind == NodeKind::NODE_MEMBER {
            let md = self.ast_ref().resolution_def(self.ast_ref().at_const(callee_id).as_data.member.member);
            let mut recvbase = self.strip(
                self.ast_ref().type_of(self.ast_ref().at_const(callee_id).as_data.member.object),
            );
            if cdu_target != TYPE_NONE {
                recvbase = cdu_target;
            }
            conv_target = self.tc_conversion_target(self.ast_ref().at_const(callee_id).as_data.member.member, md, want);
            if conv_target != TYPE_NONE {
                recvbase = conv_target;
            }
            let mut rmod: ModuleId = 0;
            let mut rdecl = NODE_NONE;
            let mut gp = Defs8 {};
            let mut ga = Tys8 {};
            let mut sn: i32 = 0;
            let mdfn = md.node != NODE_NONE && self.mod_ast_ref(md.module).at_const(md.node).kind == NodeKind::NODE_FUNCTION;
            let agok = mdfn && self.aggregate_of(recvbase, &mut rmod, &mut rdecl, &mut gp, &mut ga, &mut sn);
            let extnode = if mdfn {
                self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND)
            } else {
                NODE_NONE
            };
            if extnode != NODE_NONE && (agok && sn > 0 || self.tc_ext_keyed(md.module, extnode)) {
                self.frame_ext_recv(md.module, extnode, recvbase, &mut rsubp, &mut rsuba, &mut nrsub);
            }
            if nrsub == 0 {
                let rvy2 = *self.type_at(recvbase);
                if rvy2.kind == TypeKind::TYPE_DYN {
                    let dinst = *self.ast_ref().instance(rvy2.as_data.inst);
                    if dinst.decl != NODE_NONE && self.mod_ast_ref(dinst.module).at_const(dinst.decl).kind == NodeKind::NODE_INTERFACE {
                        nrsub = self.tc_dyn_method_args(&rvy2, md, &mut rsubp, &mut rsuba, nrsub);
                        let mtr = self.enclosing(md.module, md.node, NodeKind::NODE_INTERFACE);
                        if mtr != NODE_NONE {
                            dyn_recv_ty = recvbase;
                            dyn_self_iface = DefId { module: md.module, node: mtr };
                        }
                    }
                }
            }
        }
        let mut pcal = callee_id;
        if cn_kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            let inner = self.ast_ref().at_const(callee_id).as_data.specialization.expression;
            if self.ast_ref().at_const(inner).kind == NodeKind::NODE_MEMBER && self.ast_ref().at_const(inner).as_member().path {
                pcal = inner;
            }
        }
        let p_path = cn_path || pcal != callee_id;
        if p_path && nrsub < 8 {
            let md = self.ast_ref().resolution_def(self.ast_ref().at_const(pcal).as_data.member.member);
            let mut tr = NODE_NONE;
            if md.node != NODE_NONE {
                tr = self.enclosing(md.module, md.node, NodeKind::NODE_INTERFACE);
            }
            if tr != NODE_NONE {
                let pobj = self.ast_ref().at_const(pcal).as_data.member.object;
                let mut target = self.strip(self.ast_ref().type_of(pobj));
                if target == TYPE_NONE {
                    let ob = self.ast_ref().resolution_def(pobj);
                    let bb = if ob.node != NODE_NONE {
                        self.pkg().builtin_of_decl(ob.module, ob.node)
                    } else if self.ast_ref().at_const(pobj).kind == NodeKind::NODE_IDENTIFIER {
                        bt_of_name(self.source, self.ast_ref().at_const(pobj).span)
                    } else {
                        -1
                    };
                    if bb >= 0 {
                        target = Ast::builtin(bb as BuiltinType);
                    } else if ob.node != NODE_NONE {
                        let obk = self.mod_ast_ref(ob.module).at_const(ob.node).kind;
                        if obk == NodeKind::NODE_STRUCT || obk == NodeKind::NODE_ENUM {
                            target = self.named_type_of(ob.module, ob.node);
                        } else if obk == NodeKind::NODE_INTERFACE && args.len != 0 && self.tc_takes_self(md) {
                            target = self.strip(self.ast_ref().type_of(self.ast_ref().list(args)[0]));
                        }
                    }
                }
                let ty2 = *self.type_at(target);
                if ty2.kind == TypeKind::TYPE_STRUCT || ty2.kind == TypeKind::TYPE_ENUM || ty2.kind == TypeKind::TYPE_INSTANCE || ty2.kind == TypeKind::TYPE_BUILTIN || ty2.is_vec() {
                    rsubp[nrsub as usize] = DefId { module: md.module, node: tr };
                    rsuba[nrsub as usize] = target;
                    nrsub = nrsub + 1;
                    nrsub = self.tc_dflt_subst(id, pcal, &mut rsubp, &mut rsuba, nrsub);
                }
            }
        }
        if cn_kind == NodeKind::NODE_MEMBER && !cn_path && nrsub < 8 {
            let md = self.ast_ref().resolution_def(self.ast_ref().at_const(callee_id).as_data.member.member);
            let mut tr = NODE_NONE;
            if md.node != NODE_NONE {
                tr = self.enclosing(md.module, md.node, NodeKind::NODE_INTERFACE);
            }
            if tr != NODE_NONE {
                let mut target = self.strip(
                    self.ast_ref().type_of(self.ast_ref().at_const(callee_id).as_data.member.object),
                );
                if cdu_target != TYPE_NONE {
                    target = cdu_target;
                }
                rsubp[nrsub as usize] = DefId { module: md.module, node: tr };
                rsuba[nrsub as usize] = target;
                nrsub = nrsub + 1;
                let ro = *self.type_at(target);
                let n0 = nrsub;
                nrsub = self.tc_dflt_subst(id, callee_id, &mut rsubp, &mut rsuba, nrsub);
                if nrsub == n0 && ro.kind == TypeKind::TYPE_GENERIC && nrsub < 8 {
                    let mut disp = TYPE_NONE;
                    nrsub = nrsub + self.bound_method_subst(
                        ro.module,
                        ro.as_data.decl,
                        md,
                        rsubp.as_mut_slice()[nrsub as usize..],
                        rsuba.as_mut_slice()[nrsub as usize..],
                        true,
                        &mut disp,
                    );
                    if disp != TYPE_NONE {
                        self.ast_mut().set_bound_call(id, disp);
                    }
                }
            }
        }
        if p_path && nrsub < 8 {
            let md = self.ast_ref().resolution_def(self.ast_ref().at_const(pcal).as_data.member.member);
            let mut tr = NODE_NONE;
            if md.node != NODE_NONE {
                tr = self.enclosing(md.module, md.node, NodeKind::NODE_INTERFACE);
            }
            let mut ob = self.ast_ref().resolution_def(self.ast_ref().at_const(pcal).as_data.member.object);
            let mut ob_kind = NodeKind::NODE_NONE_KIND;
            if ob.node != NODE_NONE {
                ob_kind = self.mod_ast_ref(ob.module).at_const(ob.node).kind;
            }
            let self_iface = ob_kind == NodeKind::NODE_INTERFACE && self.tc_self_path(pcal);
            if ob_kind == NodeKind::NODE_INTERFACE && !self_iface && tr != NODE_NONE && args.len != 0 && self.tc_takes_self(
                md,
            ) {
                let r0 = *self.type_at(self.strip(self.ast_ref().type_of(self.ast_ref().list(args)[0])));
                if r0.kind == TypeKind::TYPE_GENERIC {
                    ob = DefId { module: r0.module, node: r0.as_data.decl };
                    ob_kind = NODE_GENERIC_PARAM;
                }
            } else if ob_kind == NodeKind::NODE_INTERFACE && !self_iface && tr != NODE_NONE {
                let ot = self.ast_ref().type_of(self.ast_ref().at_const(pcal).as_data.member.object);
                if ot != TYPE_NONE && self.type_at(ot).kind == TypeKind::TYPE_GENERIC && self.mod_ast_ref(
                    self.type_at(ot).module,
                ).at_const(self.type_at(ot).as_data.decl).kind == NodeKind::NODE_GENERIC_PARAM {
                    ob = DefId { module: self.type_at(ot).module, node: self.type_at(ot).as_data.decl };
                    ob_kind = NODE_GENERIC_PARAM;
                }
            }
            if tr != NODE_NONE && ob.node != NODE_NONE && (ob_kind == NodeKind::NODE_GENERIC_PARAM || self_iface) {
                rsubp[nrsub as usize] = DefId { module: md.module, node: tr };
                rsuba[nrsub as usize] = self.named_type_of(ob.module, ob.node);
                nrsub = nrsub + 1;
                let n0 = nrsub;
                nrsub = self.tc_dflt_subst(id, pcal, &mut rsubp, &mut rsuba, nrsub);
                if nrsub == n0 && nrsub < 8 {
                    let mut disp = TYPE_NONE;
                    nrsub = nrsub + self.bound_method_subst(
                        ob.module,
                        ob.node,
                        md,
                        rsubp.as_mut_slice()[nrsub as usize..],
                        rsuba.as_mut_slice()[nrsub as usize..],
                        true,
                        &mut disp,
                    );
                    if disp != TYPE_NONE {
                        self.ast_mut().set_bound_call(id, disp);
                    }
                }
            }
            if ob.node != NODE_NONE && md.node != NODE_NONE && ob_kind == NodeKind::NODE_INTERFACE && !self_iface {
                let mut em: ModuleId = 0;
                let mut ed = NODE_NONE;
                let mut egp2 = Defs8 {};
                let mut ega2 = Tys8 {};
                let mut egn2: i32 = 0;
                let mut agg = false;
                if want != TYPE_NONE {
                    let sw = self.strip(want);
                    agg = self.aggregate_of(sw, &mut em, &mut ed, &mut egp2, &mut ega2, &mut egn2);
                }
                if agg && egn2 > 0 {
                    let ext = self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND);
                    if ext != NODE_NONE {
                        self.frame_ext(md.module, ext, &ega2, egn2, &mut rsubp, &mut rsuba, &mut nrsub);
                    }
                }
            }
        }
        let mut kn: i32 = -1;
        let mut ka = Tys8 {};
        if cn_kind == NodeKind::NODE_MEMBER || pcal != callee_id {
            let md = self.ast_ref().resolution_def(self.ast_ref().at_const(pcal).as_data.member.member);
            let ext = if md.node != NODE_NONE && self.mod_ast_ref(md.module).at_const(md.node).kind == NodeKind::NODE_FUNCTION {
                self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND)
            } else {
                NODE_NONE
            };
            if ext != NODE_NONE && self.tc_ext_keyed(md.module, ext) {
                let pobj = self.ast_ref().at_const(pcal).as_data.member.object;
                let mut recv = self.strip(self.ast_ref().type_of(pobj));
                if cdu_target != TYPE_NONE && !p_path {
                    recv = cdu_target;
                }
                if p_path && recv == TYPE_NONE {
                    let ob = self.ast_ref().resolution_def(pobj);
                    let obk = if ob.node != NODE_NONE {
                        self.mod_ast_ref(ob.module).at_const(ob.node).kind
                    } else {
                        NodeKind::NODE_NONE_KIND
                    };
                    let bb = if ob.node != NODE_NONE {
                        self.pkg().builtin_of_decl(ob.module, ob.node)
                    } else if self.ast_ref().at_const(pobj).kind == NodeKind::NODE_IDENTIFIER {
                        bt_of_name(self.source, self.ast_ref().at_const(pobj).span)
                    } else {
                        -1
                    };
                    if bb >= 0 {
                        recv = Ast::builtin(bb as BuiltinType);
                    } else if obk == NodeKind::NODE_STRUCT || obk == NodeKind::NODE_ENUM || obk == NodeKind::NODE_GENERIC_PARAM {
                        recv = self.named_type_of(ob.module, ob.node);
                    } else if args.len != 0 {
                        recv = self.strip(self.ast_ref().type_of(self.ast_ref().list(args)[0]));
                    }
                }
                kn = self.tc_ext_bind(md.module, ext, recv, &mut ka);
                if kn >= 0 {
                    let egs = self.mod_ast_ref(md.module).ext(ext).extend_def.generics;
                    for i in 0..kn {
                        let gd = DefId { module: md.module, node: self.mod_ast_ref(md.module).list(egs)[i as usize] };
                        let mut have = false;
                        for k in 0..nrsub {
                            have = have || rsubp[k as usize].module == gd.module && rsubp[k as usize].node == gd.node;
                        }
                        if ka[i as usize] != TYPE_NONE && !have && nrsub < 8 {
                            rsubp[nrsub as usize] = gd;
                            rsuba[nrsub as usize] = ka[i as usize];
                            nrsub += 1;
                        }
                    }
                    nrsub = self.tc_solve_call_open(md, ext, &mut ka, kn, args, skip, &mut rsubp, &mut rsuba, nrsub, sp);
                }
            }
        }
        if cn_kind == NodeKind::NODE_MEMBER || pcal != callee_id {
            let md = self.ast_ref().resolution_def(self.ast_ref().at_const(pcal).as_data.member.member);
            if md.node != NODE_NONE && self.mod_ast_ref(md.module).at_const(md.node).kind == NodeKind::NODE_FUNCTION {
                let mut mt = TYPE_NONE;
                if !p_path {
                    if cdu_target != TYPE_NONE {
                        mt = cdu_target;
                    } else {
                        mt = self.strip(self.ast_ref().type_of(self.ast_ref().at_const(pcal).as_data.member.object));
                    }
                } else {
                    let ob = self.ast_ref().resolution_def(self.ast_ref().at_const(pcal).as_data.member.object);
                    if ob.node != NODE_NONE && self.mod_ast_ref(ob.module).at_const(ob.node).kind == NodeKind::NODE_INTERFACE && want != TYPE_NONE {
                        mt = self.strip(want);
                    } else {
                        mt = self.strip(self.ast_ref().type_of(self.ast_ref().at_const(pcal).as_data.member.object));
                    }
                }
                if mt != TYPE_NONE && !self.method_extend_bounds_hold(mt, md) {
                    self.err_method_extend_bounds(sp, mt, md);
                    return TYPE_NONE;
                }
            }
        }
        let tas = self.tc_call_targs(callee_id);
        if tas.len != 0 && !named {
            self.errors.emit_span(
                dc::CLOSURE_TAKES_NO_GENERIC_ARGUMENTS,
                self.ast_ref().at_const(self.ast_ref().list(tas)[0]).span,
                format("a closure takes no generic arguments"),
            );
            return TYPE_ERROR;
        }
        let mut implicit_caller_ty = TYPE_NONE;
        if named && fdecl != NODE_NONE && params.len > skip && args.len + 1 == params.len - skip && self.mod_ast_ref(
            fmod,
        ).attr_of(fdecl, AttrKind::ATTR_CALLER_LOCATION) != null {
            let last_pid = self.mod_ast_ref(fmod).list(params)[(params.len - 1) as usize];
            let last_ty = self.decl_type_in(fmod, last_pid);
            if self.tc_is_caller_type(last_ty) {
                implicit_caller_ty = last_ty;
            }
        }
        let eff_params_len = if implicit_caller_ty != TYPE_NONE {
            params.len - 1
        } else {
            params.len
        };
        if tas.len != 0 && !self.tc_targ_arity_ok(DefId { module: fmod, node: fdecl }, tas) {
            return TYPE_ERROR;
        }
        let mut gparams = Defs8 {};
        let mut gargs = Tys8 {};
        let mut gn: i32 = 0;
        // Infer remaining function-level generic arguments and verify bounds/obligations.
        if named && self.mod_ast_ref(fmod).ext(fdecl).function.generics.len != 0 {
            let gens = self.mod_ast_ref(fmod).ext(fdecl).function.generics;
            let mut g = gens.len as i32;
            if g > 8 {
                g = 8;
            }
            for ii in 0..g {
                gparams[ii as usize] = DefId { module: fmod, node: self.mod_ast_ref(fmod).list(gens)[ii as usize] };
                gargs[ii as usize] = TYPE_NONE;
            }
            self.icx.sv.session_begin();
            for ii in 0..g {
                let gid9 = self.mod_ast_ref(fmod).list(gens)[ii as usize];
                let _ = self.icx.sv.map_param(
                    DefId { module: fmod, node: gid9 },
                    self.mod_ast_ref(fmod).ext_gparam(gid9).is_const,
                );
            }
            let mut bound = Tys8 {};
            let mut nexplicit: i32 = 0;
            let mut wild = false;
            let mut i: u32 = 0;
            while i < tas.len && nexplicit < g {
                let tid = self.ast_ref().list(tas)[i as usize];
                i = i + 1;
                if self.ast_ref().at_const(tid).kind == NodeKind::NODE_LIFETIME {
                    continue;
                }
                if self.tc_wild(tid) {
                    wild = true;
                    nexplicit = nexplicit + 1;
                    continue;
                }
                let at = self.tc_slot_const(nexplicit as u32, self.ast_ref().type_of(tid));
                bound[nexplicit as usize] = pick(at == TYPE_NONE, TYPE_ERROR, at);
                if at != TYPE_NONE {
                    self.icx.sv.s_explicit(nexplicit as u32, at);
                }
                nexplicit = nexplicit + 1;
            }
            if (nexplicit < g || wild) && args.len == eff_params_len - skip {
                for i in 0..args.len {
                    let pid = self.mod_ast_ref(fmod).list(params)[(i + skip) as usize];
                    let arg9 = self.ast_ref().list(args)[i as usize];
                    let aty = self.ast_ref().type_of(arg9);
                    let mut rd: u32 = 0;
                    if self.tc_peek_lit_class(arg9) == 0 && self.tc_ref_lit(arg9, &mut rd) == NODE_NONE {
                        self.tc_infer_ev(self.decl_type_in(fmod, pid), aty, true);
                    }
                }
                let mut processed: u32 = 0;
                let mut ambig: u32 = 0;
                self.tc_infer_worklist(fmod, fdecl, gens, &mut bound, g, &mut processed, &mut ambig);
                if want != TYPE_NONE && returns.len == 1 {
                    let mut unresolved = false;
                    for k in 0..g {
                        if bound[k as usize] == TYPE_NONE {
                            unresolved = true;
                        }
                    }
                    if unresolved {
                        let r0 = self.mod_ast_ref(fmod).list(returns)[0];
                        let mut rbase = self.node_type_in(fmod, r0);
                        if dyn_recv_ty != TYPE_NONE {
                            rbase = self.tc_dyn_erase_self(rbase, dyn_self_iface, dyn_recv_ty);
                        }
                        let rty = self.subst_type(rbase, &rsubp[0], &rsuba[0], nrsub);
                        self.tc_infer_ev(rty, self.strip(want), true);
                        self.tc_infer_worklist(fmod, fdecl, gens, &mut bound, g, &mut processed, &mut ambig);
                    }
                }
                let mut clos_checked = self.tc_check_postponed(
                    fmod,
                    args,
                    params,
                    skip,
                    &rsubp[0],
                    &rsuba[0],
                    nrsub,
                    &gparams[0],
                    &bound[0],
                    g,
                    false,
                );
                if clos_checked {
                    self.tc_infer_worklist(fmod, fdecl, gens, &mut bound, g, &mut processed, &mut ambig);
                }
                let mut used_literal_default = false;
                for i in 0..args.len {
                    let pid9 = self.mod_ast_ref(fmod).list(params)[(i + skip) as usize];
                    let arg_id9 = self.ast_ref().list(args)[i as usize];
                    let pty9 = self.decl_type_in(fmod, pid9);
                    if self.tc_lit_default(arg_id9, pty9, &bound) {
                        used_literal_default = true;
                    }
                }
                if used_literal_default {
                    self.tc_infer_worklist(fmod, fdecl, gens, &mut bound, g, &mut processed, &mut ambig);
                }
                clos_checked = self.tc_check_postponed(
                    fmod,
                    args,
                    params,
                    skip,
                    &rsubp[0],
                    &rsuba[0],
                    nrsub,
                    &gparams[0],
                    &bound[0],
                    g,
                    true,
                );
                if clos_checked {
                    self.tc_infer_worklist(fmod, fdecl, gens, &mut bound, g, &mut processed, &mut ambig);
                }
                self.tc_report_const_conflicts(sp);
                self.tc_report_type_conflicts(sp);
                if ambig != 0 {
                    self.tc_report_ambiguous(fmod, fdecl, gens, &mut bound, g, ambig, sp);
                }
                for k in 0..g {
                    if bound[k as usize] == TYPE_NONE && self.tc_dfr_root(id) {
                        bound[k as usize] = self.tc_dfr_hole(
                            self.dfr_let,
                            DefId { module: fmod, node: self.mod_ast_ref(fmod).list(gens)[k as usize] },
                        );
                    } else if bound[k as usize] == TYPE_NONE {
                        self.err_unresolved_generic(sp, fmod, self.mod_ast_ref(fmod).list(gens)[k as usize]);
                        unresolved = true;
                    }
                }
                nexplicit = g;
            }
            for i in 0..nexplicit {
                gargs[i as usize] = bound[i as usize];
            }
            gn = nexplicit;
            let mut pbuf8: [NodeId; 8] = [[0] = NODE_NONE];
            if self.ast_ref().fn_enclosing_generics(self.icx.current_fn, &mut pbuf8) > 8 {
                let mut bad = false;
                for i in 0..gn {
                    if self.tc_is_local_closure(gargs[i as usize]) && !self.type_at(gargs[i as usize]).fn_inst() {
                        bad = true;
                    }
                }
                if bad {
                    self.errors.emit_span(
                        dc::CLOSURE_DECLARED_INSIDE_GENERIC_FUNCTION_CANNOT,
                        sp,
                        format(
                            "a closure declared inside a generic function cannot be passed to another generic function; call it directly, or take the callback as a plain 'fn' pointer type",
                        ),
                    );
                }
            }
            if gn == g {
                if kn < 0 {
                    self.ast_mut().set_type_args(id, gargs.as_slice()[0..gn as usize]);
                }
                self.check_generic_bounds(
                    id,
                    fmod,
                    fdecl,
                    gens,
                    &gparams[0],
                    &gargs[0],
                    gn,
                    &rsubp[0],
                    &rsuba[0],
                    nrsub,
                );
                self.tc_defer_inst_asserts(fmod, fdecl, gens, &gargs[0], gn);
            }
        }
        if kn >= 0 {
            self.tc_record_keyed(id, &ka, kn, &gargs, gn);
        }
        if nrsub == 0 && kn < 0 && named && fdecl != NODE_NONE && args.len == eff_params_len - skip {
            let extnode = self.enclosing(fmod, fdecl, NodeKind::NODE_EXTEND);
            if extnode != NODE_NONE {
                let ig = self.mod_ast_ref(fmod).ext(extnode).extend_def.generics;
                let mut og = ig.len as i32;
                if og > 8 {
                    og = 8;
                }
                if og > 0 {
                    let target = self.mod_ast_ref(fmod).ext(extnode).extend_def.target_type;
                    let sdef = self.tc_peel_target(self.mod_ast_ref(fmod).resolution_def(target));
                    let mut sgens = NodeList { start: 0, len: 0 };
                    if sdef.node != NODE_NONE {
                        let sdn = self.mod_ast_ref(sdef.module).at_const(sdef.node);
                        if sdn.kind == NodeKind::NODE_STRUCT || sdn.kind == NodeKind::NODE_ENUM {
                            sgens = self.mod_ast_ref(sdef.module).ext(sdef.node).aggregate.generics;
                        }
                    }
                    let mut oparams = Defs8 {};
                    let mut obound = Tys8 {};
                    self.icx.sv.session_begin();
                    for k in 0..og {
                        let ogid = self.mod_ast_ref(fmod).list(ig)[k as usize];
                        oparams[k as usize] = DefId { module: fmod, node: ogid };
                        obound[k as usize] = TYPE_NONE;
                        let _ = self.icx.sv.map_param(
                            DefId { module: fmod, node: ogid },
                            self.mod_ast_ref(fmod).ext_gparam(ogid).is_const,
                        );
                    }
                    for pass in 0..3 {
                        let mut open9 = pass == 0;
                        for k in 0..og {
                            open9 = open9 || obound[k as usize] == TYPE_NONE;
                        }
                        if !open9 {
                            break;
                        }
                        if pass == 1 && want != TYPE_NONE && returns.len == 1 {
                            let r0 = self.mod_ast_ref(fmod).list(returns)[0];
                            self.tc_infer_ev(self.node_type_in(fmod, r0), self.strip(want), true);
                        }
                        for i in 0..pick(pass != 1, args.len, 0) {
                            let pid = self.mod_ast_ref(fmod).list(params)[(i + skip) as usize];
                            let arg9 = self.ast_ref().list(args)[i as usize];
                            let mut rd: u32 = 0;
                            let lit = self.tc_peek_lit_class(arg9) != 0 || self.tc_ref_lit(arg9, &mut rd) != NODE_NONE;
                            if lit == (pass == 2) {
                                self.tc_infer_ev(self.decl_type_in(fmod, pid), self.ast_ref().type_of(arg9), true);
                            }
                        }
                        for k in 0..og {
                            if obound[k as usize] == TYPE_NONE {
                                obound[k as usize] = self.icx.sv.s_resolve(k as u32, it_conv_join);
                            }
                        }
                    }
                    self.tc_report_const_conflicts(sp);
                    self.tc_report_type_conflicts(sp);
                    let mut ia = Tys8 {};
                    let mut ic: u8 = 0;
                    for k in 0..og {
                        let mut b = obound[k as usize];
                        if b == TYPE_NONE && k as u32 < sgens.len {
                            let dft = self.mod_ast_ref(sdef.module).ext(
                                self.mod_ast_ref(sdef.module).list(sgens)[k as usize],
                            ).generic_param.default_type;
                            if dft != NODE_NONE {
                                b = self.lower_type_in(sdef.module, dft);
                            }
                        }
                        if b == TYPE_NONE && self.tc_dfr_root(id) {
                            b = self.tc_dfr_hole(
                                self.dfr_let,
                                DefId { module: fmod, node: self.mod_ast_ref(fmod).list(ig)[k as usize] },
                            );
                        }
                        if b != TYPE_NONE && nrsub < 8 {
                            rsubp[nrsub as usize] = oparams[k as usize];
                            rsuba[nrsub as usize] = b;
                            nrsub = nrsub + 1;
                            ia[ic as usize] = b;
                            ic = ic + 1;
                        } else if b == TYPE_NONE {
                            self.err_unresolved_generic(sp, fmod, self.mod_ast_ref(fmod).list(ig)[k as usize]);
                            unresolved = true;
                        }
                    }
                    if ic > 0 && cn_kind == NodeKind::NODE_MEMBER && cn_path && sdef.node != NODE_NONE {
                        let inst = self.ast_mut().intern_instance(sdef.module, sdef.node, ia.as_slice()[0..ic as usize]);
                        let mobj = self.ast_ref().at_const(callee_id).as_data.member.object;
                        self.ast_mut().set_type(mobj, inst);
                    }
                }
            }
        }
        if conv_target != TYPE_NONE && skip == 1 && params.len == 1 {
            let pid0 = self.mod_ast_ref(fmod).list(params)[0];
            let raw0 = self.node_type_in(fmod, pid0);
            let pt0 = self.subst_type(self.subst_type(raw0, &rsubp[0], &rsuba[0], nrsub), &gparams[0], &gargs[0], gn);
            let obj0 = self.ast_ref().at_const(callee_id).as_data.member.object;
            if pt0 != TYPE_NONE && !self.compatible(pt0, obj0) {
                self.err_mismatch(obj0, pt0);
            }
        }
        if named && nrsub > 0 {
            self.tc_note_frame(id, fmod, fdecl, &rsubp[0], &rsuba[0], nrsub);
        }
        let variadic = named && self.mod_ast_ref(fmod).ext(fdecl).function.is_variadic();
        let expected = eff_params_len - skip;
        // Verify argument arity, per-parameter compatibility, variadics, receiver mutability, and return type.
        if implicit_caller_ty != TYPE_NONE && !variadic {
            let efn = self.icx.current_fn;
            self.ast_mut().caller_loc_calls.push(
                CallerLocCall { call_id: id, enclosing_fn: efn, caller_ty: implicit_caller_ty },
            );
        }
        let bad = if variadic {
            args.len < expected
        } else {
            args.len != expected
        };
        if bad {
            let s2 = plural(expected);
            if variadic {
                self.errors.emit_span(
                    dc::EXPECTED_LEAST_ARGUMENT_FOUND,
                    sp,
                    format("expected at least {} argument{}, found {}", expected, s2, args.len),
                );
            } else {
                self.errors.emit_span(
                    dc::EXPECTED_ARGUMENT_FOUND,
                    sp,
                    format("expected {} argument{}, found {}", expected, s2, args.len),
                );
            }
        } else {
            let fm = self.lt_env.len();
            if named && self.mod_ast_ref(fmod).at_const(fdecl).kind == NodeKind::NODE_FUNCTION {
                self.tc_frame_call_in(id, DefId { module: fmod, node: fdecl }, skip, callee_id, args);
            }
            for i in 0..expected {
                let pid = self.mod_ast_ref(fmod).list(params)[(i + skip) as usize];
                let raw = self.node_type_in(fmod, pid);
                let pt = self.subst_type(self.subst_type(raw, &rsubp[0], &rsuba[0], nrsub), &gparams[0], &gargs[0], gn);
                let aid = self.ast_ref().list(args)[i as usize];
                let oc = self.lt_conv;
                self.lt_conv = aid;
                if self.mod_ast_ref(fmod).at_const(fdecl).kind == NodeKind::NODE_FUNCTION {
                    self.lt_call = LtCall {
                        span: sp,
                        m: fmod,
                        item: fdecl,
                        ptn: self.mod_ast_ref(fmod).slot_type_node(pid),
                        sig: TYPE_NONE,
                        slot: TYPE_NONE,
                        off: 0,
                    };
                }
                if self.ast_ref().at_const(aid).kind == NodeKind::NODE_CLOSURE && self.ast_ref().type_of(aid) == TYPE_NONE {
                    let _ct = self.check_expr_w(aid, pt);
                }
                if self.type_at(pt).kind == TypeKind::TYPE_FUNCTION {
                    self.tc_check_fn_arg(
                        pt,
                        aid,
                        fmod,
                        self.mod_ast_ref(fmod).slot_type_node(pid),
                        &gparams[0],
                        &gargs[0],
                        gn,
                        &rsubp[0],
                        &rsuba[0],
                        nrsub,
                    );
                } else if !self.compatible(pt, aid) && !self.tc_view_arg(pt, aid) {
                    self.err_mismatch_ann(aid, pt, fmod, self.mod_ast_ref(fmod).slot_type_node(pid));
                    self.tc_view_note(pt, aid);
                } else if self.lint && self.tc_lint_view_arg(pt, aid) {} else if named && self.type_at(pt).kind == TypeKind::TYPE_POINTER && self.mod_ast_ref(
                    fmod,
                ).at_const(fdecl).kind == NodeKind::NODE_FUNCTION && self.mod_ast_ref(fmod).ext(fdecl).function.is_extern() {
                    self.tc_c_arg(aid, self.type_at(pt).as_data.elem);
                }
                self.lt_call.span = tok::Span { start: 0, end: 0 };
                self.lt_conv = oc;
            }
            self.lt_env.truncate(fm);
        }
        if variadic && !fmt_builtin && named && self.mod_ast_ref(fmod).at_const(fdecl).kind == NodeKind::NODE_FUNCTION && self.mod_ast_ref(
            fmod,
        ).ext(fdecl).function.is_extern() {
            for i in expected..args.len {
                self.tc_c_arg(self.ast_ref().list(args)[i as usize], TYPE_NONE);
            }
        }
        if variadic && !fmt_builtin && args.len >= expected {
            let cstr = self.ast_mut().intern_type(
                Ty {
                    kind: TYPE_POINTER,
                    qualifier: TypeQualifier::TYPE_QUAL_CONST as u8,
                    as_data: TyAs { elem: Ast::builtin(BuiltinType::BT_CHAR) },
                },
            );
            let mut i = expected;
            while i < args.len {
                let aid = self.ast_ref().list(args)[i as usize];
                let an = self.ast_ref().at_const(aid);
                if an.kind == NodeKind::NODE_LITERAL && (an.as_literal().token_type == TokenType::StringLiteral || an.as_literal().token_type == TokenType::MatchertextLiteral) {
                    self.ast_mut().set_type(aid, cstr);
                }
                i = i + 1;
            }
        }
        if skip == 1 && cn_kind == NodeKind::NODE_MEMBER && params.len > 0 {
            let selfk = self.type_at(self.decl_type_in(fmod, self.mod_ast_ref(fmod).list(params)[0])).kind;
            let recv = self.ast_ref().at_const(callee_id).as_data.member.object;
            let rk = self.type_at(self.ast_ref().type_of(recv)).kind;
            if selfk == TypeKind::TYPE_REFERENCE && rk != TypeKind::TYPE_REFERENCE && rk != TypeKind::TYPE_POINTER && self.tc_packed_misaligned(
                recv,
                0,
            ) {
                self.err_packed_ref(self.ast_ref().at_const(recv).span);
            }
        }
        if skip == 1 && cn_kind == NodeKind::NODE_MEMBER && params.len > 0 {
            let selfp = *self.type_at(self.decl_type_in(fmod, self.mod_ast_ref(fmod).list(params)[0]));
            if selfp.kind != TypeKind::TYPE_REFERENCE && selfp.kind != TypeKind::TYPE_POINTER {
                let recv = self.ast_ref().at_const(callee_id).as_data.member.object;
                let rty0 = self.ast_ref().type_of(recv);
                let rvt = *self.type_at(rty0);
                let rsp = self.ast_ref().at_const(recv).span;
                if rvt.kind == TypeKind::TYPE_DYN && rvt.qualifier != TypeQualifier::TYPE_QUAL_NONE as u8 {
                    self.errors.emit_span(
                        dc::CANNOT_CALL_VALUE_SELF_METHOD_THROUGH,
                        rsp,
                        format("cannot call a by-value 'self' method through '&dyn' (use 'Box<dyn>')"),
                    );
                } else if (rvt.kind == TypeKind::TYPE_REFERENCE || rvt.kind == TypeKind::TYPE_POINTER) && self.type_at(
                    self.strip(rty0),
                ).kind == TypeKind::TYPE_DYN {
                    self.errors.emit_span(
                        dc::CANNOT_CALL_VALUE_SELF_METHOD_THROUGH,
                        rsp,
                        format("cannot call a by-value 'self' method through a reference to 'Box<dyn>'"),
                    );
                }
            }
            if (selfp.kind == TypeKind::TYPE_REFERENCE || selfp.kind == TypeKind::TYPE_POINTER) && selfp.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                let recv = self.ast_ref().at_const(callee_id).as_data.member.object;
                let rvt = *self.type_at(self.ast_ref().type_of(recv));
                let rsp = self.ast_ref().at_const(recv).span;
                let is_dyn = rvt.kind == TypeKind::TYPE_DYN;
                if rvt.kind != TypeKind::TYPE_REFERENCE && rvt.kind != TypeKind::TYPE_POINTER {
                    self.tc_note_capture_mut(recv);
                }
                let consuming_free = !is_dyn && rvt.kind != TypeKind::TYPE_REFERENCE && rvt.kind != TypeKind::TYPE_POINTER && span_is(
                    self.mod_src(self.cur_module()),
                    self.ast_ref().at_const(self.ast_ref().at_const(callee_id).as_data.member.member).as_data.name.text,
                    "free",
                );
                if is_dyn && rvt.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8 {
                    self.errors.emit_span(
                        dc::CANNOT_CALL_MUT_SELF_METHOD_THROUGH,
                        rsp,
                        format("cannot call a '&mut self' method through '&dyn' (use '&mut dyn')"),
                    );
                } else if (is_dyn && rvt.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8 || !is_dyn && !consuming_free) && !self.receiver_mutable(
                    recv,
                ) {
                    self.errors.emit_span(
                        dc::CANNOT_CALL_MUT_SELF_METHOD_IMMUTABLE,
                        rsp,
                        format("cannot call a '&mut self' method on an immutable binding (bind it with 'mut')"),
                    );
                }
            }
        }
        if clos && closure_body_ret(self.mod_ast_ref(fmod), fdecl) {
            return self.mod_ast_ref(fmod).type_of(self.mod_ast_ref(fmod).ext(fdecl).closure.body);
        }
        if named && self.tc_attr(fmod, fdecl, AttrKind::ATTR_NORETURN) != null {
            return self.ast_mut().intern_type(Ty { kind: TYPE_NEVER });
        }
        if returns.len != 1 {
            if returns.len > 1 {
                self.icx.mret_n = pick(returns.len < 8, returns.len as u8, 8);
                self.icx.mret_total = returns.len;
                for i in 0..self.icx.mret_n {
                    let mrid = self.mod_ast_ref(fmod).list(returns)[i as usize];
                    let mut mrt = self.node_type_in(fmod, mrid);
                    if dyn_recv_ty != TYPE_NONE {
                        mrt = self.tc_dyn_erase_self(mrt, dyn_self_iface, dyn_recv_ty);
                    }
                    self.icx.mret_types[i as usize] = self.subst_type(
                        self.subst_type(mrt, &gparams[0], &gargs[0], gn),
                        &rsubp[0],
                        &rsuba[0],
                        nrsub,
                    );
                }
                return self.mret_result(id);
            }
            return Ast::builtin(BuiltinType::BT_VOID);
        }
        if unresolved {
            return TYPE_ERROR;
        }
        let r0 = self.mod_ast_ref(fmod).list(returns)[0];
        let mut ret = self.node_type_in(fmod, r0);
        if dyn_recv_ty != TYPE_NONE {
            ret = self.tc_dyn_erase_self(ret, dyn_self_iface, dyn_recv_ty);
        }
        return self.subst_type(self.subst_type(ret, &rsubp[0], &rsuba[0], nrsub), &gparams[0], &gargs[0], gn);
    }

    const fn tc_is_local_closure(self: &Self, ty: TypeId) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let y = *self.type_at(ty);
        return y.kind == TypeKind::TYPE_FUNCTION && self.mod_ast_ref(y.module).at_const(y.as_data.decl).kind == NodeKind::NODE_CLOSURE;
    }

    pub(module) fn tc_fn_is_generic(self: &mut Self, m: ModuleId, decl: NodeId) bool {
        if decl == NODE_NONE || self.mod_ast_ref(m).at_const(decl).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        if self.mod_ast_ref(m).ext(decl).function.generics.len != 0 {
            return true;
        }
        let ext = self.enclosing(m, decl, NodeKind::NODE_EXTEND);
        return ext != NODE_NONE && self.mod_ast_ref(m).ext(ext).extend_def.generics.len != 0;
    }

    pub(module) const fn tc_wild(self: &Self, id: NodeId) bool {
        let n = self.ast_ref().at_const(id);
        if n.kind != NodeKind::NODE_TYPE_PATH || n.as_data.type_path.parts.len != 1 || n.as_data.type_path.args.len != 0 {
            return false;
        }
        let sp = self.name_span(self.ast_ref().list(n.as_data.type_path.parts)[0]);
        return span_is(self.source, sp, "_");
    }

    pub(module) fn tc_dfr_root(self: &Self, n: NodeId) bool {
        if self.dfr_let == NODE_NONE || self.dfr_again || self.icx.current_fn == NODE_NONE {
            return false;
        }
        let a = self.ast_ref();
        let v = a.at_const(self.dfr_let).as_data.let_stmt.value;
        return v != NODE_NONE && a.peel(v, false) == n;
    }

    pub(module) fn tc_dfr_hole(self: &mut Self, owner: NodeId, name: DefId) TypeId {
        let sp = self.ast_ref().at_const(owner).span;
        let nm = self.tc_ident(sp);
        let gen = self.ast_mut().add_ext(
            NodeKind::NODE_GENERIC_PARAM,
            sp,
            NodeExt { generic_param: GenericParamData { name: nm } },
        );
        self.ast_mut().grow_sidetables();
        let cm9 = self.cur_module();
        let ty = self.ast_mut().intern_type(Ty { kind: TYPE_GENERIC, module: cm9, as_data: TyAs { decl: gen } });
        self.ast_mut().tlog_on = true;
        self.dfr_holes.push(DfrHole { ty: ty, gen: gen, owner: owner, name: name, bind: TYPE_NONE, lit: 0, at: sp });
        return ty;
    }

    pub(module) fn tc_dfr_unify(self: &mut Self, e: TypeId, a: TypeId, lit: u8, site: tok::Span, depth: u32) bool {
        if e == a && e != TYPE_NONE {
            return true;
        }
        let he = self.tc_dfr_index(e);
        if he >= 0 {
            return self.tc_dfr_bind(he, a, lit, site);
        }
        let ha = self.tc_dfr_index(a);
        if ha >= 0 {
            return self.tc_dfr_bind(ha, e, 0, site);
        }
        if e == TYPE_NONE || a == TYPE_NONE || depth > 16 {
            return false;
        }
        let ey = *self.type_at(e);
        let ay = *self.type_at(a);
        if ey.kind != ay.kind {
            return false;
        }
        if ey.kind == TypeKind::TYPE_INSTANCE {
            let ei = *self.ast_ref().instance(ey.as_data.inst);
            let ai = *self.ast_ref().instance(ay.as_data.inst);
            if ei.module != ai.module || ei.decl != ai.decl || ei.n != ai.n {
                return false;
            }
            for i in 0..ei.n {
                if !self.tc_dfr_unify(ei.args[i as usize], ai.args[i as usize], 0, site, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if ey.kind == TypeKind::TYPE_POINTER || ey.kind == TypeKind::TYPE_REFERENCE || ey.kind == TypeKind::TYPE_SLICE {
            return ey.qualifier == ay.qualifier && self.tc_dfr_unify(
                ey.as_data.elem,
                ay.as_data.elem,
                0,
                site,
                depth + 1,
            );
        }
        if ey.kind == TypeKind::TYPE_ARRAY {
            return ey.as_data.arr.len == ay.as_data.arr.len && self.tc_dfr_unify(
                ey.as_data.arr.elem,
                ay.as_data.arr.elem,
                0,
                site,
                depth + 1,
            );
        }
        return false;
    }

    fn tc_dfr_bind(self: &mut Self, h: i32, t: TypeId, lit: u8, site: tok::Span) bool {
        let k = h as usize;
        if lit != 0 {
            if self.dfr_holes[k].lit == 0 {
                self.dfr_holes[k].lit = lit;
            }
            return true;
        }
        if t == TYPE_NONE || t == TYPE_ERROR || self.tc_dfr_holds(t, 0) {
            return true;
        }
        let b = self.dfr_holes[k].bind;
        if b == TYPE_NONE {
            self.dfr_holes[k].bind = t;
            self.dfr_holes[k].at = site;
        } else if b != t {
            let ts = self.type_str(t);
            let bs = self.type_str(b);
            let what = self.tc_dfr_what(k);
            self.dfr_errs.push(
                DfrErr {
                    code: dc::DEFERRED_INFERENCE_CONFLICT,
                    at: site,
                    msg: format(
                        "conflicting types for {}: '{}' here, '{}' at its first use",
                        what.as_str(),
                        ts.as_str(),
                        bs.as_str(),
                    ),
                    first: self.dfr_holes[k].at,
                },
            );
        }
        return true;
    }

    fn tc_dfr_what(self: &Self, k: usize) String {
        let h = self.dfr_holes[k];
        let a = self.ast_ref();
        if h.name.node == NODE_NONE && a.at_const(h.owner).kind == NodeKind::NODE_LET {
            let ln = self.name_span(a.at_const(h.owner).as_data.let_stmt.name);
            return format("'_' of '{}'", diag::span_str(self.source, ln.start, ln.end));
        }
        if h.name.node == NODE_NONE {
            let pn = self.name_span(a.at_const(h.owner).as_data.parameter.name);
            return format("the parameter '{}'", diag::span_str(self.source, pn.start, pn.end));
        }
        let ga = self.mod_ast_ref(h.name.module);
        let gn = ga.at_const(ga.ext_name(h.name.node)).as_data.name.text;
        let ln = self.name_span(a.at_const(h.owner).as_data.let_stmt.name);
        return format(
            "'{}' of '{}'",
            diag::span_str(self.mod_src(h.name.module), gn.start, gn.end),
            diag::span_str(self.source, ln.start, ln.end),
        );
    }

    pub(module) fn tc_simplify(self: &mut Self, body: NodeId) {
        let bs = self.ast_ref().at_const(body).span;
        let lo = self.tc_simp_at(bs.start);
        let hi = self.tc_simp_at(bs.end);
        let mut nodes = Vector::<NodeId>::new();
        let mut seen = Set::<u32>::new();
        for k in 0..self.ast_ref().tlog.len() {
            let n = (self.ast_ref().tlog[k] >> 32) as NodeId;
            if !seen.contains(&n) {
                seen.insert(n);
                nodes.push(n);
            }
        }
        let mut queue = Vector::<u64>::new();
        queue.push(lo as u64 << 32 | hi as u64);
        let mut stale = false;
        while let Some(r) = queue.pop() {
            let (l, h) = ((r >> 32) as usize, (r as u32) as usize);
            for i in l..h {
                self.tc_simp_edit(i, true);
            }
            stale = !self.tc_probe(body, &nodes, l, h);
            if !stale {
                for i in l..h {
                    self.ast_mut().simp_cands[i].ok = true;
                }
                continue;
            }
            for i in l..h {
                self.tc_simp_edit(i, false);
            }
            if h - l > 1 {
                let mid = (l + h) / 2;
                queue.push(mid as u64 << 32 | h as u64);
                queue.push(l as u64 << 32 | mid as u64);
            }
        }
        if stale {
            let _ = self.tc_probe(body, &nodes, 0, 0);
        }
    }

    pub(module) const fn tc_simp_at(self: &Self, at: u32) usize {
        let cs = &self.ast_ref().simp_cands;
        let mut lo: usize = 0;
        let mut hi = cs.len();
        while lo < hi {
            let mid = (lo + hi) / 2;
            if cs[mid].start < at {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo;
    }

    fn tc_simp_edit(self: &mut Self, i: usize, out: bool) {
        let c = self.ast_ref().simp_cands[i];
        let n = self.ast_mut().at(c.node);
        let mut old = c.old;
        if c.kind == SIMP_LET {
            let mut l = n.as_let();
            old = l.ty;
            l.ty = pick(out, NODE_NONE, c.old);
            n.as_data = NodeAs { let_stmt: l };
        } else if c.kind == SIMP_OBJECT {
            let mut m = self.ast_ref().at_const(c.node).as_member();
            old = m.object;
            m.object = pick(out, self.ast_ref().at_const(m.object).as_data.specialization.expression, c.old);
            self.ast_mut().at(c.node).as_data = NodeAs { member: m };
        } else if c.kind == SIMP_CALLEE {
            let mut k = self.ast_ref().at_const(c.node).as_data.call;
            old = k.callee;
            k.callee = pick(out, self.ast_ref().at_const(k.callee).as_data.specialization.expression, c.old);
            self.ast_mut().at(c.node).as_data = NodeAs { call: k };
        } else {
            let mut m = n.as_member();
            old = m.targs.len;
            m.targs.len = pick(out, 0, c.old);
            n.as_data = NodeAs { member: m };
        }
        if out {
            self.ast_mut().simp_cands[i].old = old;
        }
    }

    fn tc_probe(self: &mut Self, body: NodeId, nodes: &Vector<NodeId>, l: usize, h: usize) bool {
        let (e0, w0, f0) = (self.errors.errors.len(), self.errors.warns.len(), self.errors.fixes.len());
        let nm = self.ast_ref().nodes.len() as NodeId;
        let nb = self.ast_ref().b.nodes.len() as NodeId;
        self.ast_mut().tlog.clear();
        self.ast_mut().tlog_on = true;
        for i in 0..nodes.len() {
            self.ast_mut().forget_facts(nodes[i]);
            self.ast_mut().set_type(nodes[i], TYPE_NONE);
        }
        self.lt_pend.clear();
        self.lt_pool.clear();
        self.lt_tnames.clear();
        self.loop_depth = 0;
        self.check_stmt(body);
        if self.dfr_holes.len() != 0 || self.dfr_errs.len() != 0 {
            self.tc_dfr_recheck(body, e0, w0, f0);
        }
        self.ast_mut().tlog_on = false;
        let mut same = self.errors.errors.len() == e0;
        let mut seen = Set::<u32>::new();
        let nlog = self.ast_ref().tlog.len();
        for k in 0..nlog {
            if !same || l == h {
                break;
            }
            let e = self.ast_ref().tlog[k];
            let n = (e >> 32) as NodeId;
            let fresh = pick(Ast::in_body(n), (n & NODE_BODY_MASK) >= nb, n >= nm);
            if fresh || seen.contains(&n) || self.tc_simp_skip(n) || self.tc_simp_removed(n, l, h) {
                continue;
            }
            seen.insert(n);
            same = self.ast_ref().type_of(n) == e as u32;
        }
        if !same {
            let mut k = nlog;
            while k > 0 {
                k -= 1;
                let e = self.ast_ref().tlog[k];
                self.ast_mut().set_type((e >> 32) as NodeId, e as u32);
            }
        }
        self.ast_mut().tlog.clear();
        self.errors.errors.truncate(e0);
        self.errors.warns.truncate(w0);
        self.errors.fixes.truncate(f0);
        return same;
    }

    fn tc_simp_removed(self: &Self, n: NodeId, l: usize, h: usize) bool {
        let a = self.ast_ref();
        let at = a.at_const(n).span.start;
        let i = self.tc_simp_at(at + 1);
        if i == 0 {
            return false;
        }
        let c = a.simp_cands[i - 1];
        return at >= c.start && at < c.end && (c.ok || i - 1 >= l && i - 1 < h);
    }

    fn tc_simp_skip(self: &Self, n: NodeId) bool {
        let a = self.ast_ref();
        let k = a.at_const(n).kind;
        if k == NODE_GENERIC_SPECIALIZATION || k == NODE_GENERIC_PARAM {
            return true;
        }
        if k != NODE_IDENTIFIER {
            return false;
        }
        let d = a.resolution_def(n);
        if d.node == NODE_NONE {
            return false;
        }
        let dk = self.mod_ast_ref(d.module).at_const(d.node).kind;
        return dk == NODE_STRUCT || dk == NODE_ENUM || dk == NODE_INTERFACE || dk == NODE_TYPE_ALIAS;
    }

    pub(module) fn tc_dfr_recheck(self: &mut Self, body: NodeId, e0: usize, w0: usize, f0: usize) {
        let mut ps = Vector::<DefId>::new();
        let mut sols = Vector::<TypeId>::new();
        for i in 0..self.dfr_holes.len() {
            let h = self.dfr_holes[i];
            let s = if h.bind != TYPE_NONE {
                h.bind
            } else if h.lit == 1 {
                Ast::builtin(BuiltinType::BT_I32)
            } else if h.lit == 2 {
                Ast::builtin(BuiltinType::BT_F64)
            } else {
                TYPE_NONE
            };
            if s != TYPE_NONE {
                ps.push(DefId { module: self.cur_module(), node: h.gen });
                sols.push(s);
            }
        }
        for i in 0..self.dfr_holes.len() {
            let h = self.dfr_holes[i];
            let ok = self.ast_ref().at_const(h.owner).kind;
            let t = if ok == NodeKind::NODE_LET {
                self.ast_ref().type_of(h.owner)
            } else {
                h.ty
            };
            let st = pick(ps.len() == 0, t, self.subst_type(t, ps.as_ptr(), sols.as_ptr(), ps.len() as i32));
            if st == TYPE_NONE || self.tc_dfr_holds(st, 0) {
                if ok == NodeKind::NODE_PARAMETER {
                    self.ast_mut().set_type(h.owner, TYPE_NONE);
                }
                continue;
            }
            if ok == NodeKind::NODE_LET {
                self.dfr_ann.insert(h.owner, st);
            } else {
                self.dfr_cparams.insert(h.owner, st);
            }
        }
        let nlog = self.ast_ref().tlog.len();
        for k in 0..nlog {
            let n = (self.ast_ref().tlog[k] >> 32) as NodeId;
            self.ast_mut().forget_facts(n);
            if self.tc_dfr_holds(self.ast_ref().type_of(n), 0) {
                self.ast_mut().set_type(n, TYPE_NONE);
            }
        }
        // Replay the body once with solved deferred-hole annotations, dropping first-pass noise
        // while retaining diagnostics emitted by deferred inference itself (`dfr_errs`).
        self.errors.errors.truncate(e0);
        self.errors.warns.truncate(w0);
        self.errors.fixes.truncate(f0);
        self.dfr_holes.clear();
        self.dfr_again = true;
        self.lt_pend.clear();
        self.lt_pool.clear();
        self.lt_tnames.clear();
        self.loop_depth = 0;
        self.check_stmt(body);
        self.dfr_again = false;
        self.dfr_ann.clear();
        self.dfr_cparams.clear();
        let mut w: usize = e0;
        for i in e0..self.errors.errors.len() {
            let mut dup = false;
            for j in 0..self.dfr_errs.len() {
                dup = dup || self.errors.errors[i].start == self.dfr_errs[j].at.start;
            }
            if !dup {
                self.errors.errors.swap(w, i);
                w += 1;
            }
        }
        self.errors.errors.truncate(w);
        for i in 0..self.dfr_errs.len() {
            let e = &self.dfr_errs[i];
            self.errors.emit_span(e.code, e.at, e.msg.clone());
            if e.first.end > e.first.start {
                let site = diag::render_site(
                    self.source,
                    &self.pkg().modules[self.cur_module() as usize].file,
                    e.first.start,
                    e.first.end - e.first.start,
                );
                self.errors.note(format("the first use is here\n{}", site.as_str()));
            }
        }
        self.dfr_errs.clear();
    }
}
