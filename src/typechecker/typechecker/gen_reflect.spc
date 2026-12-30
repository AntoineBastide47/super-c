// Reflection queries (`Reflect::*`, `zeroed`, `type_info`), custom attribute checking
// (`check_annotated_fns`), and generative struct/extend expansion and init checking.
import typechecker::typechecker::core as *;
import typechecker::typechecker::const_eval as *;
import typechecker::typechecker::lifetimes as *;
import typechecker::typechecker::types as *;
import typechecker::typechecker::methods as *;
import typechecker::typechecker::satisfaction as *;
import typechecker::typechecker::obligations as *;
import typechecker::typechecker::compat as *;
import typechecker::typechecker::exprs as *;
import typechecker::typechecker::decls as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import graph::items as gitems;
import module::loader as loader;
import ir::interp as iri;
import ir::core as ir;
import ir::layout as lay;
import utils::errors as diag;
import ir::cpu_features as cf;
import target::table as tgt;
import typechecker::render as *;
import utils::diag_codes as dc;

extend<'a> TypeChecker<'a> {
    fn tc_is_reflect_type(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || d.module as usize >= self.pkg_count() {
            return false;
        }
        if !self.pkg().modules[d.module as usize].prelude {
            return false;
        }
        let da = self.mod_ast_ref(d.module);
        if da.at_const(d.node).kind != NodeKind::NODE_STRUCT {
            return false;
        }
        let nm = da.at_const(da.ext_name(d.node)).as_data.name.text;
        return span_is(self.mod_src(d.module), nm, "Reflect");
    }

    fn tc_reflect_callee_in(self: &Self, m: ModuleId, c: NodeId, bare: &mut bool) u8 {
        *bare = false;
        let a = self.mod_ast_ref(m);
        let nd = a.at_const(c);
        let mut sp = Span { start: 0, end: 0 };
        let mut is_bare = false;
        if nd.kind == NodeKind::NODE_MEMBER && nd.as_member().path && a.resolution_def(c).node == NODE_NONE {
            let ob = nd.as_data.member.object;
            let mem = nd.as_data.member.member;
            if a.valid(ob) && a.at_const(mem).kind == NodeKind::NODE_IDENTIFIER && self.tc_is_reflect_type(
                a.resolution_def(ob),
            ) {
                sp = a.at_const(mem).as_data.name.text;
            } else {
                return 0;
            }
        } else if nd.kind == NodeKind::NODE_IDENTIFIER && a.resolution_def(c).node == NODE_NONE && a.resolution(c) == NODE_NONE {
            sp = nd.as_data.name.text;
            is_bare = true;
        } else {
            return 0;
        }
        let s = self.mod_src(m).slice(sp.start as usize, sp.end as usize);
        let k: u8 = if s == "type_info" {
            1
        } else if s == "zeroed" {
            2
        } else if s == "fields" {
            3
        } else if s == "variants" {
            4
        } else if s == "payloads" {
            5
        } else if s == "fields_of" {
            6
        } else if !is_bare && s == "type_id" {
            7
        } else if !is_bare && s == "has_attr" {
            8
        } else if !is_bare && s == "attr" {
            9
        } else if !is_bare && s == "attrs" {
            10
        } else if !is_bare && s == "fn_has_attr" {
            11
        } else if !is_bare && s == "fn_attr" {
            12
        } else if !is_bare && s == "fn_attrs" {
            13
        } else if !is_bare && s == "annotated" {
            14
        } else if !is_bare && s == "annotated_fns" {
            15
        } else {
            0
        };
        if k != 0 {
            *bare = is_bare;
        }
        return k;
    }

    pub(module) fn tc_reflect_callee(self: &Self, a: *const Ast, c: NodeId, bare: &mut bool) u8 {
        return self.tc_reflect_callee_in(unsafe (*a).module, c, bare);
    }

    pub(module) fn tc_check_reflect_bare(self: &mut Self, name: str, sp: Span) bool {
        let pk = self.pkg();
        let mp = pk.modules[self.cur_module() as usize].pkg;
        if mp == loader::PKG_STD || mp == loader::PKG_FFI || self.tc_in_std() || mp == loader::PKG_PROJECT && pk.std_internals || mp >= loader::PKG_VENDOR && (mp - loader::PKG_VENDOR) as usize < pk.vendor_std.len() && pk.vendor_std[(mp - loader::PKG_VENDOR) as usize] {
            return true;
        }
        self.errors.emit_span(dc::CANNOT_FIND, sp, format("use 'Reflect::{}' instead of bare '{}'", name, name));
        return false;
    }

    @always_inline
    pub(package) fn tc_is_gen_struct(self: &Self, m: ModuleId, d: NodeId) bool {
        if !self.has_gen_syntax || d == NODE_NONE {
            return false;
        }
        return self.tc_is_gen_struct_slow(m, d);
    }

    fn tc_is_gen_struct_slow(self: &Self, m: ModuleId, d: NodeId) bool {
        let a = self.mod_ast_ref(m);
        return a.at_const(d).kind == NodeKind::NODE_STRUCT && a.ext_agg(d).is_generative;
    }

    @always_inline
    fn tc_gen_binder_idx(self: &Self, m: ModuleId, ident: NodeId) i32 {
        if self.gen_binders.len() == 0 || ident == NODE_NONE {
            return -1;
        }
        return self.tc_gen_binder_idx_slow(m, ident);
    }

    fn tc_gen_binder_idx_slow(self: &Self, m: ModuleId, ident: NodeId) i32 {
        let a = self.mod_ast_ref(m);
        let d = a.resolution_def(ident);
        let mut i = self.gen_binders.len();
        while i > 0 {
            i -= 1;
            let b = self.gen_binders.at(i);
            if d.node != NODE_NONE && b.module == d.module && b.for_node == d.node {
                return i as i32;
            }
        }
        return -1;
    }

    pub(module) fn tc_gen_binder_ty(self: &Self, m: ModuleId, ident: NodeId) TypeId {
        let idx = self.tc_gen_binder_idx(m, ident);
        if idx < 0 {
            return TYPE_NONE;
        }
        return self.gen_binders.at(idx as usize).ty;
    }

    fn tc_gen_type_size(self: &mut Self, ty: TypeId, is_align: bool) i64 {
        if ty == TYPE_NONE || ty == TYPE_ERROR {
            return -1;
        }
        let mut lsv = lay::Svc::new(self.package);
        let lo = lsv.layout(self.cur_module(), ty);
        lsv.free();
        if lo.ok {
            return pick(is_align, lo.align as i64, lo.size as i64);
        }
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            return pick(self.tc_ptr32(), 4i64, 8i64);
        }
        if y.kind == TypeKind::TYPE_SLICE {
            let p = pick(self.tc_ptr32(), 4i64, 8i64);
            return pick(is_align, p, p * 2);
        }
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            let es = self.tc_gen_type_size(y.as_data.arr.elem, false);
            let ea = self.tc_gen_type_size(y.as_data.arr.elem, true);
            if es >= 0 && ea >= 1 {
                return pick(is_align, ea, es * y.as_data.arr.len as i64);
            }
        }
        return -1;
    }

    fn tc_gen_fields_of_targ(self: &mut Self, m: ModuleId, iter: NodeId, emit: bool, at: tok::Span) NodeId {
        if iter == NODE_NONE || self.mod_ast_ref(m).at_const(iter).kind != NodeKind::NODE_CALL {
            if emit {
                self.errors.emit_span(
                    dc::FIELDS_V_VARIANTS_E_ONLY_VALID,
                    at,
                    format("struct 'inline for' iterable must be 'Reflect::fields_of::<T>()'"),
                );
            }
            return NODE_NONE;
        }
        let cd = self.mod_ast_ref(m).at_const(iter).as_data.call;
        let callee = cd.callee;
        let mut rbare = false;
        let mut rkind: u8 = 0;
        let mut targs = NodeList { start: 0, len: 0 };
        let mut has_targs = false;
        if self.mod_ast_ref(m).at_const(callee).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            let spx = self.mod_ast_ref(m).at_const(callee).as_data.specialization;
            rkind = self.tc_reflect_callee_in(m, spx.expression, &mut rbare);
            targs = spx.types;
            has_targs = true;
        } else {
            rkind = self.tc_reflect_callee_in(m, callee, &mut rbare);
        }
        if rkind != 6 {
            if emit {
                self.errors.emit_span(
                    dc::FIELDS_V_VARIANTS_E_ONLY_VALID,
                    at,
                    format("struct 'inline for' iterable must be 'Reflect::fields_of::<T>()'"),
                );
            }
            return NODE_NONE;
        }
        if rbare && emit && m == self.cur_module() {
            if !self.tc_check_reflect_bare("fields_of", at) {
                return NODE_NONE;
            }
        }
        if !has_targs || targs.len != 1 || cd.args.len != 0 {
            if emit {
                self.errors.emit_span(
                    dc::TAKES_EXACTLY_ONE_TYPE_ARGUMENT,
                    at,
                    format("Reflect::fields_of takes exactly one type argument and no values"),
                );
            }
            return NODE_NONE;
        }
        return self.mod_ast_ref(m).list(targs)[0];
    }

    pub(package) fn tc_gen_src_fields(
        self: &mut Self,
        src_ty: TypeId,
        at: tok::Span,
        emit: bool,
        out: &mut Vector<GenBinder>,
    ) bool {
        if src_ty == TYPE_NONE || src_ty == TYPE_ERROR {
            return false;
        }
        let mut st = self.strip(src_ty);
        let mapped = self.pkg().gen_ty_of(st);
        if mapped != TYPE_NONE {
            st = mapped;
        }
        let mut sm: ModuleId = 0;
        let mut sd = NODE_NONE;
        let mut sgp = Defs8 {};
        let mut sga = Tys8 {};
        let mut sgn: i32 = 0;
        if !self.aggregate_of(st, &mut sm, &mut sd, &mut sgp, &mut sga, &mut sgn) {
            if emit {
                let ts = self.type_str(st);
                self.errors.emit_span(
                    dc::FIELDS_ITERATES_STRUCT_TUPLE_UNION_TYPE,
                    at,
                    format("Reflect::fields_of requires a struct or tuple type; '{}' is not a struct", ts.as_str()),
                );
            }
            return false;
        }
        if self.mod_ast_ref(sm).at_const(sd).kind != NodeKind::NODE_STRUCT || self.mod_ast_ref(sm).ext_agg(sd).is_union {
            if emit {
                let ts = self.type_str(st);
                self.errors.emit_span(
                    dc::FIELDS_ITERATES_STRUCT_TUPLE_UNION_TYPE,
                    at,
                    format("Reflect::fields_of requires a struct or tuple type; '{}' is not a struct", ts.as_str()),
                );
            }
            return false;
        }
        if self.mod_ast_ref(sm).ext_agg(sd).is_generative {
            let gi = self.tc_gen_expand(st, at, emit);
            if gi < 0 || !self.gen_infos[gi as usize].ok {
                return false;
            }
            let nf = self.gen_infos[gi as usize].fields.len();
            for i in 0..nf {
                let gf = self.gen_infos[gi as usize].fields.at(i);
                out.push(
                    GenBinder {
                        module: 0,
                        for_node: NODE_NONE,
                        name: gf.name.clone(),
                        ty: gf.ty,
                        vis: gf.vis,
                        owner_mod: pick(gf.src_vis <= gf.tmpl_vis, gf.src_mod, gf.tmpl_mod),
                        src_node: gf.src_node,
                        index: i as u32,
                    },
                );
            }
            return true;
        }
        let is_tuple = self.mod_ast_ref(sm).ext_agg(sd).is_tuple;
        let ms = self.mod_ast_ref(sm).ext(sd).aggregate.members;
        let mut idx: u32 = 0;
        for i in 0..ms.len {
            let mid = self.mod_ast_ref(sm).list(ms)[i as usize];
            let mn = *self.mod_ast_ref(sm).at_const(mid);
            if is_tuple {
                let ft = self.subst_type(self.lower_type_in(sm, mid), &sgp[0], &sga[0], sgn);
                out.push(
                    GenBinder {
                        module: 0,
                        for_node: NODE_NONE,
                        name: format("_{}", idx),
                        ty: ft,
                        vis: VIS_PUB,
                        owner_mod: sm,
                        src_node: NODE_NONE,
                        index: idx,
                    },
                );
                idx += 1;
            } else if mn.kind == NodeKind::NODE_FIELD {
                let nsp = self.mod_ast_ref(sm).at_const(mn.as_data.field.name).as_data.name.text;
                let nm = self.mod_src(sm).slice(nsp.start as usize, nsp.end as usize);
                let ft = self.subst_type(self.decl_type_in(sm, mid), &sgp[0], &sga[0], sgn);
                out.push(
                    GenBinder {
                        module: 0,
                        for_node: NODE_NONE,
                        name: String::from(nm),
                        ty: ft,
                        vis: mn.as_data.field.vis,
                        owner_mod: sm,
                        src_node: mid,
                        index: idx,
                    },
                );
                idx += 1;
            }
        }
        return true;
    }

    fn tc_gen_has_custom_attr(self: &mut Self, dm: ModuleId, node: NodeId, want_ty: TypeId) bool {
        if node == NODE_NONE || untyped(want_ty) {
            return false;
        }
        let nca = self.mod_ast_ref(dm).custom_attrs.len();
        for i in 0..nca {
            let ca = *self.mod_ast_ref(dm).custom_attrs.at(i);
            if ca.owner != node {
                continue;
            }
            let ty_node = self.mod_ast_ref(dm).at_const(ca.expr).as_data.struct_initializer.ty;
            self.st_nocache += 1;
            let cty = self.lower_foreign_type(dm, ty_node);
            self.st_nocache -= 1;
            if !untyped(cty) && same_concrete_type(self.pkg(), self.cur_module(), cty, self.cur_module(), want_ty) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn tc_check_attr_type_arg(self: &mut Self, at: TypeId, sp: tok::Span) bool {
        if untyped(at) {
            return false;
        }
        let y = *self.type_at(at);
        if y.kind == TypeKind::TYPE_GENERIC {
            return true;
        }
        let mut am: ModuleId = 0;
        let mut ad = NODE_NONE;
        if !self.aggregate_decl(at, &mut am, &mut ad) || self.mod_ast_ref(am).at_const(ad).kind != NodeKind::NODE_STRUCT || self.tc_attr(
            am,
            ad,
            AttrKind::ATTR_ATTRIBUTE,
        ) == null {
            let ts = self.type_str(at);
            self.errors.emit_span(
                dc::MISPLACED_ATTRIBUTE,
                sp,
                format("'{}' is not a custom attribute; mark its struct with '@attribute'", ts.as_str()),
            );
            return false;
        }
        return true;
    }

    pub(module) fn tc_option_type(self: &mut Self, elem: TypeId) TypeId {
        if self.ph_option.node == NODE_NONE {
            return TYPE_ERROR;
        }
        let a1 = [elem];
        let om = self.ph_option.mid;
        let on = self.ph_option.node;
        return self.ast_mut().intern_instance(om, on, a1[0..1]);
    }

    pub(module) fn tc_custom_attrs(self: &mut Self, owner: NodeId) {
        let nca = self.ast_ref().custom_attrs.len();
        if nca == 0 {
            return;
        }
        let mut seen_tys = Vector::<TypeId>::new();
        for i in 0..nca {
            let ca = *self.ast_ref().custom_attrs.at(i);
            if ca.owner != owner {
                continue;
            }
            let ctx0 = self.ct_ctx;
            self.ct_ctx = "custom attribute argument";
            let aty = self.check_expr(ca.expr);
            self.ct_ctx = ctx0;
            if untyped(aty) {
                continue;
            }
            let mut am: ModuleId = 0;
            let mut ad = NODE_NONE;
            let has_schema = self.aggregate_decl(aty, &mut am, &mut ad) && self.mod_ast_ref(am).at_const(ad).kind == NodeKind::NODE_STRUCT && self.tc_attr(
                am,
                ad,
                AttrKind::ATTR_ATTRIBUTE,
            ) != null;
            if !has_schema {
                let ts = self.type_str(aty);
                self.errors.emit_span(
                    dc::MISPLACED_ATTRIBUTE,
                    ca.path_span,
                    format("'{}' is not a custom attribute; mark its struct with '@attribute'", ts.as_str()),
                );
                continue;
            }
            let ts = self.type_str(aty);
            if self.tc_ty_no_const(aty, 0) || !self.tc_copy_marker(aty, 0) {
                self.errors.emit_span(
                    dc::MISPLACED_ATTRIBUTE,
                    ca.span,
                    format("custom attribute '@{}' must be 'Copy' and compile-time constructible", ts.as_str()),
                );
                continue;
            }
            let schema_arg = unsafe (*self.tc_attr(am, ad, AttrKind::ATTR_ATTRIBUTE)).arg;
            if (schema_arg & 1u32 << ca.owner_kind as u32) == 0 {
                self.errors.emit_span(
                    dc::MISPLACED_ATTRIBUTE,
                    ca.span,
                    format("attribute '@{}' cannot be applied to a {}", ts.as_str(), attr_target_name(ca.owner_kind)),
                );
            }
            if (schema_arg & ATTR_FLAG_REPEATABLE) == 0 {
                let mut dup = false;
                for k in 0..seen_tys.len() {
                    if same_concrete_type(self.pkg(), self.cur_module(), seen_tys[k], self.cur_module(), aty) {
                        dup = true;
                        break;
                    }
                }
                if dup {
                    self.errors.emit_span(
                        dc::DUPLICATE_ATTRIBUTE,
                        ca.span,
                        format(
                            "duplicate attribute '@{}'; add 'repeatable = true' to its '@attribute' declaration to allow repeats",
                            ts.as_str(),
                        ),
                    );
                }
            }
            seen_tys.push(aty);
            let okind = self.ast_ref().at_const(owner).kind;
            if okind == NodeKind::NODE_STRUCT || okind == NodeKind::NODE_ENUM {
                let agg = self.ast_ref().ext_agg(owner);
                if agg.generics.len == 0 && !agg.is_generative {
                    let cm9 = self.cur_module();
                    let tk = pick(okind == NodeKind::NODE_STRUCT, TypeKind::TYPE_STRUCT, TypeKind::TYPE_ENUM);
                    let oty = self.ast_mut().intern_type(Ty { kind: tk, module: cm9, as_data: TyAs { decl: owner } });
                    self.ast_mut().custom_attrs.index_mut(i).owner_ty = oty;
                }
            }
            if self.cir() != null && self.ast_ref().type_concrete(aty) {
                self.eng_hold(true);
                let m = self.cur_module();
                self.ev_err = false;
                let sr = self.ev_static(m, ca.expr);
                if !sr.ok && !self.ev_err {
                    if self.cir_mut().trap_get().len() != 0 {
                        self.errors.emit_span(
                            dc::ATTRIBUTE_ARGUMENT_CANNOT_EVALUATED_COMPILE_TIME,
                            ca.span,
                            format(
                                "custom attribute '@{}' cannot be evaluated at compile time: {}",
                                ts.as_str(),
                                self.cir_mut().trap_detail(),
                            ),
                        );
                    } else {
                        self.errors.emit_span(
                            dc::ATTRIBUTE_ARGUMENT_CANNOT_EVALUATED_COMPILE_TIME,
                            ca.span,
                            format(
                                "custom attribute '@{}' arguments must be compile-time constant expressions",
                                ts.as_str(),
                            ),
                        );
                    }
                }
                self.eng_hold(false);
            }
        }
    }

    const fn tc_gen_meta_lookup(self: &Self, dm: ModuleId, node: NodeId, key: str, out_ma: &mut MetaAttr) bool {
        if node == NODE_NONE {
            return false;
        }
        let da = self.mod_ast_ref(dm);
        let dsrc = self.mod_src(dm);
        for i in 0..da.metas.len() {
            let m2 = *da.metas.at(i);
            if m2.owner == node && dsrc.slice(m2.key.start as usize, m2.key.end as usize) == key {
                *out_ma = m2;
                return true;
            }
        }
        return false;
    }

    /// Evaluate a compile-time expression inside a generative struct/extend clause (`if`, field-name
    /// string concatenation, or const-generic comparison) under parameter binding `(gp, ga)[0..gn]`.
    pub(package) fn tc_gen_eval(self: &mut Self, om: ModuleId, id: NodeId, gp: *const DefId, ga: *const TypeId, gn: i32) GenVal {
        let err = GenVal { kind: 0, b: false, i: 0, s: String::new() };
        if id == NODE_NONE {
            return err;
        }
        let nd = *self.mod_ast_ref(om).at_const(id);
        let src = self.mod_src(om);
        switch nd.kind {
            NODE_LITERAL => {
                let tt = nd.as_literal().token_type;
                if tt == TokenType::True || tt == TokenType::False {
                    return GenVal::bv(tt == TokenType::True);
                }
                if tt == TokenType::IntegerLiteral {
                    let mut mag: u64 = 0;
                    if self.lit_mag_in(om, id, &mut mag) {
                        return GenVal::iv(mag as i64);
                    }
                    return err;
                }
                if tt == TokenType::StringLiteral || tt == TokenType::RawStringLiteral {
                    let sp = nd.span;
                    let s = if sp.end >= sp.start + 2 {
                        String::from(src.slice((sp.start + 1) as usize, (sp.end - 1) as usize))
                    } else {
                        String::new()
                    };
                    return GenVal::sv(s);
                }
                return err;
            },
            NODE_IDENTIFIER => {
                let d = self.mod_ast_ref(om).resolution_def(id);
                if d.node != NODE_NONE {
                    for k in 0..gn {
                        let p = unsafe gp[k as usize];
                        if p.module == d.module && p.node == d.node {
                            let y = *self.type_at(unsafe ga[k as usize]);
                            if y.kind == TypeKind::TYPE_CONST {
                                return GenVal::iv(y.as_data.value);
                            }
                        }
                    }
                }
                return err;
            },
            NODE_UNARY => {
                let u = nd.as_unary();
                let v = self.tc_gen_eval(om, u.operand, gp, ga, gn);
                if u.op == TokenType::Bang && v.kind == 1 {
                    return GenVal::bv(!v.b);
                }
                if u.op == TokenType::Minus && v.kind == 2 {
                    return GenVal::iv(-v.i);
                }
                return err;
            },
            NODE_BINARY => {
                let b = nd.as_binary();
                let l = self.tc_gen_eval(om, b.left, gp, ga, gn);
                if l.kind == 0 {
                    return err;
                }
                if b.op == TokenType::AmpersandAmpersand && l.kind == 1 {
                    return if !l.b {
                        GenVal::bv(false)
                    } else {
                        self.tc_gen_eval(om, b.right, gp, ga, gn)
                    };
                }
                if b.op == TokenType::PipePipe && l.kind == 1 {
                    return if l.b {
                        GenVal::bv(true)
                    } else {
                        self.tc_gen_eval(om, b.right, gp, ga, gn)
                    };
                }
                let r = self.tc_gen_eval(om, b.right, gp, ga, gn);
                if r.kind == 0 || l.kind != r.kind {
                    return err;
                }
                if b.op == TokenType::EqualEqual || b.op == TokenType::BangEqual {
                    let eq = if l.kind == 1 {
                        l.b == r.b
                    } else if l.kind == 2 {
                        l.i == r.i
                    } else {
                        l.s.as_str() == r.s.as_str()
                    };
                    return GenVal::bv(pick(b.op == TokenType::EqualEqual, eq, !eq));
                }
                if l.kind == 2 {
                    switch b.op {
                        LessThan => {
                            return GenVal::bv(l.i < r.i);
                        },
                        LessThanEqual => {
                            return GenVal::bv(l.i <= r.i);
                        },
                        GreaterThan => {
                            return GenVal::bv(l.i > r.i);
                        },
                        GreaterThanEqual => {
                            return GenVal::bv(l.i >= r.i);
                        },
                        Plus => {
                            return GenVal::iv(l.i + r.i);
                        },
                        Minus => {
                            return GenVal::iv(l.i - r.i);
                        },
                        Star => {
                            return GenVal::iv(l.i * r.i);
                        },
                        Slash => {
                            if r.i != 0 {
                                return GenVal::iv(l.i / r.i);
                            }
                        },
                        Percent => {
                            if r.i != 0 {
                                return GenVal::iv(l.i % r.i);
                            }
                        },
                        _ => {},
                    }
                }
                return err;
            },
            NODE_MEMBER => {
                let md = nd.as_member();
                if md.path {
                    return err;
                }
                let bi = self.tc_gen_binder_idx(om, md.object);
                if bi < 0 {
                    return err;
                }
                let msp = self.mod_ast_ref(om).at_const(md.member).as_data.name.text;
                let mname = src.slice(msp.start as usize, msp.end as usize);
                if mname == "name" {
                    return GenVal::sv(self.gen_binders.at(bi as usize).name.clone());
                }
                if mname == "index" {
                    return GenVal::iv(self.gen_binders.at(bi as usize).index);
                }
                if mname == "is_pub" {
                    return GenVal::bv(self.gen_binders.at(bi as usize).vis == VIS_PUB);
                }
                if mname == "size" {
                    let sz = self.tc_gen_type_size(self.gen_binders.at(bi as usize).ty, false);
                    if sz >= 0 {
                        return GenVal::iv(sz);
                    }
                }
                return err;
            },
            NODE_CALL => {
                let cd = nd.as_data.call;
                let cn = *self.mod_ast_ref(om).at_const(cd.callee);
                if cn.kind != NodeKind::NODE_MEMBER || cn.as_member().path {
                    return err;
                }
                let bi = self.tc_gen_binder_idx(om, cn.as_data.member.object);
                if bi < 0 {
                    return err;
                }
                let msp = self.mod_ast_ref(om).at_const(cn.as_data.member.member).as_data.name.text;
                let mname = src.slice(msp.start as usize, msp.end as usize);
                let bm = self.gen_binders.at(bi as usize).owner_mod;
                let bn = self.gen_binders.at(bi as usize).src_node;
                if mname == "has_attr" && cd.args.len == 0 && cn.as_data.member.targs.len == 1 {
                    let ta0 = self.mod_ast_ref(om).list(cn.as_data.member.targs)[0];
                    self.st_nocache += 1;
                    let raw = self.lower_foreign_type(om, ta0);
                    self.st_nocache -= 1;
                    let want_ty = self.subst_type(raw, gp, ga, gn);
                    return GenVal::bv(self.tc_gen_has_custom_attr(bm, bn, want_ty));
                }
                if cd.args.len != 1 {
                    return err;
                }
                let a0 = self.mod_ast_ref(om).list(cd.args)[0];
                let a0n = *self.mod_ast_ref(om).at_const(a0);
                if a0n.kind != NodeKind::NODE_LITERAL || a0n.span.end < a0n.span.start + 2 {
                    return err;
                }
                let key = src.slice((a0n.span.start + 1) as usize, (a0n.span.end - 1) as usize);
                let mut ma = MetaAttr {
                    owner: NODE_NONE,
                    vkind: 0,
                    ival: 0,
                    key: tok::Span::empty(),
                    vspan: tok::Span::empty(),
                };
                let found = self.tc_gen_meta_lookup(bm, bn, key, &mut ma);
                if mname == "has_meta" {
                    return GenVal::bv(found);
                }
                if mname == "meta_bool" {
                    return GenVal::bv(found && ma.vkind == 0 && ma.ival != 0);
                }
                if mname == "meta_int" {
                    return GenVal::iv(pick(found && ma.vkind == 1, ma.ival, 0i64));
                }
                if mname == "meta_str" {
                    let sv = if found && ma.vkind == 2 {
                        let bsrc = self.mod_src(bm);
                        String::from(bsrc.slice(ma.vspan.start as usize, ma.vspan.end as usize))
                    } else {
                        String::new()
                    };
                    return GenVal::sv(sv);
                }
                return err;
            },
            NODE_SIZEOF | NODE_ALIGNOF => {
                let tn = nd.as_data.single.value;
                self.st_nocache += 1;
                let raw = self.lower_foreign_type(om, tn);
                self.st_nocache -= 1;
                let ty = self.subst_type(raw, gp, ga, gn);
                let sz = self.tc_gen_type_size(ty, nd.kind == NodeKind::NODE_ALIGNOF);
                if sz >= 0 {
                    return GenVal::iv(sz);
                }
                return err;
            },
            _ => {
                return err;
            },
        }
    }

    fn tc_gen_eval_bool(
        self: &mut Self,
        om: ModuleId,
        cond: NodeId,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        at: tok::Span,
        emit: bool,
        ok: &mut bool,
    ) bool {
        let v = self.tc_gen_eval(om, cond, gp, ga, gn);
        if v.kind != 1 {
            if emit {
                self.errors.emit_span(
                    dc::FIELDS_V_VARIANTS_E_ONLY_VALID,
                    at,
                    format("'if' condition inside struct 'inline for' must be a compile-time bool over field metadata"),
                );
            }
            *ok = false;
            return false;
        }
        return v.b;
    }

    fn tc_gen_expand_if(
        self: &mut Self,
        om: ModuleId,
        id: NodeId,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        at: tok::Span,
        emit: bool,
        out: &mut Vector<GenFieldInfo>,
        ok: &mut bool,
    ) {
        let ifs = self.mod_ast_ref(om).at_const(id).as_data.if_stmt;
        if self.tc_gen_eval_bool(om, ifs.condition, gp, ga, gn, at, emit, ok) {
            if ifs.then_branch != NODE_NONE {
                let stmts = self.mod_ast_ref(om).at_const(ifs.then_branch).as_data.block.statements;
                self.tc_gen_expand_list(om, stmts, gp, ga, gn, at, emit, out, ok);
            }
        } else if ifs.else_branch != NODE_NONE {
            if self.mod_ast_ref(om).at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.tc_gen_expand_if(om, ifs.else_branch, gp, ga, gn, at, emit, out, ok);
            } else {
                let stmts = self.mod_ast_ref(om).at_const(ifs.else_branch).as_data.block.statements;
                self.tc_gen_expand_list(om, stmts, gp, ga, gn, at, emit, out, ok);
            }
        }
    }

    fn tc_gen_expand_list(
        self: &mut Self,
        om: ModuleId,
        list: NodeList,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        at: tok::Span,
        emit: bool,
        out: &mut Vector<GenFieldInfo>,
        ok: &mut bool,
    ) {
        for i in 0..list.len {
            let mid = self.mod_ast_ref(om).list(list)[i as usize];
            let mn = *self.mod_ast_ref(om).at_const(mid);
            if mn.kind == NodeKind::NODE_FIELD {
                let fld = mn.as_data.field;
                let mut fname = String::new();
                let mut src_mod = om;
                let mut src_vis = VIS_PUB;
                let mut src_node = NODE_NONE;
                let mut src_ty = TYPE_NONE;
                let mut for_node = NODE_NONE;
                if self.mod_ast_ref(om).at_const(fld.name).kind == NodeKind::NODE_FIELD_NAME {
                    let b = self.mod_ast_ref(om).at_const(fld.name).as_data.single.value;
                    let bi = self.tc_gen_binder_idx(om, b);
                    if bi < 0 {
                        if emit {
                            self.errors.emit_span(
                                dc::FIELD_BINDER_ONLY_USED_THROUGH_NAME,
                                at,
                                format("'.name' is only valid inside a struct 'inline for'"),
                            );
                        }
                        *ok = false;
                        continue;
                    }
                    let gb = self.gen_binders.at(bi as usize);
                    fname = gb.name.clone();
                    src_mod = gb.owner_mod;
                    src_vis = gb.vis;
                    src_node = gb.src_node;
                    src_ty = gb.ty;
                    for_node = gb.for_node;
                } else {
                    let nsp = self.mod_ast_ref(om).at_const(fld.name).as_data.name.text;
                    fname = String::from(self.mod_src(om).slice(nsp.start as usize, nsp.end as usize));
                    if self.gen_binders.len() != 0 {
                        let gb = self.gen_binders.at(self.gen_binders.len() - 1);
                        src_ty = gb.ty;
                        for_node = gb.for_node;
                    }
                }
                self.st_nocache += 1;
                let raw_ty = self.lower_foreign_type(om, fld.ty);
                self.st_nocache -= 1;
                let fty = self.subst_type(raw_ty, gp, ga, gn);
                let mut dup = false;
                for k in 0..out.len() {
                    if out.at(k).name.as_str() == fname.as_str() {
                        dup = true;
                        break;
                    }
                }
                if dup {
                    if emit {
                        self.errors.emit_span(
                            dc::DUPLICATE_DEFINITION,
                            at,
                            format("duplicate field '{}' in generative struct expansion", fname.as_str()),
                        );
                    }
                    *ok = false;
                    continue;
                }
                if emit && fty != TYPE_NONE && fty != TYPE_ERROR && self.tc_attr(om, mid, AttrKind::ATTR_OWNED) != null && self.type_at(
                    fty,
                ).kind != TypeKind::TYPE_POINTER {
                    self.errors.emit_span(
                        dc::OWNED_APPLIES_RAW_POINTER_FIELD,
                        at,
                        format("'@owned' applies to a raw pointer field ('*mut T' or '*const T')"),
                    );
                }
                let eff_vis = pick(fld.vis < src_vis, fld.vis, src_vis);
                out.push(
                    GenFieldInfo {
                        name: fname,
                        ty: fty,
                        vis: eff_vis,
                        tmpl_mod: om,
                        tmpl_vis: fld.vis,
                        src_mod: src_mod,
                        src_vis: src_vis,
                        tmpl_node: mid,
                        src_node: src_node,
                        src_ty: src_ty,
                        for_node: for_node,
                        index: 0,
                    },
                );
            } else if mn.kind == NodeKind::NODE_FIELD_FOR {
                let fd = self.mod_ast_ref(om).ext_for(mid);
                let targ = self.tc_gen_fields_of_targ(om, fd.iterable, emit, at);
                if targ == NODE_NONE {
                    *ok = false;
                    continue;
                }
                self.st_nocache += 1;
                let raw_src = self.lower_foreign_type(om, targ);
                self.st_nocache -= 1;
                let src_ty = self.subst_type(raw_src, gp, ga, gn);
                let mut sfields = Vector::<GenBinder>::new();
                if !self.tc_gen_src_fields(src_ty, at, emit, &mut sfields) {
                    *ok = false;
                    continue;
                }
                for j in 0..sfields.len() {
                    let sf = sfields.at(j);
                    self.gen_binders.push(
                        GenBinder {
                            module: om,
                            for_node: mid,
                            name: sf.name.clone(),
                            ty: sf.ty,
                            vis: sf.vis,
                            owner_mod: sf.owner_mod,
                            src_node: sf.src_node,
                            index: sf.index,
                        },
                    );
                    if fd.body != NODE_NONE {
                        let stmts = self.mod_ast_ref(om).at_const(fd.body).as_data.block.statements;
                        self.tc_gen_expand_list(om, stmts, gp, ga, gn, at, emit, out, ok);
                    }
                    let _ = self.gen_binders.pop();
                }
            } else if mn.kind == NodeKind::NODE_FIELD_IF {
                self.tc_gen_expand_if(om, mid, gp, ga, gn, at, emit, out, ok);
            }
        }
    }

    pub(package) fn tc_gen_expand(self: &mut Self, ty: TypeId, at: tok::Span, emit: bool) i32 {
        if ty == TYPE_NONE || ty == TYPE_ERROR {
            return -1;
        }
        let base = self.strip(ty);
        let y = *self.type_at(base);
        if y.kind == TypeKind::TYPE_INSTANCE && !y.concrete {
            return -1;
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(base, &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            return -1;
        }
        if !self.tc_is_gen_struct(om, od) {
            return -1;
        }
        switch self.gen_cache.get(&base) {
            Some(idx) => {
                return (*idx) as i32;
            },
            None => {},
        }
        for i in 0..self.gen_busy.len() {
            if self.gen_busy[i] == base || self.gen_busy.len() >= 16 {
                self.gen_cycle = true;
                if emit {
                    let ts = self.type_str(base);
                    self.errors.emit_span(
                        dc::TYPE_EMBEDS_ITSELF_VALUE_SO_WOULD,
                        at,
                        format("recursive generative struct expansion for '{}'", ts.as_str()),
                    );
                    let idx = self.gen_infos.len() as u32;
                    self.gen_infos.push(GenStructInfo { ok: false, fields: Vector::<GenFieldInfo>::new() });
                    self.gen_cache.insert(base, idx);
                    return idx as i32;
                }
                return -2;
            }
        }
        self.gen_busy.push(base);
        let mut fields = Vector::<GenFieldInfo>::new();
        let mut ok = true;
        let members = self.mod_ast_ref(om).ext(od).aggregate.members;
        self.tc_gen_expand_list(om, members, &gp[0], &ga[0], gn, at, emit, &mut fields, &mut ok);
        let _ = self.gen_busy.pop();
        for i in 0..fields.len() {
            fields[i].index = i as u32;
        }
        if !ok && !emit {
            return -1;
        }
        let idx = self.gen_infos.len() as u32;
        self.gen_infos.push(GenStructInfo { ok: ok, fields: fields });
        self.gen_cache.insert(base, idx);
        return idx as i32;
    }

    fn tc_subst_self_ty(self: &mut Self, ty: TypeId, raw_self: TypeId, self_ty: TypeId, depth: i32) TypeId {
        if ty == TYPE_NONE || ty == TYPE_ERROR || raw_self == self_ty || depth > 16 {
            return ty;
        }
        if ty == raw_self {
            return self_ty;
        }
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            let e = self.tc_subst_self_ty(y.as_data.elem, raw_self, self_ty, depth + 1);
            if e == y.as_data.elem {
                return ty;
            }
            let conc = self.ast_ref().type_concrete(e);
            return self.ast_mut().intern_type(
                Ty { kind: y.kind, qualifier: y.qualifier, concrete: conc, module: 0, as_data: TyAs { elem: e } },
            );
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            let e = self.tc_subst_self_ty(y.as_data.arr.elem, raw_self, self_ty, depth + 1);
            if e == y.as_data.arr.elem {
                return ty;
            }
            let conc = self.ast_ref().type_concrete(e);
            return self.ast_mut().intern_type(
                Ty {
                    kind: y.kind,
                    qualifier: y.qualifier,
                    concrete: conc,
                    module: 0,
                    as_data: TyAs { arr: TyArr { elem: e, len: y.as_data.arr.len } },
                },
            );
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_ref().instance(y.as_data.inst);
            let mut args = [TYPE_NONE; 8];
            let mut chg = false;
            for k in 0..it.n {
                let a1 = self.tc_subst_self_ty(it.args[k as usize], raw_self, self_ty, depth + 1);
                if a1 != it.args[k as usize] {
                    chg = true;
                }
                args[k as usize] = a1;
            }
            if !chg {
                return ty;
            }
            return self.ast_mut().intern_instance(it.module, it.decl, args[0..it.n as usize]);
        }
        return ty;
    }

    fn tc_gen_ext_lower_ty(
        self: &mut Self,
        om: ModuleId,
        ty_node: NodeId,
        raw_self: TypeId,
        self_ty: TypeId,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
    ) TypeId {
        if ty_node == NODE_NONE {
            return TYPE_NONE;
        }
        self.st_nocache += 1;
        let raw = self.lower_foreign_type(om, ty_node);
        self.st_nocache -= 1;
        let sub = self.subst_type(raw, gp, ga, gn);
        return self.tc_subst_self_ty(sub, raw_self, self_ty, 0);
    }

    fn tc_gen_ext_expand_if(
        self: &mut Self,
        om: ModuleId,
        ext_node: NodeId,
        raw_self: TypeId,
        self_ty: TypeId,
        id: NodeId,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        at: tok::Span,
        emit: bool,
        out: &mut Vector<GenMethodInfo>,
        ok: &mut bool,
    ) {
        let ifs = self.mod_ast_ref(om).at_const(id).as_data.if_stmt;
        if self.tc_gen_eval_bool(om, ifs.condition, gp, ga, gn, at, emit, ok) {
            if ifs.then_branch != NODE_NONE {
                let stmts = self.mod_ast_ref(om).at_const(ifs.then_branch).as_data.block.statements;
                self.tc_gen_ext_expand_list(om, ext_node, raw_self, self_ty, stmts, gp, ga, gn, true, at, emit, out, ok);
            }
        } else if ifs.else_branch != NODE_NONE {
            if self.mod_ast_ref(om).at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.tc_gen_ext_expand_if(
                    om,
                    ext_node,
                    raw_self,
                    self_ty,
                    ifs.else_branch,
                    gp,
                    ga,
                    gn,
                    at,
                    emit,
                    out,
                    ok,
                );
            } else {
                let stmts = self.mod_ast_ref(om).at_const(ifs.else_branch).as_data.block.statements;
                self.tc_gen_ext_expand_list(om, ext_node, raw_self, self_ty, stmts, gp, ga, gn, true, at, emit, out, ok);
            }
        }
    }

    // Recursively expand a generative `extend` item list (`NODE_FIELD_FOR`/`NODE_FIELD_IF`/methods)
    // for concrete `self_ty`, evaluating compile-time guards and appending materialized `GenMethodInfo`
    // entries into `out`.
    fn tc_gen_ext_expand_list(
        self: &mut Self,
        om: ModuleId,
        ext_node: NodeId,
        raw_self: TypeId,
        self_ty: TypeId,
        list: NodeList,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        in_for: bool,
        at: tok::Span,
        emit: bool,
        out: &mut Vector<GenMethodInfo>,
        ok: &mut bool,
    ) {
        for i in 0..list.len {
            let mid = self.mod_ast_ref(om).list(list)[i as usize];
            let mn = *self.mod_ast_ref(om).at_const(mid);
            if mn.kind == NodeKind::NODE_FUNCTION {
                if !in_for {
                    continue;
                }
                let fd = self.mod_ast_ref(om).ext(mid).function;
                let mut mname = String::new();
                if fd.name != NODE_NONE && self.mod_ast_ref(om).at_const(fd.name).kind == NodeKind::NODE_FIELD_NAME {
                    let b = self.mod_ast_ref(om).at_const(fd.name).as_data.single.value;
                    let bi = self.tc_gen_binder_idx(om, b);
                    if bi < 0 {
                        if emit {
                            self.errors.emit_span(
                                dc::FIELD_BINDER_ONLY_USED_THROUGH_NAME,
                                at,
                                format("'.name' is only valid inside an 'inline for'"),
                            );
                        }
                        *ok = false;
                        continue;
                    }
                    mname = self.gen_binders.at(bi as usize).name.clone();
                } else if fd.name != NODE_NONE {
                    let nsp = self.mod_ast_ref(om).at_const(fd.name).as_data.name.text;
                    mname = String::from(self.mod_src(om).slice(nsp.start as usize, nsp.end as usize));
                }
                let mut dup = false;
                for k in 0..out.len() {
                    if out.at(k).ext_mod == om && out.at(k).ext_node == ext_node && out.at(k).name.as_str() == mname.as_str() {
                        dup = true;
                        break;
                    }
                }
                if dup {
                    if emit {
                        self.errors.emit_span(
                            dc::DUPLICATE_DEFINITION,
                            at,
                            format("duplicate method '{}' in generative 'extend' expansion", mname.as_str()),
                        );
                    }
                    *ok = false;
                    continue;
                }
                let mut ptys = Vector::<TypeId>::with_capacity(fd.params.len as usize);
                let mut has_self = false;
                let mut self_kind: u8 = 0;
                for pi in 0..fd.params.len {
                    let pid = self.mod_ast_ref(om).list(fd.params)[pi as usize];
                    let pr = self.mod_ast_ref(om).at_const(pid).as_parameter();
                    let pty = self.tc_gen_ext_lower_ty(om, pr.ty, raw_self, self_ty, gp, ga, gn);
                    if pi == 0 && pr.name != NODE_NONE && span_is(
                        self.mod_src(om),
                        self.mod_ast_ref(om).at_const(pr.name).as_data.name.text,
                        "self",
                    ) {
                        has_self = true;
                        let py = if pty != TYPE_NONE {
                            *self.type_at(pty)
                        } else {
                            Ty {}
                        };
                        if py.kind == TypeKind::TYPE_REFERENCE {
                            self_kind = pick(py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8, 3, 2);
                        } else if py.kind == TypeKind::TYPE_POINTER {
                            self_kind = pick(py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8, 5, 4);
                        } else {
                            self_kind = 1;
                        }
                    }
                    ptys.push(pty);
                }
                let ret_ty = if fd.returns.len == 0 {
                    Ast::builtin(BuiltinType::BT_VOID)
                } else if fd.returns.len == 1 {
                    let r0 = self.mod_ast_ref(om).list(fd.returns)[0];
                    let rtn = if self.mod_ast_ref(om).at_const(r0).kind == NodeKind::NODE_PARAMETER {
                        self.mod_ast_ref(om).at_const(r0).as_data.parameter.ty
                    } else {
                        r0
                    };
                    self.tc_gen_ext_lower_ty(om, rtn, raw_self, self_ty, gp, ga, gn)
                } else {
                    let mut rts = Vector::<TypeId>::with_capacity(fd.returns.len as usize);
                    for ri in 0..fd.returns.len {
                        let r0 = self.mod_ast_ref(om).list(fd.returns)[ri as usize];
                        let rtn = if self.mod_ast_ref(om).at_const(r0).kind == NodeKind::NODE_PARAMETER {
                            self.mod_ast_ref(om).at_const(r0).as_data.parameter.ty
                        } else {
                            r0
                        };
                        rts.push(self.tc_gen_ext_lower_ty(om, rtn, raw_self, self_ty, gp, ga, gn));
                    }
                    self.prelude_tuple_type(&rts)
                };
                out.push(
                    GenMethodInfo {
                        name: mname,
                        ext_mod: om,
                        ext_node: ext_node,
                        tmpl_fn: mid,
                        vis: fd.vis,
                        has_self: has_self,
                        self_kind: self_kind,
                        param_tys: ptys,
                        ret_ty: ret_ty,
                    },
                );
            } else if mn.kind == NodeKind::NODE_FIELD_FOR {
                let fd = self.mod_ast_ref(om).ext_for(mid);
                let targ = self.tc_gen_fields_of_targ(om, fd.iterable, emit, at);
                if targ == NODE_NONE {
                    *ok = false;
                    continue;
                }
                self.st_nocache += 1;
                let raw_src = self.lower_foreign_type(om, targ);
                self.st_nocache -= 1;
                let src_ty = self.tc_subst_self_ty(self.subst_type(raw_src, gp, ga, gn), raw_self, self_ty, 0);
                let mut sfields = Vector::<GenBinder>::new();
                if !self.tc_gen_src_fields(src_ty, at, emit, &mut sfields) {
                    *ok = false;
                    continue;
                }
                for j in 0..sfields.len() {
                    let sf = sfields.at(j);
                    self.gen_binders.push(
                        GenBinder {
                            module: om,
                            for_node: mid,
                            name: sf.name.clone(),
                            ty: sf.ty,
                            vis: sf.vis,
                            owner_mod: sf.owner_mod,
                            src_node: sf.src_node,
                            index: sf.index,
                        },
                    );
                    if fd.body != NODE_NONE {
                        let stmts = self.mod_ast_ref(om).at_const(fd.body).as_data.block.statements;
                        self.tc_gen_ext_expand_list(
                            om,
                            ext_node,
                            raw_self,
                            self_ty,
                            stmts,
                            gp,
                            ga,
                            gn,
                            true,
                            at,
                            emit,
                            out,
                            ok,
                        );
                    }
                    let _ = self.gen_binders.pop();
                }
            } else if mn.kind == NodeKind::NODE_FIELD_IF {
                self.tc_gen_ext_expand_if(om, ext_node, raw_self, self_ty, mid, gp, ga, gn, at, emit, out, ok);
            }
        }
    }

    pub(package) fn tc_gen_ext_expand(self: &mut Self, ty: TypeId, at: tok::Span, emit: bool) i32 {
        if !self.has_gen_syntax || ty == TYPE_NONE || ty == TYPE_ERROR {
            return -1;
        }
        let base = self.strip(ty);
        let y = *self.type_at(base);
        if y.kind == TypeKind::TYPE_INSTANCE && !y.concrete {
            return -1;
        }
        switch self.gen_ext_cache.get(&base) {
            Some(idx) => {
                return (*idx) as i32;
            },
            None => {},
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut _gp = Defs8 {};
        let mut _ga = Tys8 {};
        let mut _gn: i32 = 0;
        if !self.aggregate_of(base, &mut om, &mut od, &mut _gp, &mut _ga, &mut _gn) {
            return -1;
        }
        let mut gen_exts = Vector::<DefId>::new();
        let mut c = self.ext_begin(om, od);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            if self.mod_ast_ref(e.module).ext_extend(e.node).is_generative {
                gen_exts.push(e);
            }
        }
        if gen_exts.len() == 0 {
            return -1;
        }
        let raw_self = self.named_type_of(om, od);
        let mut methods = Vector::<GenMethodInfo>::new();
        let mut ok = true;
        let saved_self = self.current_self;
        let saved_ext = self.current_extend;
        for ei in 0..gen_exts.len() {
            let e = *gen_exts.at(ei);
            let gens = self.mod_ast_ref(e.module).ext(e.node).extend_def.generics;
            let mut egp = Defs8 {};
            let mut ega = Tys8 {};
            let mut egn: i32 = 0;
            if gens.len != 0 {
                let en = self.tc_ext_bind(e.module, e.node, base, &mut ega);
                if en < 0 {
                    continue;
                }
                egn = pick(en < 8, en, 8);
                for k in 0..egn {
                    egp[k as usize] = DefId {
                        module: e.module,
                        node: self.mod_ast_ref(e.module).list(gens)[k as usize],
                    };
                }
            } else if _gn != 0 {
                let mut ea = Tys8 {};
                if self.tc_ext_args(e.module, e.node, &_ga, _gn, &mut ea) < 0 {
                    continue;
                }
            }
            self.current_self = od;
            self.current_extend = e.node;
            let items = self.mod_ast_ref(e.module).ext(e.node).extend_def.items;
            self.tc_gen_ext_expand_list(
                e.module,
                e.node,
                raw_self,
                base,
                items,
                &egp[0],
                &ega[0],
                egn,
                false,
                at,
                emit,
                &mut methods,
                &mut ok,
            );
        }
        self.current_self = saved_self;
        self.current_extend = saved_ext;
        let idx = self.gen_ext_infos.len() as u32;
        self.gen_ext_infos.push(GenExtInfo { ok: ok, methods: methods });
        self.gen_ext_cache.insert(base, idx);
        return idx as i32;
    }

    pub(module) fn tc_gen_ext_lookup(self: &mut Self, base: TypeId, mname: NodeId, name: tok::Span, is_dot: bool) TypeId {
        if !self.has_gen_syntax {
            return TYPE_NONE;
        }
        let gi = self.tc_gen_ext_expand(base, name, true);
        if gi < 0 {
            return TYPE_NONE;
        }
        let ms = self.source.slice(name.start as usize, name.end as usize);
        let nm = self.gen_ext_infos[gi as usize].methods.len();
        let mut hit: i32 = -1;
        for k in 0..nm {
            let gm = self.gen_ext_infos[gi as usize].methods.at(k);
            if gm.name.as_str() == ms && self.member_seen(gm.ext_mod, gm.ext_node, gm.vis) {
                if !is_dot || gm.has_self {
                    hit = k as i32;
                    break;
                }
            }
        }
        if hit < 0 {
            return TYPE_NONE;
        }
        let gm = self.gen_ext_infos[gi as usize].methods.at(hit as usize);
        let ext_mod = gm.ext_mod;
        let ext_node = gm.ext_node;
        let tmpl_fn = gm.tmpl_fn;
        let stripped = self.strip(base);
        self.ast_mut().set_resolution_def(mname, DefId { module: ext_mod, node: tmpl_fn });
        self.ast_mut().gen_method_refs.push(
            GenMethodRef {
                node: mname,
                call_node: NODE_NONE,
                inst_ty: stripped,
                ext_mod: ext_mod,
                ext_node: ext_node,
                tmpl_fn: tmpl_fn,
            },
        );
        self.gen_method_hit_info = gi;
        self.gen_method_hit_idx = hit;
        self.gen_method_hit_node = mname;
        return self.decl_type_in(ext_mod, tmpl_fn);
    }

    pub(module) fn tc_check_gen_method_call(
        self: &mut Self,
        id: NodeId,
        callee_id: NodeId,
        cmem: NodeId,
        gi: i32,
        hit_idx: i32,
        args: NodeList,
    ) TypeId {
        let sp = self.ast_ref().at_const(id).span;
        let ext_mod = self.gen_ext_infos[gi as usize].methods.at(hit_idx as usize).ext_mod;
        let tmpl_fn = self.gen_ext_infos[gi as usize].methods.at(hit_idx as usize).tmpl_fn;
        let has_self = self.gen_ext_infos[gi as usize].methods.at(hit_idx as usize).has_self;
        let self_kind = self.gen_ext_infos[gi as usize].methods.at(hit_idx as usize).self_kind;
        let ret_ty = self.gen_ext_infos[gi as usize].methods.at(hit_idx as usize).ret_ty;
        let nparams = self.gen_ext_infos[gi as usize].methods.at(hit_idx as usize).param_tys.len();
        let mut ptys = Vector::<TypeId>::with_capacity(nparams);
        for k in 0..nparams {
            ptys.push(self.gen_ext_infos[gi as usize].methods.at(hit_idx as usize).param_tys[k]);
        }
        if self.mod_ast_ref(ext_mod).ext(tmpl_fn).function.is_unsafe() && self.tc_needs_unsafe() {
            self.err_unsafe(sp, "calling an unsafe function");
        }
        let cn_path = self.ast_ref().at_const(callee_id).kind == NodeKind::NODE_MEMBER && self.ast_ref().at_const(
            callee_id,
        ).as_member().path;
        let skip: u32 = if !cn_path && has_self {
            1
        } else {
            0
        };
        if skip == 1 && self_kind == 3 {
            let obj = self.ast_ref().at_const(callee_id).as_data.member.object;
            if !self.receiver_mutable(obj) {
                self.errors.emit_span(
                    dc::CANNOT_CALL_MUT_SELF_METHOD_IMMUTABLE,
                    self.ast_ref().at_const(obj).span,
                    format("cannot call a '&mut self' method on an immutable binding (bind it with 'mut')"),
                );
            }
        }
        let expected = nparams as u32 - skip;
        if args.len != expected {
            self.errors.emit_span(
                dc::EXPECTED_ARGUMENT_FOUND,
                sp,
                format("expected {} argument{}, found {}", expected, plural(expected), args.len),
            );
            return ret_ty;
        }
        for k in 0..expected {
            let pt = ptys[(k + skip) as usize];
            let aid = self.ast_ref().list(args)[k as usize];
            let _ = self.check_expr_w(aid, pt);
            if !self.compatible(pt, aid) {
                self.err_mismatch(aid, pt);
            }
        }
        self.ast_mut().set_call_info(id, ext_mod as u64 << 40 | tmpl_fn as u64 << 8 | skip as u64);
        let nrefs = self.ast_ref().gen_method_refs.len();
        let mut ri = nrefs;
        while ri > 0 {
            ri -= 1;
            if self.ast_ref().gen_method_refs.at(ri).node == cmem {
                self.ast_mut().gen_method_refs.index_mut(ri).call_node = id;
                break;
            }
        }
        return ret_ty;
    }

    fn tc_gen_validate_if(self: &mut Self, id: NodeId) {
        let ifs = self.ast_ref().at_const(id).as_data.if_stmt;
        if ifs.then_branch != NODE_NONE {
            self.tc_gen_validate_list(self.ast_ref().at_const(ifs.then_branch).as_data.block.statements, true);
        }
        if ifs.else_branch != NODE_NONE {
            if self.ast_ref().at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.tc_gen_validate_if(ifs.else_branch);
            } else {
                self.tc_gen_validate_list(self.ast_ref().at_const(ifs.else_branch).as_data.block.statements, true);
            }
        }
    }

    pub(module) fn tc_gen_validate_list(self: &mut Self, list: NodeList, in_for: bool) {
        for i in 0..list.len {
            let mid = self.ast_ref().list(list)[i as usize];
            let mn = *self.ast_ref().at_const(mid);
            if mn.kind == NodeKind::NODE_FIELD {
                if !in_for {
                    let ft = self.decl_type(mid);
                    self.tc_no_reg(mn.as_data.field.ty, ft);
                }
            } else if mn.kind == NodeKind::NODE_FIELD_FOR {
                let fd = self.ast_ref().ext_for(mid);
                let sp = self.ast_ref().at_const(fd.iterable).span;
                let _ = self.tc_gen_fields_of_targ(self.cur_module(), fd.iterable, true, sp);
                if fd.body != NODE_NONE {
                    self.tc_gen_validate_list(self.ast_ref().at_const(fd.body).as_data.block.statements, true);
                }
            } else if mn.kind == NodeKind::NODE_FIELD_IF {
                self.tc_gen_validate_if(mid);
            }
        }
    }

    fn tc_gen_struct_fields_of(
        self: &mut Self,
        sty: TypeId,
        smod: ModuleId,
        decl: NodeId,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        is_gen: bool,
        at: tok::Span,
        out: &mut Vector<GenFieldInfo>,
    ) bool {
        if is_gen {
            let gi = self.tc_gen_expand(sty, at, true);
            if gi < 0 || !self.gen_infos[gi as usize].ok {
                return false;
            }
            let nf = self.gen_infos[gi as usize].fields.len();
            for i in 0..nf {
                let gf = self.gen_infos[gi as usize].fields.at(i);
                out.push(
                    GenFieldInfo {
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
            return true;
        }
        let ms = self.mod_ast_ref(smod).ext(decl).aggregate.members;
        let mut idx: u32 = 0;
        for i in 0..ms.len {
            let mid = self.mod_ast_ref(smod).list(ms)[i as usize];
            let mn = *self.mod_ast_ref(smod).at_const(mid);
            if mn.kind != NodeKind::NODE_FIELD {
                continue;
            }
            let nsp = self.mod_ast_ref(smod).at_const(mn.as_data.field.name).as_data.name.text;
            let nm = self.mod_src(smod).slice(nsp.start as usize, nsp.end as usize);
            let ft = self.subst_type(self.decl_type_in(smod, mid), gp, ga, gn);
            out.push(
                GenFieldInfo {
                    name: String::from(nm),
                    ty: ft,
                    vis: mn.as_data.field.vis,
                    tmpl_mod: smod,
                    tmpl_vis: mn.as_data.field.vis,
                    src_mod: smod,
                    src_vis: VIS_PUB,
                    tmpl_node: mid,
                    src_node: mid,
                    src_ty: ft,
                    for_node: NODE_NONE,
                    index: idx,
                },
            );
            idx += 1;
        }
        return true;
    }

    fn tc_gen_init_walk_if(
        self: &mut Self,
        id: NodeId,
        sty: TypeId,
        is_gen: bool,
        targets: &Vector<GenFieldInfo>,
        seen: &mut Vector<bool>,
        in_for: bool,
    ) {
        let ifs = self.ast_ref().at_const(id).as_data.if_stmt;
        let sp = self.ast_ref().at_const(ifs.condition).span;
        let mut ok = true;
        let no_p = Defs8 {};
        let no_a = Tys8 {};
        if self.tc_gen_eval_bool(self.cur_module(), ifs.condition, &no_p[0], &no_a[0], 0, sp, true, &mut ok) {
            if ifs.then_branch != NODE_NONE {
                self.tc_gen_init_walk_list(
                    self.ast_ref().at_const(ifs.then_branch).as_data.block.statements,
                    sty,
                    is_gen,
                    targets,
                    seen,
                    in_for,
                );
            }
        } else if ifs.else_branch != NODE_NONE {
            if self.ast_ref().at_const(ifs.else_branch).kind == NodeKind::NODE_FIELD_IF {
                self.tc_gen_init_walk_if(ifs.else_branch, sty, is_gen, targets, seen, in_for);
            } else {
                self.tc_gen_init_walk_list(
                    self.ast_ref().at_const(ifs.else_branch).as_data.block.statements,
                    sty,
                    is_gen,
                    targets,
                    seen,
                    in_for,
                );
            }
        }
    }

    // Walk a struct-initializer field list that contains generative `for`/`if` field clauses,
    // validating each materialized field against `targets` and tracking duplicate/missing fields in `seen`.
    fn tc_gen_init_walk_list(
        self: &mut Self,
        list: NodeList,
        sty: TypeId,
        is_gen: bool,
        targets: &Vector<GenFieldInfo>,
        seen: &mut Vector<bool>,
        in_for: bool,
    ) {
        let m = self.cur_module();
        for i in 0..list.len {
            let fid = self.ast_ref().list(list)[i as usize];
            let fk = self.ast_ref().at_const(fid).kind;
            if fk == NodeKind::NODE_FIELD_INITIALIZER {
                let fi = self.ast_ref().at_const(fid).as_data.field_initializer;
                let fsp = self.ast_ref().at_const(fi.name).span;
                let mut fname = String::new();
                if self.ast_ref().at_const(fi.name).kind == NodeKind::NODE_FIELD_NAME {
                    let b = self.ast_ref().at_const(fi.name).as_data.single.value;
                    let bi = self.tc_gen_binder_idx(m, b);
                    if bi < 0 {
                        self.errors.emit_span(
                            dc::FIELD_BINDER_ONLY_USED_THROUGH_NAME,
                            fsp,
                            format("'.name' is only valid inside a struct 'inline for'"),
                        );
                        continue;
                    }
                    fname = self.gen_binders.at(bi as usize).name.clone();
                } else {
                    let nsp = self.name_span(fi.name);
                    fname = String::from(self.source.slice(nsp.start as usize, nsp.end as usize));
                }
                let mut hit: i32 = -1;
                for k in 0..targets.len() {
                    if targets.at(k).name.as_str() == fname.as_str() {
                        hit = k as i32;
                        break;
                    }
                }
                if hit < 0 {
                    if !in_for {
                        self.check_expr(fi.value);
                    }
                    let ts = self.type_str(sty);
                    self.errors.emit_span(
                        dc::NO_FIELD,
                        fsp,
                        format("no field '{}' on '{}'", fname.as_str(), ts.as_str()),
                    );
                    continue;
                }
                let gf = targets.at(hit as usize);
                if seen[hit as usize] {
                    self.errors.emit_span(
                        dc::FIELD_INITIALIZED_TWICE,
                        fsp,
                        format("field '{}' is initialized twice", fname.as_str()),
                    );
                }
                seen[hit as usize] = true;
                if !self.vis_seen(gf.tmpl_mod, gf.tmpl_vis) || !self.vis_seen(gf.src_mod, gf.src_vis) {
                    self.errors.emit_span(
                        dc::INACCESSIBLE_FIELD,
                        fsp,
                        format(
                            "field '{}' is {}",
                            fname.as_str(),
                            if gf.vis == VIS_PRIVATE {
                                "private"
                            } else {
                                "not visible here"
                            },
                        ),
                    );
                }
                if !in_for {
                    self.check_expr_w(fi.value, gf.ty);
                    if is_gen {
                        let s_inst = self.strip(sty);
                        self.ast_mut().gen_field_refs.push(
                            GenFieldRef { node: fi.name, inst_ty: s_inst, field_idx: gf.index },
                        );
                    } else {
                        self.ast_mut().set_resolution_def(fi.name, DefId { module: gf.tmpl_mod, node: gf.tmpl_node });
                    }
                    if !self.compatible(gf.ty, fi.value) {
                        self.err_mismatch(fi.value, gf.ty);
                    }
                }
            } else if fk == NodeKind::NODE_FIELD_FOR {
                let fd = self.ast_ref().ext_for(fid);
                let isp = self.ast_ref().at_const(fd.iterable).span;
                let mut src_ty = TYPE_NONE;
                if self.ast_ref().at_const(fd.iterable).kind == NodeKind::NODE_CALL {
                    let cd = self.ast_ref().at_const(fd.iterable).as_data.call;
                    let mut rbare = false;
                    let mut rkind: u8 = 0;
                    let mut targs = NodeList { start: 0, len: 0 };
                    if self.ast_ref().at_const(cd.callee).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                        let spx = self.ast_ref().at_const(cd.callee).as_data.specialization;
                        rkind = self.tc_reflect_callee_in(m, spx.expression, &mut rbare);
                        targs = spx.types;
                    } else {
                        rkind = self.tc_reflect_callee_in(m, cd.callee, &mut rbare);
                    }
                    if rkind == 6 {
                        if rbare && !self.tc_check_reflect_bare("fields_of", isp) {
                            continue;
                        }
                        if targs.len == 1 && cd.args.len == 0 {
                            src_ty = self.resolve_type(self.ast_ref().list(targs)[0]);
                        } else {
                            self.errors.emit_span(
                                dc::TAKES_EXACTLY_ONE_TYPE_ARGUMENT,
                                isp,
                                format("Reflect::fields_of takes exactly one type argument and no values"),
                            );
                            continue;
                        }
                    } else if rkind == 3 {
                        if rbare && !self.tc_check_reflect_bare("fields", isp) {
                            continue;
                        }
                        if cd.args.len != 1 && cd.args.len != 2 {
                            self.errors.emit_span(
                                dc::FIELDS_TAKES_ONE_TWO_REFERENCE_ARGUMENTS,
                                isp,
                                format("Reflect::fields takes one or two arguments"),
                            );
                            continue;
                        }
                        let a0 = self.ast_ref().list(cd.args)[0];
                        let t0 = self.check_expr(a0);
                        if cd.args.len == 2 {
                            let a1 = self.ast_ref().list(cd.args)[1];
                            let _ = self.check_expr(a1);
                        }
                        if t0 != TYPE_NONE && t0 != TYPE_ERROR {
                            src_ty = self.strip(t0);
                        }
                    } else {
                        self.errors.emit_span(
                            dc::FIELDS_V_VARIANTS_E_ONLY_VALID,
                            isp,
                            format(
                                "struct-literal 'inline for' requires 'Reflect::fields_of::<T>()' or 'Reflect::fields(v)'",
                            ),
                        );
                        continue;
                    }
                } else {
                    self.errors.emit_span(
                        dc::FIELDS_V_VARIANTS_E_ONLY_VALID,
                        isp,
                        format(
                            "struct-literal 'inline for' requires 'Reflect::fields_of::<T>()' or 'Reflect::fields(v)'",
                        ),
                    );
                    continue;
                }
                let mut sfields = Vector::<GenBinder>::new();
                if !self.tc_gen_src_fields(src_ty, isp, true, &mut sfields) {
                    continue;
                }
                for j in 0..sfields.len() {
                    let sf = sfields.at(j);
                    self.gen_binders.push(
                        GenBinder {
                            module: m,
                            for_node: fid,
                            name: sf.name.clone(),
                            ty: sf.ty,
                            vis: sf.vis,
                            owner_mod: sf.owner_mod,
                            src_node: sf.src_node,
                            index: sf.index,
                        },
                    );
                    if fd.body != NODE_NONE {
                        self.tc_gen_init_walk_list(
                            self.ast_ref().at_const(fd.body).as_data.block.statements,
                            sty,
                            is_gen,
                            targets,
                            seen,
                            true,
                        );
                    }
                    let _ = self.gen_binders.pop();
                }
            } else if fk == NodeKind::NODE_FIELD_IF {
                self.tc_gen_init_walk_if(fid, sty, is_gen, targets, seen, in_for);
            }
        }
    }

    pub(module) fn check_gen_struct_init(
        self: &mut Self,
        id: NodeId,
        sty: TypeId,
        smod: ModuleId,
        decl: NodeId,
        gp: *const DefId,
        ga: &Tys8,
        gn: i32,
        is_gen: bool,
        has_ff: bool,
        inferred: bool,
    ) TypeId {
        let sp = self.ast_ref().at_const(id).span;
        let fields = self.ast_ref().at_const(id).as_data.struct_initializer.fields;
        if !self.ast_ref().type_concrete(self.strip(sty)) {
            return sty;
        }
        let mut targets = Vector::<GenFieldInfo>::new();
        if !self.tc_gen_struct_fields_of(sty, smod, decl, gp, &ga[0], gn, is_gen, sp, &mut targets) {
            return sty;
        }
        let mut seen = Vector::<bool>::new();
        for _ in 0..targets.len() {
            seen.push(false);
        }
        if has_ff {
            self.tc_gen_init_walk_list(fields, sty, is_gen, &targets, &mut seen, false);
        } else {
            for i in 0..fields.len {
                let fid = self.ast_ref().list(fields)[i as usize];
                let fi = self.ast_ref().at_const(fid).as_data.field_initializer;
                let fname = self.name_span(fi.name);
                let ms = self.source.slice(fname.start as usize, fname.end as usize);
                let mut hit: i32 = -1;
                for k in 0..targets.len() {
                    if targets.at(k).name.as_str() == ms {
                        hit = k as i32;
                        break;
                    }
                }
                let ft = if hit >= 0 {
                    targets.at(hit as usize).ty
                } else {
                    TYPE_NONE
                };
                if !inferred {
                    self.check_expr_w(fi.value, ft);
                }
                if hit < 0 {
                    if !inferred {
                        self.err_no_field(fname, sty);
                    }
                    continue;
                }
                let gf = targets.at(hit as usize);
                if seen[hit as usize] {
                    self.errors.emit_span(
                        dc::FIELD_INITIALIZED_TWICE,
                        fname,
                        format("field '{}' is initialized twice", ms),
                    );
                }
                seen[hit as usize] = true;
                let s_inst = self.strip(sty);
                self.ast_mut().gen_field_refs.push(GenFieldRef { node: fi.name, inst_ty: s_inst, field_idx: gf.index });
                if !self.vis_seen(gf.tmpl_mod, gf.tmpl_vis) || !self.vis_seen(gf.src_mod, gf.src_vis) {
                    self.errors.emit_span(
                        dc::INACCESSIBLE_FIELD,
                        fname,
                        format(
                            "field '{}' is {}",
                            ms,
                            if gf.vis == VIS_PRIVATE {
                                "private"
                            } else {
                                "not visible here"
                            },
                        ),
                    );
                }
                if !self.compatible(ft, fi.value) {
                    self.err_mismatch(fi.value, ft);
                }
            }
        }
        if sty != TYPE_ERROR {
            let zeroable = self.tc_zeroable(smod, decl, ga, gn);
            for k in 0..targets.len() {
                if seen[k] {
                    continue;
                }
                let gf = targets.at(k);
                let vis_ok = self.vis_seen(gf.tmpl_mod, gf.tmpl_vis) && self.vis_seen(gf.src_mod, gf.src_vis);
                if (vis_ok || zeroable) && self.tc_zero_ok(gf.ty, 0) {
                    continue;
                }
                self.errors.emit_span(
                    dc::MISSING_FIELD_OMITTED_FIELD_ZERO_FILLED,
                    sp,
                    format(
                        "missing field '{}': an omitted field is zero-filled, and zero is not a valid value of its type here",
                        gf.name.as_str(),
                    ),
                );
            }
        }
        return sty;
    }
}

extend TypeChecker {
    pub(module) fn tc_attr_exprs(self: &mut Self, owner: NodeId) {
        self.tc_custom_attrs(owner);
        let ks: Slice<'static, AttrKind> = ATTR_EXPR_KINDS;
        for i in 0..ks.len() {
            let arg = if let Some(at) = self.ast_ref().attr_expr_at(owner, i) {
                at.arg
            } else {
                continue;
            };
            let args = attr_expr_args(ks[i] as u8);
            let n = attr_arity(args);
            let mut v: u64 = 0;
            let mut w: [u64; 2] = [0, 0];
            let mut ok = true;
            for k in 0..n {
                let e = if n == 1 {
                    arg
                } else {
                    self.ast_ref().list(self.ast_ref().at_const(arg).as_data.array_literal.elements)[k as usize]
                };
                ok = self.tc_attr_arg(owner, ks[i], e, args >> 4 * k & 15, k, &mut v, &mut w) && ok;
            }
            ok = ok && self.tc_attr_value(owner, ks[i], arg, &mut v, &w);
            self.ast_mut().set_attr_value(owner, ks[i], ok, v, w);
        }
    }

    fn tc_attr_arg(
        self: &mut Self,
        owner: NodeId,
        kind: AttrKind,
        e: NodeId,
        ak: u32,
        k: u32,
        v: &mut u64,
        w: &mut [u64; 2],
    ) bool {
        let sp = self.ast_ref().at_const(e).span;
        if ak == AA_FUNC {
            return self.tc_attr_refines(owner, e, v);
        }
        if ak == AA_PARAM {
            let d = self.ast_ref().resolution_def(e);
            let ps = self.ast_ref().ext(owner).function.params;
            let mut pi: u32 = ps.len;
            for j in 0..ps.len {
                if self.ast_ref().at_const(e).kind == NodeKind::NODE_IDENTIFIER && d.module == self.cur_module() && d.node == self.ast_ref().list(
                    ps,
                )[j as usize] {
                    pi = j;
                }
            }
            if pi == ps.len {
                self.errors.emit_span(
                    dc::NOT_PARAMETER_FUNCTION,
                    sp,
                    format("'{}' is not a parameter of this function", diag::span_str(self.source, sp.start, sp.end)),
                );
                return false;
            }
            let y = *self.type_at(self.decl_type(self.ast_ref().list(ps)[pi as usize]));
            let writes = kind == AttrKind::ATTR_C_WRITES;
            if y.kind != TypeKind::TYPE_POINTER || writes && y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                self.errors.emit_span(
                    dc::PARAMETER_MUST_POINTER,
                    sp,
                    format(
                        "parameter '{}' of '@{}' must be a {} pointer",
                        diag::span_str(self.source, sp.start, sp.end),
                        pick(writes, "writes", "reads"),
                        pick(writes, "'*mut'", "raw"),
                    ),
                );
                return false;
            }
            *v = pi;
            return true;
        }
        if ak == AA_BYTES && self.tc_names_param(owner, e) {
            let ps = self.ast_ref().ext(owner).function.params;
            let ptr = if *v < ps.len as u64 {
                self.ast_ref().list(ps)[(*v) as usize]
            } else {
                NODE_NONE
            };
            if !self.tc_bytes_ok(e, ptr, 0) {
                self.errors.emit_span(
                    dc::BYTE_COUNT_USIZE_CONSTANT_EXPRESSION_OVER,
                    sp,
                    format(
                        "the byte count is a 'usize' constant or an expression over the function's other 'usize' parameters",
                    ),
                );
                return false;
            }
            let ne = self.errors.errors.len();
            let want = Ast::builtin(BuiltinType::BT_USIZE);
            self.check_expr_w(e, want);
            if !self.compatible(want, e) {
                self.err_mismatch(e, want);
            }
            w[1] = 1;
            return self.errors.errors.len() == ne;
        }
        if ak == AA_FEATURES {
            let ne = self.errors.errors.len();
            let t = self.check_expr(e);
            if self.errors.errors.len() != ne {
                return false;
            }
            let fd = switch self.ast_ref().gt_ref() {
                Some(g) => g.cpu_feature,
                None => {
                    return false;
                },
            };
            let y = *self.type_at(t);
            let ok = y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() && y.as_data.arr.len != 0 && self.type_at(
                y.as_data.arr.elem,
            ).kind == TypeKind::TYPE_ENUM && self.type_at(y.as_data.arr.elem).module == fd.module && self.type_at(
                y.as_data.arr.elem,
            ).as_data.decl == fd.node;
            if !ok {
                let tb = self.type_str(t);
                self.errors.emit_span(
                    dc::EXPECTED_NONEMPTY_LIST_CPU_FEATURE_VALUES,
                    sp,
                    format(
                        "expected a nonempty list of 'cpu::Feature' values, e.g. '[cpu::Feature::Simd128]', found '{}'",
                        tb.as_str(),
                    ),
                );
                return false;
            }
            let mut lst = Vector::<u64>::new();
            self.eng_hold(true);
            let cm = self.cur_module();
            let st = self.cir_mut().eval_list(cm, e, &mut lst);
            self.eng_hold(false);
            if st != 0 {
                self.errors.emit_span(
                    dc::ATTRIBUTE_ARGUMENT_CANNOT_EVALUATED_COMPILE_TIME,
                    sp,
                    format("attribute argument cannot be evaluated at compile time"),
                );
                return false;
            }
            for j in 0..lst.len() {
                w[(lst[j] / 64) as usize] |= 1u64 << lst[j] % 64;
            }
            return true;
        }
        let want = if ak == AA_OP {
            let sop = switch self.ast_ref().gt_ref() {
                Some(g) => g.simd_op,
                None => {
                    return false;
                },
            };
            self.named_type_of(sop.module, sop.node)
        } else {
            Ast::builtin(pick(ak == AA_U32, BuiltinType::BT_U32, BuiltinType::BT_USIZE))
        };
        let mut x: i64 = 0;
        if !self.tc_attr_int(e, want, &mut x) {
            return false;
        }
        if k == 0 {
            *v = x as u64;
        } else {
            w[0] = x as u64;
        }
        return true;
    }

    fn tc_attr_refines(self: &mut Self, owner: NodeId, e: NodeId, v: &mut u64) bool {
        let sp = self.ast_ref().at_const(e).span;
        let oc = self.ast_ref().container_of(owner);
        if oc != NODE_NONE {
            let ck = self.ast_ref().at_const(oc).kind;
            if ck == NodeKind::NODE_INTERFACE || ck == NodeKind::NODE_EXTEND && self.ast_ref().ext(oc).extend_def.interface_type != NODE_NONE {
                self.errors.emit_span(
                    dc::INVALID_REFINES_TARGET,
                    sp,
                    String::from_str("a conformance or interface method cannot use '@refines'"),
                );
                return false;
            }
        }
        let en = self.ast_ref().at_const(e);
        let is_path = en.kind == NodeKind::NODE_IDENTIFIER || en.kind == NodeKind::NODE_MEMBER && en.as_member().path;
        let d = if is_path {
            self.ast_ref().resolution_def(e)
        } else {
            DefId { module: 0, node: NODE_NONE }
        };
        if d.node == NODE_NONE || Ast::in_body(d.node) || d.module as usize >= self.pkg().modules.len() || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            self.errors.emit_span(
                dc::INVALID_REFINES_TARGET,
                sp,
                String::from_str("'@refines' expects the name of a function"),
            );
            return false;
        }
        if self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            self.errors.emit_span(
                dc::INVALID_REFINES_TARGET,
                sp,
                String::from_str("'@refines' expects the name of a function"),
            );
            return false;
        }
        if d.module == self.cur_module() && d.node == owner {
            self.errors.emit_span(dc::INVALID_REFINES_TARGET, sp, String::from_str("a function cannot refine itself"));
            return false;
        }
        let tc = self.mod_ast_ref(d.module).container_of(d.node);
        if tc != NODE_NONE && self.mod_ast_ref(d.module).at_const(tc).kind == NodeKind::NODE_INTERFACE {
            self.errors.emit_span(
                dc::INVALID_REFINES_TARGET,
                sp,
                String::from_str("'@refines' target cannot be an interface method"),
            );
            return false;
        }
        let tf = self.mod_ast_ref(d.module).ext(d.node).function;
        if tf.is_lemma() {
            self.errors.emit_span(
                dc::INVALID_REFINES_TARGET,
                sp,
                String::from_str("'@refines' target cannot be a lemma"),
            );
            return false;
        }
        let (cs, ce) = self.mod_ast_ref(d.module).contracts_of(d.node);
        let mut has_contract = false;
        for j in cs..ce {
            let ck = self.mod_ast_ref(d.module).contracts.at(j as usize).kind;
            if ck == CT_REQUIRES || ck == CT_ENSURES || ck == CT_PANICS {
                has_contract = true;
                break;
            }
        }
        if !has_contract && !(tf.is_spec() && tf.body != NODE_NONE) {
            self.errors.emit_span(
                dc::INVALID_REFINES_TARGET,
                sp,
                String::from_str("'@refines' target must be a 'spec fn' with a body or a function with contracts"),
            );
            return false;
        }
        let mut cur = d;
        for _step in 0..16 {
            if cur.node == NODE_NONE || Ast::in_body(cur.node) || cur.module as usize >= self.pkg().modules.len() || !self.pkg().modules.at(
                cur.module as usize,
            ).has_ast {
                break;
            }
            let nxt = if let Some(at) = self.mod_ast_ref(cur.module).attr_ref(cur.node, AttrKind::ATTR_REFINES) {
                if !at.expr {
                    break;
                }
                self.mod_ast_ref(cur.module).resolution_def(at.arg)
            } else {
                break;
            };
            if nxt.module == self.cur_module() && nxt.node == owner {
                self.errors.emit_span(dc::INVALID_REFINES_TARGET, sp, String::from_str("cyclic '@refines' chain"));
                return false;
            }
            cur = nxt;
        }
        if self.mod_ast_ref(d.module).extend_arity(d.node) > 0 || self.ast_ref().extend_arity(owner) > 0 {
            self.errors.emit_span(
                dc::INVALID_REFINES_TARGET,
                sp,
                String::from_str("'@refines' is not supported on methods of generic 'extend' blocks"),
            );
            return false;
        }
        if !self.tc_refines_sig_matches(d, owner) {
            self.errors.emit_span(
                dc::INVALID_REFINES_TARGET,
                sp,
                String::from_str("signature does not match the '@refines' target"),
            );
            return false;
        }
        *v = d.module as u64 << 32 | d.node as u64;
        return true;
    }

    fn tc_refines_sig_matches(self: &mut Self, req: DefId, owner: NodeId) bool {
        let rf = self.mod_ast_ref(req.module).ext(req.node).function;
        let hf = self.ast_ref().ext(owner).function;
        if rf.params.len != hf.params.len {
            return false;
        }
        let mut fp = Array::<DefId, 16> {};
        let mut fa = Array::<TypeId, 16> {};
        let nsub = self.tc_method_gen_frame(req, DefId { module: self.cur_module(), node: owner }, &mut fp, &mut fa, 0);
        if nsub < 0 {
            return false;
        }
        let subp = (&fp[0]) as *const DefId;
        let suba = (&fa[0]) as *const TypeId;
        for i in 0..rf.params.len {
            let rp = self.mod_ast_ref(req.module).list(rf.params)[i as usize];
            let hp = self.ast_ref().list(hf.params)[i as usize];
            let rt = self.subst_type(
                self.lower_type_in(req.module, self.mod_ast_ref(req.module).at_const(rp).as_data.parameter.ty),
                subp,
                suba,
                nsub,
            );
            let ht = self.lower_type_in(self.cur_module(), self.ast_ref().at_const(hp).as_data.parameter.ty);
            if rt != ht && rt != TYPE_ERROR && ht != TYPE_ERROR {
                return false;
            }
        }
        if rf.returns.len != hf.returns.len && (rf.returns.len > 1 || hf.returns.len > 1) {
            return false;
        }
        let nr = rf.returns.len | hf.returns.len;
        for k in 0..nr {
            let mut rt = TYPE_NONE;
            let mut ht = TYPE_NONE;
            if k < rf.returns.len {
                let rn = self.mod_ast_ref(req.module).slot_type_node(
                    self.mod_ast_ref(req.module).list(rf.returns)[k as usize],
                );
                rt = self.subst_type(self.lower_type_in(req.module, rn), subp, suba, nsub);
            }
            if k < hf.returns.len {
                let hn = self.ast_ref().slot_type_node(self.ast_ref().list(hf.returns)[k as usize]);
                ht = self.lower_type_in(self.cur_module(), hn);
            }
            if rt != TYPE_ERROR && ht != TYPE_ERROR && !self.ret_eq(rt, ht) {
                return false;
            }
        }
        return true;
    }

    fn tc_bytes_ok(self: &mut Self, e: NodeId, ptr: NodeId, depth: u32) bool {
        let n = *self.ast_ref().at_const(e);
        if depth > 32 {
            return false;
        }
        if n.kind == NodeKind::NODE_BINARY {
            return self.tc_bytes_ok(n.as_data.binary.left, ptr, depth + 1) && self.tc_bytes_ok(
                n.as_data.binary.right,
                ptr,
                depth + 1,
            );
        }
        if n.kind == NodeKind::NODE_UNARY {
            return self.tc_bytes_ok(n.as_data.unary.operand, ptr, depth + 1);
        }
        if n.kind == NodeKind::NODE_LITERAL {
            return true;
        }
        if n.kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let d = self.ast_ref().resolution_def(e);
        if d.module != self.cur_module() || d.node == NODE_NONE || self.ast_ref().at_const(d.node).kind != NodeKind::NODE_PARAMETER {
            return true;
        }
        let t = self.decl_type(d.node);
        return d.node != ptr && self.type_at(t).kind == TypeKind::TYPE_BUILTIN && self.type_at(t).builtin() == BuiltinType::BT_USIZE;
    }

    fn tc_names_param(self: &Self, owner: NodeId, e: NodeId) bool {
        let a = self.ast_ref();
        let n = a.at_const(e);
        if n.kind == NodeKind::NODE_BINARY {
            return self.tc_names_param(owner, n.as_data.binary.left) || self.tc_names_param(
                owner,
                n.as_data.binary.right,
            );
        }
        if n.kind == NodeKind::NODE_UNARY {
            return self.tc_names_param(owner, n.as_data.unary.operand);
        }
        if n.kind == NodeKind::NODE_CAST {
            return self.tc_names_param(owner, n.as_data.cast.expression);
        }
        let d = a.resolution_def(e);
        return n.kind == NodeKind::NODE_IDENTIFIER && d.module == self.cur_module() && d.node != NODE_NONE && a.at_const(
            d.node,
        ).kind == NodeKind::NODE_PARAMETER;
    }

    fn tc_attr_int(self: &mut Self, arg: NodeId, want: TypeId, out: &mut i64) bool {
        let ne = self.errors.errors.len();
        let cx0 = self.ct_ctx;
        self.ct_ctx = "attribute argument cannot be evaluated at compile time";
        self.check_expr_w(arg, want);
        self.ct_ctx = cx0;
        if !self.compatible(want, arg) {
            self.err_mismatch(arg, want);
        }
        if self.errors.errors.len() != ne || self.cir() == null {
            return false;
        }
        self.eng_hold(true);
        self.ev_err = false;
        let v = self.ev(self.cur_module(), arg);
        if v.kind == iri::IV_INT {
            *out = v.i;
        } else if !self.ev_err {
            let why = if self.cir_mut().trap_get().len() != 0 {
                String::from(self.cir_mut().trap_detail())
            } else {
                String::from("it does not fold to a constant")
            };
            let sp = self.ast_ref().at_const(arg).span;
            self.errors.emit_span(
                dc::ATTRIBUTE_ARGUMENT_CANNOT_EVALUATED_COMPILE_TIME,
                sp,
                format("attribute argument cannot be evaluated at compile time: {}", why.as_str()),
            );
        }
        self.eng_hold(false);
        return v.kind == iri::IV_INT;
    }

    fn tc_attr_value(self: &mut Self, owner: NodeId, kind: AttrKind, arg: NodeId, v: &mut u64, w: &[u64; 2]) bool {
        let sp = self.ast_ref().at_const(arg).span;
        if kind == AttrKind::ATTR_ALIGN && !c_align_ok(*v) {
            self.errors.emit_span(dc::INVALID_ALIGNMENT, sp, c_align_error(*v));
            return false;
        }
        if (kind == AttrKind::ATTR_C_VALUE || kind == AttrKind::ATTR_LAYOUT) && (*v == 0 || !c_align_ok(w[0]) || *v % w[0] != 0) {
            self.errors.emit_span(
                dc::NEEDS_NONZERO_SIZE_MULTIPLE_ALIGNMENT_POWER,
                sp,
                format(
                    "'@{}' needs a nonzero size that is a multiple of the alignment, a power of two; found ({}, {})",
                    pick(kind == AttrKind::ATTR_LAYOUT, "layout", "value"),
                    *v,
                    w[0],
                ),
            );
            return false;
        }
        if kind == AttrKind::ATTR_LAYOUT && self.tc_attr(self.cur_module(), owner, AttrKind::ATTR_C_VALUE) != null {
            self.errors.emit_span(
                dc::REGISTER_TYPE_VALUE_STATES_LAYOUT_TAKES,
                sp,
                format("a register type ('@value') states its layout: it takes no '@layout'"),
            );
            return false;
        }
        if (kind == AttrKind::ATTR_C_READS || kind == AttrKind::ATTR_C_WRITES) && self.tc_attr(
            self.cur_module(),
            owner,
            AttrKind::ATTR_C_LANE_ACCESS,
        ) != null {
            self.errors.emit_span(
                dc::LANE_ACCESS_STATES_NO_RANGE_TAKES_NO,
                sp,
                format("'@lane_access' states no range: it takes no '@reads' or '@writes'"),
            );
            return false;
        }
        if kind != AttrKind::ATTR_TARGET_FEATURE && kind != AttrKind::ATTR_SIMD_IMPL {
            return true;
        }
        let fs = cf::CpuFeatureSet { w: *w };
        if kind == AttrKind::ATTR_SIMD_IMPL && !self.tc_in_std() {
            self.errors.emit_span(
                dc::SIMD_IMPL_RESERVED_STANDARD_LIBRARY,
                sp,
                format("'@simd_impl' is reserved for the standard library"),
            );
            return false;
        }
        let is_approx_op = {
            let sc = ir::op_simd_code((*v) as u32);
            sc >= ir::SIMD_APPROX_MIN as i32 && sc <= ir::SIMD_APPROX_SWIZZLE as i32
        };
        if kind == AttrKind::ATTR_SIMD_IMPL && cf::has(fs, cf::F_RELAXED_SIMD) && !is_approx_op {
            self.errors.emit_span(
                dc::SIMD_IMPL_ENTRY_CANNOT_NEED_RELAXED_SIMD,
                sp,
                format("a '@simd_impl' entry cannot need 'relaxed-simd': its results differ between engines"),
            );
            return false;
        }
        let pk = self.pkg();
        let it = gitems::owner_of(pk, self.cur_module(), owner);
        let ext = if it != loader::ITEM_NONE && pk.idx().items.at(it as usize).owner != loader::ITEM_NONE {
            pk.idx().items.at(pk.idx().items.at(it as usize).owner as usize).node
        } else {
            NODE_NONE
        };
        let in_ext = ext != NODE_NONE && self.ast_ref().at_const(ext).kind == NodeKind::NODE_EXTEND;
        if in_ext && self.ast_ref().ext(ext).extend_def.interface_type != NODE_NONE {
            self.errors.emit_span(
                dc::METHOD_CONFORMANCE_EXTEND_T_I_CANNOT,
                sp,
                format(
                    "a method of a conformance ('extend T as I') cannot need CPU features: a call through a bound does not name it",
                ),
            );
            return false;
        }
        let mut mask: u32 = 0;
        let mut gated = false;
        for g in [owner, pick(in_ext, ext, owner)] {
            if let Some(gate) = self.tc_attr_ref(self.cur_module(), g, AttrKind::ATTR_ARCH) {
                mask = pick(gated, mask & gate.arg, gate.arg);
                gated = true;
            }
        }
        for i in 0..cf::FEATURE_COUNT {
            if cf::has(fs, i) && (mask >> cf::row(i).arch as u32 & 1) == 0 {
                let an = tgt::axis_names(true)[cf::row(i).arch as usize];
                self.errors.emit_span(
                    dc::FEATURE_BELONGS_FUNCTION_NEEDS_ARCH,
                    sp,
                    format("feature '{}' belongs to {}: the function needs '@arch({})'", cf::row(i).name, an, an),
                );
                return false;
            }
        }
        return kind == AttrKind::ATTR_TARGET_FEATURE || self.tc_simd_shape(owner, (*v) as u32, v);
    }

    pub(module) fn tc_check_zeroed_call(self: &mut Self, id: NodeId, targ: NodeId, sp2: tok::Span, label: str) TypeId {
        if self.tc_needs_unsafe() {
            self.errors.emit_span(
                dc::ZEROED_REQUIRES_UNSAFE_CONTEXT_ALL_ZERO,
                sp2,
                format("'{}' requires an unsafe context (all-zero bytes are not a valid value of every type)", label),
            );
        }
        let tt = self.resolve_type(targ);
        if untyped(tt) {
            return TYPE_NONE;
        }
        if self.tc_holds_box(tt, false, 0) {
            self.errors.emit_span(
                dc::ZEROED_BOX_HAS_NO_ZERO_VALUE,
                sp2,
                format("'{}' cannot build a value that holds a Box: a Box is never null", label),
            );
        }
        {
            let a1 = [tt];
            self.ast_mut().set_type_args(id, a1[0..1]);
        }
        self.ast_mut().set_type(id, tt);
        return tt;
    }

    pub(module) fn tc_check_type_info_call(self: &mut Self, id: NodeId, targ: NodeId, sp2: tok::Span, label: str) TypeId {
        let tt = self.resolve_type(targ);
        if untyped(tt) {
            return TYPE_NONE;
        }
        if self.type_at(tt).kind == TypeKind::TYPE_OPAQUE {
            let y = *self.type_at(tt);
            if self.tc_attr(y.module, y.as_data.decl, AttrKind::ATTR_C_VALUE) != null || self.tc_attr(
                y.module,
                y.as_data.decl,
                AttrKind::ATTR_LAYOUT,
            ) != null {
                self.errors.emit_span(
                    dc::TYPE_INFO_CANNOT_DESCRIBE_OPAQUE_TYPE_MEMBERS,
                    sp2,
                    format("{} cannot describe an opaque type: its members are C's", label),
                );
            }
            return TYPE_NONE;
        }
        let th = self.pkg().prelude_lookup("TypeInfo", true);
        if th.node == NODE_NONE {
            self.errors.emit_span(dc::TYPE_INFO_REQUIRES_STD_PRELUDE, sp2, format("{} requires the std prelude", label));
            return TYPE_NONE;
        }
        {
            let a1 = [tt];
            self.ast_mut().set_type_args(id, a1[0..1]);
        }
        let rt3 = self.named_type_of(th.mid, th.node);
        self.ast_mut().set_type(id, rt3);
        return rt3;
    }
}

/// Validate every top-level function matching a `Reflect::annotated_fns::<A, F>()` query:
/// targets must be non-generic, non-variadic, and match `F`. Writes the first rendered error
/// into `first_err` when non-null.
pub(package) fn check_annotated_fns(p: &mut loader::Package, first_err: *mut String) bool {
    let nm = p.modules.len();
    let mut ok = true;
    for qm in 0..nm {
        if !p.modules[qm].has_ast {
            continue;
        }
        let nq = p.modules[qm].ast.get_ref().annotated_queries.len();
        if nq == 0 {
            continue;
        }
        for qi in 0..nq {
            let q = *p.modules[qm].ast.get_ref().annotated_queries.at(qi);
            if !q.is_fns || q.attr_ty == TYPE_NONE || q.fn_ty == TYPE_NONE {
                continue;
            }
            let qa = p.modules[qm].ast.get_ref();
            if !qa.type_concrete(q.attr_ty) || !qa.type_concrete(q.fn_ty) {
                continue;
            }
            let fty = *qa.type_at(q.fn_ty);
            if fty.kind != TypeKind::TYPE_FUNCTION || !fty.fn_sig() {
                continue;
            }
            let exp_np = qa.sig_len(&fty, false);
            let mut exp_nr = qa.sig_len(&fty, true);
            if exp_nr == 1 {
                let er0 = qa.sig_at(&fty, true, 0);
                if er0 != TYPE_NONE && qa.type_at(er0).builtin() == BuiltinType::BT_VOID {
                    exp_nr = 0;
                }
            }
            for dm in 0..nm {
                if !p.modules[dm].has_ast {
                    continue;
                }
                let da = p.modules[dm].ast.get_ref();
                let nca = da.custom_attrs.len();
                for ci in 0..nca {
                    let ca = *da.custom_attrs.at(ci);
                    if da.container_of(ca.owner) != NODE_NONE || p.is_gen_synth(dm as ModuleId, ca.owner) {
                        continue;
                    }
                    if da.at_const(ca.owner).kind != NodeKind::NODE_FUNCTION {
                        continue;
                    }
                    let cty = da.type_of(ca.expr);
                    if cty == TYPE_NONE || !da.type_concrete(cty) {
                        continue;
                    }
                    if !same_concrete_type(p, dm as ModuleId, cty, qm as ModuleId, q.attr_ty) {
                        continue;
                    }
                    let fnode = ca.owner;
                    let fd = da.ext(fnode).function;
                    let fsp = da.at_const(fnode).span;
                    let fn_nsp = da.at_const(da.ext_name(fnode)).as_data.name.text;
                    let fn_nm = p.source_of(dm).slice(fn_nsp.start as usize, fn_nsp.end as usize);
                    let qsrc = p.source_of(qm);
                    let at_s = type_str_of(p, qa, qsrc, q.attr_ty);
                    let exp_s = type_str_of(p, qa, qsrc, q.fn_ty);
                    if fd.generics.len != 0 {
                        let mut errs = diag::Errors::new();
                        errs.emit_span(
                            dc::SYNTAX_ERROR,
                            fsp,
                            format(
                                "generic function '{}' annotated with '@{}' cannot be discovered by 'Reflect::annotated_fns'",
                                fn_nm,
                                at_s.as_str(),
                            ),
                        );
                        errs.finalize(&p.modules[dm].source, &p.modules[dm].file);
                        if first_err != null {
                            if unsafe (*first_err).len() == 0 && errs.rendered_errors.len() != 0 {
                                unsafe {
                                    *first_err = errs.rendered_errors.at(0).clone();
                                }
                            }
                        } else {
                            errs.log();
                        }
                        ok = false;
                        continue;
                    }
                    let mut ps = NodeList { start: 0, len: 0 };
                    let mut rs = NodeList { start: 0, len: 0 };
                    let _ = da.sig_lists(fnode, &mut ps, &mut rs);
                    let mut act_nr = rs.len;
                    if act_nr == 1 {
                        let rid0 = da.list(rs)[0];
                        let rn0 = da.at_const(rid0);
                        let rty0 = pick(
                            rn0.kind == NodeKind::NODE_PARAMETER && rn0.as_data.parameter.ty != NODE_NONE,
                            da.type_of(rn0.as_data.parameter.ty),
                            da.type_of(rid0),
                        );
                        if rty0 != TYPE_NONE && da.type_at(rty0).builtin() == BuiltinType::BT_VOID {
                            act_nr = 0;
                        }
                    }
                    let mut match_ok = !fd.is_variadic() && ps.len == exp_np && act_nr == exp_nr;
                    if match_ok {
                        for pi in 0..exp_np {
                            let pid = da.list(ps)[pi as usize];
                            let pn = da.at_const(pid);
                            let pty = pick(
                                pn.kind == NodeKind::NODE_PARAMETER && pn.as_data.parameter.ty != NODE_NONE,
                                da.type_of(pn.as_data.parameter.ty),
                                da.type_of(pid),
                            );
                            let ety = qa.sig_at(&fty, false, pi);
                            if !same_concrete_type(p, dm as ModuleId, pty, qm as ModuleId, ety) {
                                match_ok = false;
                                break;
                            }
                        }
                    }
                    if match_ok {
                        for ri in 0..exp_nr {
                            let rid = da.list(rs)[ri as usize];
                            let rn = da.at_const(rid);
                            let rty = pick(
                                rn.kind == NodeKind::NODE_PARAMETER && rn.as_data.parameter.ty != NODE_NONE,
                                da.type_of(rn.as_data.parameter.ty),
                                da.type_of(rid),
                            );
                            let ety = qa.sig_at(&fty, true, ri);
                            if !same_concrete_type(p, dm as ModuleId, rty, qm as ModuleId, ety) {
                                match_ok = false;
                                break;
                            }
                        }
                    }
                    if !match_ok {
                        let mut errs = diag::Errors::new();
                        errs.emit_span(
                            dc::SYNTAX_ERROR,
                            fsp,
                            format(
                                "function '{}' annotated with '@{}' does not match expected signature '{}'",
                                fn_nm,
                                at_s.as_str(),
                                exp_s.as_str(),
                            ),
                        );
                        errs.finalize(&p.modules[dm].source, &p.modules[dm].file);
                        if first_err != null {
                            if unsafe (*first_err).len() == 0 && errs.rendered_errors.len() != 0 {
                                unsafe {
                                    *first_err = errs.rendered_errors.at(0).clone();
                                }
                            }
                        } else {
                            errs.log();
                        }
                        ok = false;
                    }
                }
            }
        }
    }
    return ok;
}
