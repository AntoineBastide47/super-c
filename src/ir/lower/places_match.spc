// Core IR lowering for paths, places, views, and pattern matching.
import ir::lower::core as *;
import ir::lower::stmt as *;
import ir::lower::expr as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import ir::core as ir;
import ir::layout as lay;
import ir::interp as iri;
import pattern::pattern as pat;

extend Lowerer {
    pub(module) fn lower_path_value(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        let d = self.path_res(id);
        if d.node == NODE_NONE {
            self.fail_at("path-unresolved", id);
            return ir::IR_NONE;
        }
        return self.item_value(id, d, ty, sp, dest);
    }

    pub(module) fn value_item(self: &mut Self, id: NodeId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let n = self.f.node(id);
        if n.kind == NodeKind::NODE_IDENTIFIER {
            let d = self.f.res(id);
            if d.node == NODE_NONE || d.module == self.module && self.local_of(d.node) != ir::IR_NONE {
                return none;
            }
            let dk = self.decl_kind(d);
            if dk == NodeKind::NODE_FUNCTION || dk == NodeKind::NODE_VARIANT || dk == NodeKind::NODE_CONST && self.f.type_args(
                id,
            ) != null {
                return d;
            }
            return none;
        }
        if n.kind != NodeKind::NODE_MEMBER || !n.as_member().path {
            return none;
        }
        let pd = self.path_res(id);
        if pd.node == NODE_NONE || self.decl_kind(pd) == NodeKind::NODE_CONST && self.f.type_args(id) == null && !self.retyped_int_const(
            pd,
            self.nty(id),
        ) {
            return none;
        }
        return pd;
    }

    pub(module) fn item_value(self: &mut Self, id: NodeId, d0: DefId, ty: TypeId, sp: tok::Span, dest: ir::PlaceId) ir::OperandId {
        let mut d = d0;
        if (d.node == NODE_NONE || self.decl_kind(d) == NodeKind::NODE_ENUM) && self.f.node(id).kind == NodeKind::NODE_MEMBER && self.f.node(
            id,
        ).as_member().path {
            let md0 = self.f.node(id).as_member();
            let mut od = self.f.res(md0.object);
            if od.node == NODE_NONE && self.decl_kind(d) == NodeKind::NODE_ENUM {
                od = d;
            }
            if od.node != NODE_NONE && self.decl_kind(od) == NodeKind::NODE_ENUM {
                let mn = self.f.node(md0.member).as_data.name.text;
                let mtxt = self.src.slice(mn.start as usize, mn.end as usize);
                let mut vord: i64 = -1;
                let vd = self.variant_named(od, mtxt, mtxt, &mut vord);
                if vd.node != NODE_NONE {
                    d = vd;
                }
            }
        }
        let dk = self.decl_kind(d);
        if dk == NodeKind::NODE_FUNCTION || dk == NodeKind::NODE_CONST && self.f.type_args(id) != null {
            let ts = self.body.targ_pool.len() as u32;
            let tn = self.copy_targs(id);
            return self.const_op(
                ir::Constant { kind: ir::CK_ITEM, ty: ty, val: ir::targ_val(ts, tn), raw: sp, item: d },
            );
        }
        if dk == NodeKind::NODE_VARIANT {
            let argv = self.avget();
            let ru9 = self.finish_aggregate(ir::AGG_VARIANT, d, &argv, ty, sp, dest);
            self.avput(argv);
            return ru9;
        }
        if dk == NodeKind::NODE_CONST && self.retyped_int_const(d, ty) {
            let cev = self.p().cir as *mut iri::Interp;
            if cev != null {
                let cv = unsafe (*cev).eval(d.module, d.node);
                if cv.kind == iri::IV_INT {
                    return self.kop(ir::CK_INT, ty, cv.i, sp);
                }
            }
            self.fail_at("limit-value", id);
            return ir::IR_NONE;
        }
        let l = self.item_local(d, ty, sp);
        let pl = self.place_of_local(l);
        return self.copy_op(pl);
    }

    pub(module) const fn decl_kind(self: &Self, d: DefId) NodeKind {
        if d.node == NODE_NONE {
            return NODE_NONE_KIND;
        }
        let a = self.p().module_ast_const(d.module);
        return a.at_const(d.node).kind;
    }

    fn retyped_int_const(self: &mut Self, d: DefId, ty: TypeId) bool {
        if !self.seen_here(d.module, d.node) {
            return false;
        }
        let dt = self.p().module_ast_const(d.module).type_of(d.node);
        if dt == TYPE_NONE || ty == TYPE_NONE {
            return false;
        }
        let rt = self.reintern_ty(d.module, dt);
        return rt != ty && self.f.ty(rt).kind == TypeKind::TYPE_BUILTIN && self.f.ty(ty).kind == TypeKind::TYPE_BUILTIN && bt_int_width(
            self.f.ty(rt).builtin(),
            false,
        ) != 0 && bt_int_width(self.f.ty(ty).builtin(), false) != 0;
    }

    pub(module) fn lower_place(self: &mut Self, id: NodeId) ir::PlaceId {
        if id == NODE_NONE || self.err.len() != 0 {
            return ir::IR_NONE;
        }
        if self.f.node(id).kind == NodeKind::NODE_UNARY {
            let uop = self.f.node(id).as_unary().op;
            if uop == tt::TokenType::Unsafe || uop == tt::TokenType::Move {
                if uop == tt::TokenType::Unsafe {
                    self.note_unsafe(id);
                }
                let inner = self.f.node(id).as_data.unary.operand;
                return self.lower_place(inner);
            }
        }
        let k = self.f.node(id).kind;
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        if k == NodeKind::NODE_IDENTIFIER {
            let d = self.f.res(id);
            if d.module == self.module {
                let l = self.local_of(d.node);
                if l != ir::IR_NONE {
                    return self.place_of_local(l);
                }
            }
            if d.node == NODE_NONE {
                self.fail_at("ident-unresolved", id);
                return ir::IR_NONE;
            }
            let dk = self.decl_kind(d);
            if dk == NodeKind::NODE_FUNCTION || dk == NodeKind::NODE_VARIANT || dk == NodeKind::NODE_CONST && self.f.type_args(
                id,
            ) != null {
                let op = self.item_value(id, d, ty, sp, ir::IR_NONE);
                if op == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                return self.spill(op, sp);
            }
            let l2 = self.item_local(d, ty, sp);
            return self.place_of_local(l2);
        }
        if k == NodeKind::NODE_MEMBER {
            let md0 = self.f.node(id).as_member();
            if !md0.path && md0.object != NODE_NONE && self.f.node(md0.object).kind == NodeKind::NODE_IDENTIFIER {
                let blid = self.f.a().resolution(md0.object);
                if blid != NODE_NONE && self.f.node(blid).kind == NodeKind::NODE_INLINE_FOR && self.proj_frame_of(blid) >= 0 {
                    return self.lower_proj_member_place(id, blid);
                }
            }
            return self.lower_member_place(id);
        }
        if k == NodeKind::NODE_INDEX {
            return self.lower_index_place(id);
        }
        if k == NodeKind::NODE_UNARY && self.f.node(id).as_unary().op == tt::TokenType::Star {
            let mut base = self.lower_place(self.f.node(id).as_data.unary.operand);
            if base == ir::IR_NONE {
                return ir::IR_NONE;
            }
            let du = self.f.derefs(id);
            if du != null {
                base = self.apply_place_derefs(base, du, id, sp);
                if base == ir::IR_NONE {
                    return ir::IR_NONE;
                }
            }
            let mut pty = ty;
            if du == null && self.slice_view(ty) {
                let by = *self.f.ty(self.t.places.at(base as usize).ty);
                if by.kind == TypeKind::TYPE_REFERENCE || by.kind == TypeKind::TYPE_POINTER {
                    pty = self.storage_ty(ty, by.as_data.elem);
                }
            }
            return self.place_project(base, ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: pty });
        }
        let op = self.lower_expr(id);
        if op == ir::IR_NONE {
            return ir::IR_NONE;
        }
        if self.own_temp(op, id) {
            return self.t.operands.at(op as usize).data;
        }
        return self.spill(op, sp);
    }

    pub(module) fn apply_place_derefs(
        self: &mut Self,
        base0: ir::PlaceId,
        du0: *const DerefUse,
        key: NodeId,
        sp: tok::Span,
    ) ir::PlaceId {
        let mut base = base0;
        let du = *unsafe &*du0;
        for s in 0..du.n {
            let m = du.method[s as usize];
            let rt = du.recv[s as usize];
            if m.node != NODE_NONE {
                let mut rt2 = self.deref_ret_ty(m, self.t.places.at(base as usize).ty);
                if rt2 == TYPE_NONE {
                    rt2 = rt;
                }
                let rop = self.copy_op(base);
                let start = self.t.oper_pool.len() as u32;
                self.t.oper_pool.push(rop);
                base = self.emit_call_to(m, ir::IR_NONE, start, 1, 0, 0, TYPE_NONE, TYPE_NONE, rt2, sp, ir::IR_NONE);
                self.maybe_cancel_check(key, m, false, 0, base, rt2, sp);
            } else {
                base = self.place_project(base, ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: rt });
            }
        }
        return base;
    }

    pub(module) const fn ref_callable(self: &Self, t: TypeId) bool {
        let mut y = *self.f.ty(t);
        for _ in 0..8 {
            if y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            y = *self.f.ty(y.as_data.elem);
        }
        return y.fn_sig() || y.kind == TypeKind::TYPE_DYN && self.f.instance(y.as_data.inst).decl == NODE_NONE;
    }

    pub(module) fn deref_ret_ty(self: &mut Self, m: DefId, recv: TypeId) TypeId {
        if !self.checked_here(m.module, m.node) {
            return TYPE_NONE;
        }
        let fa = self.p().module_ast_const(m.module);
        let fr = fa.ext(m.node).function.returns;
        if fr.len == 0 {
            return TYPE_NONE;
        }
        let rtn = fa.type_of(fa.list(fr)[0]);
        if rtn == TYPE_NONE {
            return TYPE_NONE;
        }
        let rr = self.reintern_ty(m.module, rtn);
        let mut rv = recv;
        let mut g = 0;
        while g < 2 && self.f.ty(rv).kind == TypeKind::TYPE_REFERENCE {
            rv = self.f.ty(rv).as_data.elem;
            g += 1;
        }
        let mut it = TyInstance {};
        if !self.f.targs_of(rv, &mut it) {
            return rr;
        }
        let items = fa.at_const(fa.root).as_data.program.items;
        for i in 0..items.len {
            let nid = fa.list(items)[i as usize];
            if fa.at_const(nid).kind != NodeKind::NODE_EXTEND {
                continue;
            }
            let ms = fa.ext(nid).extend_def.items;
            let mut has = false;
            for j in 0..ms.len {
                if fa.list(ms)[j as usize] == m.node {
                    has = true;
                    break;
                }
            }
            if !has {
                continue;
            }
            let gens = fa.ext(nid).extend_def.generics;
            let pat = fa.type_of(fa.ext(nid).extend_def.target_type);
            if ext_is_identity(fa, pat, fa, m.module, nid) {
                let mut n = gens.len;
                if n > it.n as u32 {
                    n = it.n;
                }
                return self.proj_ty_map(rr, m.module, gens, &it.args[0], n);
            }
            let mut ea = [TYPE_NONE; 8];
            let mut pi = TyInstance {};
            let _ = fa.targs_of(pat, &mut pi);
            let np = ext_arity(fa, nid, pi.n);
            let mut j: u32 = 0;
            while j < np && j < it.n as u32 {
                let x = xarg_of(fa, pi.args[j as usize], fa, m.module, gens);
                if x.par < 8 && x.kind == XA_PARAM {
                    ea[x.par as usize] = it.args[j as usize];
                } else if x.par < 8 && x.kind == XA_FORM {
                    let bt = self.p().const_param_bt(m.module, fa.list(gens)[x.par as usize]);
                    ea[x.par as usize] = self.ext_form_arg(&x, it.args[j as usize], bt);
                }
                j += 1;
            }
            return self.proj_ty_map(rr, m.module, gens, &ea[0], pick(gens.len < 8, gens.len, 8));
        }
        return rr;
    }

    fn ext_form_arg(self: &mut Self, x: &XArg, r: TypeId, bt: BuiltinType) TypeId {
        let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
        let y = *self.f.ty(r);
        if y.kind == TypeKind::TYPE_CONST {
            let mut q = i128::zero();
            if !xarg_solve(x, y.cval(), bt, lay::target_for(self.p().arch).ptr == 4, &mut q) {
                return TYPE_NONE;
            }
            return sa.const_value(cval_bits(q), bt);
        }
        let mut rl = ConstLin::new(bt);
        if y.kind == TypeKind::TYPE_GENERIC {
            rl = ConstLin::new(self.p().const_param_bt(y.module, y.as_data.decl));
            let _ = rl.add_term(DefId { module: y.module, node: y.as_data.decl }, i128::one());
        } else if y.kind == TypeKind::TYPE_CONST_EXPR {
            rl = *sa.const_lin_at(y.as_data.inst);
        } else {
            return TYPE_NONE;
        }
        let mut s = ConstLin::new(bt);
        if !xarg_solve_lin(x, &rl, bt, &mut s) {
            return TYPE_NONE;
        }
        let p0 = s.p[0];
        let pk = self.p().module_ast_const(p0.module).at_const(p0.node).kind;
        if s.n == 1 && s.k.is_zero() && s.c[0] == i128::one() && pk == NodeKind::NODE_GENERIC_PARAM && self.p().const_param_bt(
            p0.module,
            p0.node,
        ) == bt {
            return sa.intern_type(Ty { kind: TYPE_GENERIC, module: p0.module, as_data: TyAs { decl: p0.node } });
        }
        return sa.intern_const_lin(&s);
    }

    fn lower_member_place(self: &mut Self, id: NodeId) ir::PlaceId {
        let d = self.f.node(id).as_member();
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        if d.path {
            let pd = self.path_res(id);
            if pd.node != NODE_NONE && self.decl_kind(pd) == NodeKind::NODE_CONST && self.f.type_args(id) == null && !self.retyped_int_const(
                pd,
                ty,
            ) {
                let l2 = self.item_local(pd, ty, sp);
                return self.place_of_local(l2);
            }
            let op = self.lower_path_value(id, ir::IR_NONE);
            if op == ir::IR_NONE {
                return ir::IR_NONE;
            }
            return self.spill(op, sp);
        }
        let mut base = self.lower_place(d.object);
        if base == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let mut du = self.f.derefs(id);
        if du == null {
            du = self.f.derefs(d.member);
        }
        if du != null {
            base = self.apply_place_derefs(base, du, id, sp);
            if base == ir::IR_NONE {
                return ir::IR_NONE;
            }
        }
        for _ in 0..8 {
            let bty = self.t.places.at(base as usize).ty;
            let byk = self.f.ty(bty).kind;
            if byk != TypeKind::TYPE_REFERENCE && byk != TypeKind::TYPE_POINTER {
                break;
            }
            let inner = self.f.ty(bty).as_data.elem;
            base = self.place_project(base, ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: inner });
        }
        let fd = self.f.res(d.member);
        {
            let by = *self.f.ty(self.t.places.at(base as usize).ty);
            if by.has_pat() && (self.f.ty(by.pat()).qualifier & PK_VARIANT) != 0 {
                let vd = self.pat_variant(by, self.f.ty(self.f.ty(by.pat()).as_data.arr.elem).as_data.value as u32);
                let mut ord: i64 = 0;
                let _ = self.p().variant_enum(vd, &mut ord);
                let dc = self.place_project(
                    base,
                    ir::Projection {
                        kind: ir::PJ_DOWNCAST,
                        data: ord as u32,
                        sub: vd.node,
                        ty: self.t.places.at(base as usize).ty,
                    },
                );
                let va = self.p().module_ast_const(vd.module).at_const(vd.node).as_variant();
                let pa = self.p().module_ast_const(vd.module);
                for i in 0..va.payload.len {
                    if pa.list(va.payload)[i as usize] == fd.node {
                        return if va.struct_payload {
                            self.struct_field(dc, i, fd.node, id)
                        } else {
                            self.tuple_field(dc, i, id)
                        };
                    }
                }
                self.fail_at("variant-payload-member", id);
                return ir::IR_NONE;
            }
        }
        let mut fdata = ir::IR_NONE;
        let mut fsub = fd.node;
        {
            let bty2 = self.t.places.at(base as usize).ty;
            if bty2 != TYPE_NONE {
                let od = self.nominal_of(bty2);
                if od.node != NODE_NONE {
                    let da = self.p().module_ast_const(od.module);
                    let nd = da.at_const(od.node);
                    if nd.kind == NodeKind::NODE_STRUCT && da.ext_agg(od.node).is_union {
                        fdata = ir::PJ_UNION_FIELD;
                    } else if nd.kind == NodeKind::NODE_STRUCT && da.ext_agg(od.node).is_tuple {
                        let ms = da.ext(od.node).aggregate.members;
                        for mi in 0..ms.len {
                            if da.list(ms)[mi as usize] == fd.node {
                                fsub = NODE_NONE;
                                fdata = mi;
                                break;
                            }
                        }
                    }
                }
            }
        }
        let mut pty = ty;
        if self.slice_view(ty) {
            pty = self.storage_ty(ty, self.proj_member_ty(self.t.places.at(base as usize).ty, fd.module, fd.node));
        }
        return self.place_project(base, ir::Projection { kind: ir::PJ_FIELD, data: fdata, sub: fsub, ty: pty });
    }

    pub(module) fn peeled_view_ty(self: &mut Self, base: ir::PlaceId) TypeId {
        let mut ty = self.t.places.at(base as usize).ty;
        let mut guard = 0;
        while guard < 3 && ty != TYPE_NONE {
            let y = *self.f.ty(ty);
            if y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            ty = y.as_data.elem;
            guard += 1;
        }
        return ty;
    }

    pub(module) fn fold_call(self: &mut Self, id: NodeId, target: DefId, ty: TypeId, sp: tok::Span) ir::OperandId {
        let pk = self.p();
        if self.body.is_generic || ty == TYPE_NONE || pk.cir == null || self.decl_kind(target) != NodeKind::NODE_FUNCTION {
            return ir::IR_NONE;
        }
        let cev = unsafe &mut *(pk.cir as *mut iri::Interp);
        if !cev.record_folds || cev.folding_self() {
            return ir::IR_NONE;
        }
        let fa = pk.module_ast_const(target.module);
        let fd = fa.ext(target.node).function;
        if !fd.is_const() || fd.is_extern() || fd.body == NODE_NONE || !self.foldable_ty(ty, 0) || !self.maybe_const(id) {
            return ir::IR_NONE;
        }
        let mut leaves = Vector::<iri::Leaf>::new();
        let at = self.body.bytes.len();
        cev.pause_folds();
        let ok = cev.eval_leaves(self.module, id, &mut leaves, &mut self.body.bytes);
        cev.resume_folds();
        let mut k: usize = 0;
        let op = if ok {
            self.fold_value(ty, &leaves, at, &mut k, tok::Span { start: sp.start, end: sp.start })
        } else {
            ir::IR_NONE
        };
        if op == ir::IR_NONE || k != leaves.len() {
            self.body.bytes.truncate(at);
            return ir::IR_NONE;
        }
        let d = self.f.node(id).as_data.call;
        let recv = self.f.node(d.callee).kind == NodeKind::NODE_MEMBER && !self.f.node(d.callee).as_member().path && fd.params.len == d.args.len + 1;
        self.tp(ir::TP_CALL_MARK, 0, id);
        if recv && !self.by_ref_param(target, 0) {
            self.tp(ir::TP_CONST_MOVE, 0, self.f.node(d.callee).as_data.member.object);
        }
        for i in 0..d.args.len {
            let pi = if recv {
                i + 1
            } else {
                i
            };
            if !self.by_ref_param(target, pi as usize) {
                self.tp(ir::TP_CONST_MOVE, 0, self.f.list(d.args)[i as usize]);
            }
        }
        self.tp(ir::TP_CALL, 0, id);
        return op;
    }

    pub(module) fn literal_ptr(self: &mut Self, id: NodeId, ty: TypeId) ir::OperandId {
        let d = self.f.node(id).as_data.call;
        let ck = self.f.node(d.callee).kind;
        if ck != NodeKind::NODE_MEMBER || d.args.len != 0 || self.f.ty(ty).kind != TypeKind::TYPE_POINTER {
            return ir::IR_NONE;
        }
        let m = self.f.node(d.callee).as_member();
        if m.path || self.f.node(m.object).kind != NodeKind::NODE_LITERAL {
            return ir::IR_NONE;
        }
        let obj = m.object;
        let lit = self.f.node(obj).as_literal();
        let t = lit.token_type;
        let oty = self.nty(obj);
        let ot = *self.f.ty(oty);
        let vs = self.view_decls().v_str;
        let is_str = ot.kind == TypeKind::TYPE_STRUCT && vd_is(vs, ot.as_data.decl, ot.module);
        let ms = self.f.node(m.member).span;
        if !is_str || lit.seg || self.f.wide_lit(obj) != null || self.src.slice(ms.start as usize, ms.end as usize) != "ptr" || t != tt::TokenType::StringLiteral && t != tt::TokenType::MatchertextLiteral && t != tt::TokenType::RawStringLiteral {
            return ir::IR_NONE;
        }
        self.tp(ir::TP_CALL_MARK, 0, id);
        self.tp(ir::TP_CALL, 0, id);
        return self.kop(ir::CK_STR, ty, t as i64, lit.raw);
    }

    fn foldable_ty(self: &mut Self, ty: TypeId, depth: u32) bool {
        if ty == TYPE_NONE || depth > 16 {
            return false;
        }
        let y = *self.f.ty(ty);
        if y.kind == TypeKind::TYPE_BUILTIN {
            let bt = y.builtin();
            return bt != BuiltinType::BT_VOID && bt != BuiltinType::BT_VALIST && bt != BuiltinType::BT_C32 && bt != BuiltinType::BT_C64;
        }
        if y.kind == TypeKind::TYPE_ENUM {
            let ea = self.p().module_ast_const(y.module);
            return !ea.enum_has_payload(y.as_data.decl);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return y.as_data.arr.len != 0 && self.foldable_ty(y.as_data.arr.elem, depth + 1);
        }
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        if y.kind == TypeKind::TYPE_STRUCT && vd_is(self.view_decls().v_str, y.as_data.decl, y.module) {
            return true;
        }
        let mut dm: ModuleId = 0;
        let dn = self.proj_owner_decl(ty, &mut dm);
        let da = self.p().module_ast_const(dm);
        if dn == NODE_NONE || da.at_const(dn).kind != NodeKind::NODE_STRUCT || da.ext_agg(dn).is_union {
            return false;
        }
        let ms = da.ext(dn).aggregate.members;
        if ms.len == 0 {
            return false;
        }
        for i in 0..ms.len {
            if !da.ext_agg(dn).is_tuple && da.at_const(da.list(ms)[i as usize]).kind != NodeKind::NODE_FIELD {
                return false;
            }
            if !self.foldable_ty(self.proj_field_ty(ty, i), depth + 1) {
                return false;
            }
        }
        return true;
    }

    fn fold_value(self: &mut Self, ty: TypeId, leaves: &Vector<iri::Leaf>, at: usize, k: &mut usize, sp: tok::Span) ir::OperandId {
        let y = *self.f.ty(ty);
        if y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_STRUCT && vd_is(
            self.view_decls().v_str,
            y.as_data.decl,
            y.module,
        ) {
            if *k >= leaves.len() {
                return ir::IR_NONE;
            }
            let l = leaves[*k];
            *k += 1;
            if l.kind == iri::LF_UNINIT {
                return self.kop(ir::CK_UNDEF, ty, 0, sp);
            }
            if y.kind == TypeKind::TYPE_STRUCT {
                return if l.kind == iri::LF_BYTES {
                    self.kop(ir::CK_BYTES, ty, l.v + (at as i64 << 32), sp)
                } else {
                    ir::IR_NONE
                };
            }
            if y.kind == TypeKind::TYPE_ENUM {
                return self.fold_variant(ty, l, sp);
            }
            let bt = y.builtin();
            if bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64 {
                if l.kind != iri::LF_FLOAT {
                    return ir::IR_NONE;
                }
                let u = l.v as u64;
                let bits = if bt != BuiltinType::BT_F32 {
                    l.v
                } else if (u >> 52 & 0x7FF) == 0x7FF && (u & 0xFFFFFFFFFFFFF) != 0 {
                    (u >> 63 << 31 | 0xFFu64 << 23 | u >> 29 & 0x7FFFFF) as i64
                } else {
                    (f64::from_bits(u) as f32).to_bits() as i64
                };
                return self.kop(ir::CK_FBITS, ty, bits, sp);
            }
            if l.kind != pick(bt == BuiltinType::BT_BOOL, iri::LF_BOOL, iri::LF_INT) {
                return ir::IR_NONE;
            }
            return self.kop(pick(bt == BuiltinType::BT_BOOL, ir::CK_BOOL, ir::CK_INT), ty, l.v, sp);
        }
        let mut argv = self.avget();
        let mut agg = ir::AGG_ARRAY;
        let mut item = DefId { module: 0, node: NODE_NONE };
        if y.kind == TypeKind::TYPE_ARRAY {
            for _i in 0..y.as_data.arr.len {
                argv.push(self.fold_value(y.as_data.arr.elem, leaves, at, k, sp));
            }
        } else {
            let mut dm: ModuleId = 0;
            let dn = self.proj_owner_decl(ty, &mut dm);
            let ag = self.p().module_ast_const(dm).ext_agg(dn);
            agg = pick(ag.is_tuple, ir::AGG_TUPLE, ir::AGG_STRUCT);
            item = DefId { module: dm, node: dn };
            for i in 0..ag.members.len {
                argv.push(self.fold_value(self.proj_field_ty(ty, i), leaves, at, k, sp));
            }
        }
        let mut op = ir::IR_NONE;
        if !argv.contains(&ir::IR_NONE) {
            let mut all_undef = argv.len() != 0;
            for i in 0..argv.len() {
                let ao = self.t.operands.at(argv[i] as usize);
                if ao.kind != ir::OP_CONST || self.t.constants.at(ao.data as usize).kind != ir::CK_UNDEF {
                    all_undef = false;
                    break;
                }
            }
            if all_undef {
                op = self.kop(ir::CK_UNDEF, ty, 0, sp);
            } else {
                op = self.finish_aggregate(agg, item, &argv, ty, sp, ir::IR_NONE);
            }
        }
        self.avput(argv);
        return op;
    }

    fn fold_variant(self: &mut Self, ty: TypeId, l: iri::Leaf, sp: tok::Span) ir::OperandId {
        let y = *self.f.ty(ty);
        if l.kind != iri::LF_INT {
            return ir::IR_NONE;
        }
        let ord = (unsafe &mut *(self.p().cir as *mut iri::Interp)).variant_of(y.module, y.as_data.decl, l.v);
        if ord < 0 {
            return ir::IR_NONE;
        }
        let ea = self.p().module_ast_const(y.module);
        let vd = DefId { module: y.module, node: ea.list(ea.ext(y.as_data.decl).aggregate.members)[ord as usize] };
        let argv = self.avget();
        let op = self.finish_aggregate(ir::AGG_VARIANT, vd, &argv, ty, sp, ir::IR_NONE);
        self.avput(argv);
        return op;
    }

    fn by_ref_param(self: &Self, target: DefId, pi: usize) bool {
        let fa = self.p().module_ast_const(target.module);
        let ps = fa.ext(target.node).function.params;
        if pi >= ps.len as usize {
            return false;
        }
        let pt = fa.type_of(fa.list(ps)[pi]);
        if pt == TYPE_NONE {
            return false;
        }
        let pk = fa.type_at(pt).kind;
        return pk == TypeKind::TYPE_REFERENCE || pk == TypeKind::TYPE_POINTER;
    }

    fn maybe_const(self: &Self, id: NodeId) bool {
        if id == NODE_NONE {
            return true;
        }
        let n = *self.f.node(id);
        let k = n.kind;
        if k == NodeKind::NODE_LITERAL || k == NodeKind::NODE_SIZEOF || k == NodeKind::NODE_ALIGNOF {
            return true;
        }
        if k == NodeKind::NODE_BINARY {
            let mut l = id;
            while self.f.node(l).kind == NodeKind::NODE_BINARY {
                if !self.maybe_const(self.f.node(l).as_data.binary.right) {
                    return false;
                }
                l = self.f.node(l).as_data.binary.left;
            }
            return self.maybe_const(l);
        }
        if k == NodeKind::NODE_UNARY {
            return self.maybe_const(n.as_data.unary.operand);
        }
        if k == NodeKind::NODE_CAST {
            return self.maybe_const(n.as_data.cast.expression);
        }
        if k == NodeKind::NODE_INDEX {
            return self.maybe_const(n.as_data.index.object) && self.maybe_const(n.as_data.index.index);
        }
        if k == NodeKind::NODE_ARRAY_LITERAL || k == NodeKind::NODE_TUPLE {
            for i in 0..n.as_data.array_literal.elements.len {
                if !self.maybe_const(self.f.list(n.as_data.array_literal.elements)[i as usize]) {
                    return false;
                }
            }
            return true;
        }
        if k == NodeKind::NODE_STRUCT_INITIALIZER {
            for i in 0..n.as_data.struct_initializer.fields.len {
                let fi = self.f.list(n.as_data.struct_initializer.fields)[i as usize];
                if !self.maybe_const(self.f.node(fi).as_data.field_initializer.value) {
                    return false;
                }
            }
            return true;
        }
        if k == NodeKind::NODE_CALL {
            let c = n.as_data.call;
            let ck = self.f.node(c.callee).kind;
            if ck == NodeKind::NODE_MEMBER && !self.f.node(c.callee).as_member().path {
                if !self.maybe_const(self.f.node(c.callee).as_data.member.object) {
                    return false;
                }
            } else if !self.maybe_const(c.callee) {
                return false;
            }
            let mut t = self.path_res(c.callee);
            switch self.f.call_info(id) {
                Some(v) => {
                    t = DefId { module: ci_module(v), node: ci_decl(v) };
                },
                None => {},
            }
            if t.node == NODE_NONE {
                return false;
            }
            let tk = self.decl_kind(t);
            if tk == NodeKind::NODE_FUNCTION && !self.p().module_ast_const(t.module).ext(t.node).function.is_const() || tk != NodeKind::NODE_FUNCTION && tk != NodeKind::NODE_VARIANT && tk != NodeKind::NODE_STRUCT {
                return false;
            }
            for i in 0..c.args.len {
                if !self.maybe_const(self.f.list(c.args)[i as usize]) {
                    return false;
                }
            }
            return true;
        }
        if k == NodeKind::NODE_MEMBER && !n.as_member().path {
            return self.maybe_const(n.as_data.member.object);
        }
        if k == NodeKind::NODE_IDENTIFIER || k == NodeKind::NODE_MEMBER || k == NodeKind::NODE_TYPE_PATH || k == NodeKind::NODE_GENERIC_SPECIALIZATION {
            let d = self.path_res(id);
            if d.node == NODE_NONE {
                return false;
            }
            let dk = self.decl_kind(d);
            if dk == NodeKind::NODE_FUNCTION || dk == NodeKind::NODE_VARIANT {
                return true;
            }
            if dk == NodeKind::NODE_CONST {
                let cd = self.p().module_ast_const(d.module).at_const(d.node).as_const_def();
                return cd.value != NODE_NONE && !cd.is_static_mut;
            }
            return false;
        }
        return false;
    }

    fn view_decls(self: &mut Self) ViewDecls {
        if !self.views.ok {
            let pk = self.p();
            let hs = pk.prelude_lookup("str", true);
            let hl = pk.prelude_lookup("Slice", true);
            let hm = pk.prelude_lookup("SliceMut", true);
            let hv = pk.prelude_lookup("Vector", true);
            let hg = pk.prelude_lookup("String", true);
            self.views = ViewDecls {
                ok: true,
                v_str: DefId { module: hs.mid, node: hs.node },
                v_slice: DefId { module: hl.mid, node: hl.node },
                v_slice_mut: DefId { module: hm.mid, node: hm.node },
                v_vector: DefId { module: hv.mid, node: hv.node },
                v_string: DefId { module: hg.mid, node: hg.node },
            };
        }
        return self.views;
    }

    pub(module) fn checked_view(self: &mut Self, ty: TypeId) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let y = *self.f.ty(ty);
        if y.kind == TypeKind::TYPE_SIMD {
            return true;
        }
        if y.kind == TypeKind::TYPE_STRUCT {
            let v = self.view_decls();
            return vd_is(v.v_str, y.as_data.decl, y.module);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *self.f.instance(y.as_data.inst);
        let v = self.view_decls();
        return vd_is(v.v_slice, it.decl, it.module) || vd_is(v.v_slice_mut, it.decl, it.module) || vd_is(
            v.v_vector,
            it.decl,
            it.module,
        ) || vd_is(v.v_string, it.decl, it.module);
    }

    pub(module) fn slice_view(self: &mut Self, ty: TypeId) bool {
        return self.view_kind(ty) != 0;
    }

    pub(module) fn view_kind(self: &mut Self, ty: TypeId) u32 {
        if ty == TYPE_NONE {
            return 0;
        }
        let y = *self.f.ty(ty);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return 0;
        }
        let it = *self.f.instance(y.as_data.inst);
        let v = self.view_decls();
        if vd_is(v.v_slice, it.decl, it.module) {
            return 1;
        }
        if vd_is(v.v_slice_mut, it.decl, it.module) {
            return 2;
        }
        return 0;
    }

    const fn storage_ty(self: &Self, ty: TypeId, natural: TypeId) TypeId {
        if natural != TYPE_NONE && self.f.ty(natural).kind == TypeKind::TYPE_ARRAY {
            return natural;
        }
        return ty;
    }

    fn deref_refs(self: &mut Self, base: ir::PlaceId) ir::PlaceId {
        let mut pl = base;
        let mut guard = 0;
        while guard < 3 {
            let ty = self.t.places.at(pl as usize).ty;
            if ty == TYPE_NONE {
                break;
            }
            let y = *self.f.ty(ty);
            if y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            let el = y.as_data.elem;
            pl = self.place_project(pl, ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: el });
            guard += 1;
        }
        return pl;
    }

    pub(module) const fn cast_kind(self: &Self, src: TypeId, dst: TypeId) u8 {
        let sk = pick(src == TYPE_NONE, TypeKind::TYPE_ERROR, self.f.ty(src).kind);
        let dk = pick(dst == TYPE_NONE, TypeKind::TYPE_ERROR, self.f.ty(dst).kind);
        if sk == TypeKind::TYPE_SIMD || dk == TypeKind::TYPE_SIMD {
            return ir::CAST_SIMD_ARRAY;
        }
        if sk == TypeKind::TYPE_MASK || dk == TypeKind::TYPE_MASK {
            return ir::CAST_MASK_BITS;
        }
        return ir::CAST_NUMERIC;
    }

    pub(module) fn vec_array_ty(self: &mut Self, t: TypeId) TypeId {
        let y = *self.f.ty(t);
        let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
        return sa.intern_array(TypeKind::TYPE_ARRAY, y.as_data.arr.elem, y.as_data.arr.len);
    }

    pub(module) fn bounds_check_len(
        self: &mut Self,
        iop: ir::OperandId,
        lop: ir::OperandId,
        item: NodeId,
        sp: tok::Span,
    ) ir::PlaceId {
        let ut = Ast::builtin(BuiltinType::BT_USIZE);
        let start = self.t.oper_pool.len() as u32;
        self.t.oper_pool.push(iop);
        self.t.oper_pool.push(lop);
        let mut rv = ir::rv(ir::RV_INTRINSIC, start, 2, ir::IN_BOUNDS, ut);
        rv.item.node = item;
        return self.rv_temp(rv, sp);
    }

    pub(module) fn len_temp(self: &mut Self, view: ir::PlaceId, sp: tok::Span) ir::PlaceId {
        let ut = Ast::builtin(BuiltinType::BT_USIZE);
        return self.rv_temp(ir::rv(ir::RV_LEN, view, 0, 0, ut), sp);
    }

    fn bounds_check(self: &mut Self, view: ir::PlaceId, iop: ir::OperandId, sp: tok::Span) ir::PlaceId {
        let t = self.peeled_view_ty(view);
        let vec = t != TYPE_NONE && self.f.ty(t).kind == TypeKind::TYPE_SIMD;
        let mut n: u64 = 0;
        if vec {
            n = self.f.lanes(self.f.ty(t));
        }
        let lop = if n != 0 {
            self.kop(ir::CK_INT, Ast::builtin(BuiltinType::BT_USIZE), n as i64, sp)
        } else {
            self.copy_op(self.len_temp(view, sp))
        };
        return self.bounds_check_len(iop, lop, pick(vec, ir::CHECK_LANES, NODE_NONE), sp);
    }

    fn lower_index_range_call(self: &mut Self, id: NodeId, m: u64) ir::PlaceId {
        let d = self.f.node(id).as_data.index;
        let sp = self.f.node(id).span;
        let md = DefId { module: (m >> 32) as ModuleId, node: (m & 0xFFFFFFFFu64) as NodeId };
        let lop = self.lower_expr(d.object);
        if lop == ir::IR_NONE {
            return ir::IR_NONE;
        }
        self.own_operand(lop, d.object);
        let recv = self.op_recv(md, lop, sp);
        let rd = self.f.node(d.index).as_pattern_range();
        let ut = Ast::builtin(BuiltinType::BT_USIZE);
        let mut sop = ir::IR_NONE;
        if rd.start != NODE_NONE {
            sop = self.lower_expr(rd.start);
        } else {
            sop = self.kop(ir::CK_INT, ut, 0, sp);
        }
        if sop == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let mut eop = ir::IR_NONE;
        if rd.end != NODE_NONE {
            eop = self.lower_expr(rd.end);
        } else {
            let lm = self.f.op_method(d.index).unwrap();
            let mut lv = self.avget();
            lv.push(recv);
            let start = self.pool_ops(&lv);
            self.avput(lv);
            let ts = self.body.targ_pool.len() as u32;
            let tn = self.copy_targs(d.index);
            eop = self.emit_call(
                DefId { module: (lm >> 32) as ModuleId, node: (lm & 0xFFFFFFFFu64) as NodeId },
                ir::IR_NONE,
                start,
                1,
                ts,
                tn,
                TYPE_NONE,
                TYPE_NONE,
                ut,
                sp,
            );
        }
        if eop == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let mut argv = self.avget();
        argv.push(sop);
        argv.push(eop);
        argv.push(self.kop(ir::CK_BOOL, Ast::builtin(BuiltinType::BT_BOOL), rd.inclusive as i64, sp));
        let rop = self.finish_aggregate(
            ir::AGG_STRUCT,
            DefId { module: 0, node: NODE_NONE },
            &argv,
            self.nty(d.index),
            sp,
            ir::IR_NONE,
        );
        self.avput(argv);
        if rop == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let res = self.lower_op_call_ops(id, md.module, md.node, recv, rop, self.nty(id), ir::IR_NONE);
        if res == ir::IR_NONE {
            return ir::IR_NONE;
        }
        return self.spill(res, sp);
    }

    const fn writes_since(self: &Self, from: usize) bool {
        for i in from..self.t.statements.len() {
            let st = *self.t.statements.at(i);
            if st.kind == ir::ST_ASSIGN {
                let pl = *self.t.places.at(st.place as usize);
                if pl.proj_len != 0 || self.t.locals.at(pl.base as usize).storage != ir::LS_TEMP {
                    return true;
                }
            }
        }
        return false;
    }

    fn recheck_indices(self: &mut Self, base: ir::PlaceId, sp: tok::Span) ir::PlaceId {
        let bp = *self.t.places.at(base as usize);
        let mut pl = self.place_of_local(bp.base);
        for i in 0..bp.proj_len {
            let mut pj = *self.t.projections.at((bp.proj_start + i) as usize);
            let vt = self.peeled_view_ty(pl);
            if pj.kind == ir::PJ_INDEX_OP && self.checked_view(vt) {
                pj.data = self.copy_op(self.bounds_check(pl, pj.data, sp));
            } else if pj.kind == ir::PJ_INDEX_CONST && self.checked_view(vt) && self.f.ty(vt).kind != TypeKind::TYPE_SIMD {
                let _ = self.bounds_check(
                    pl,
                    self.kop(ir::CK_INT, Ast::builtin(BuiltinType::BT_USIZE), pj.data, sp),
                    sp,
                );
            }
            pl = self.place_project(pl, pj);
        }
        return pl;
    }

    // Lower an indexing expression `obj[idx]` to a Core IR `PlaceId`, handling overloaded `Index`/`IndexMut`
    // methods, range slicing (`RV_SLICE` with `IN_RANGE_BOUNDS` for arrays), constant indices (`PJ_INDEX_CONST`),
    // and dynamic indices (`PJ_INDEX_OP`) with re-checking if evaluating `idx` had side effects.
    fn lower_index_place(self: &mut Self, id: NodeId) ir::PlaceId {
        // Phase 1: dispatch overloaded `Index`/`IndexMut` trait methods.
        let d = self.f.node(id).as_data.index;
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        switch self.f.op_method(id) {
            Some(m) => {
                if self.f.node(d.index).kind == NodeKind::NODE_RANGE {
                    return self.lower_index_range_call(id, m);
                }
                let lop = self.lower_expr(d.object);
                if lop == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                self.own_operand(lop, d.object);
                let ma = self.p().module_ast_const((m >> 32) as ModuleId);
                let mf = ma.ext((m & 0xFFFFFFFFu64) as NodeId).function;
                let mut q = TypeQualifier::TYPE_QUAL_NONE as u8;
                if mf.returns.len == 1 {
                    let rn = ma.at_const(ma.slot_type_node(ma.list(mf.returns)[0]));
                    if rn.kind == NodeKind::NODE_REFERENCE_TYPE && rn.as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_MUT {
                        q = TypeQualifier::TYPE_QUAL_MUT as u8;
                    }
                }
                let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
                let rty = sa.intern_type(Ty { kind: TYPE_REFERENCE, qualifier: q, as_data: TyAs { elem: ty } });
                let res = self.lower_op_call_from(
                    id,
                    (m >> 32) as ModuleId,
                    (m & 0xFFFFFFFFu64) as NodeId,
                    lop,
                    d.index,
                    rty,
                    false,
                    ir::IR_NONE,
                );
                if res == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                let rpl = self.spill(res, sp);
                return self.place_project(rpl, ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: ty });
            },
            None => {},
        }
        // Phase 2: lower range-slice indexing `base[lo..hi]` into `RV_SLICE` (with explicit range bounds for fixed arrays).
        let mut base = self.lower_place(d.object);
        if base == ir::IR_NONE {
            return ir::IR_NONE;
        }
        if self.f.node(d.index).kind == NodeKind::NODE_RANGE {
            let rd = self.f.node(d.index).as_pattern_range();
            let mut sop = ir::IR_NONE;
            if rd.start != NODE_NONE {
                sop = self.lower_expr(rd.start);
                if sop == ir::IR_NONE {
                    return ir::IR_NONE;
                }
            }
            let mut eop = ir::IR_NONE;
            if rd.end != NODE_NONE {
                eop = self.lower_expr(rd.end);
                if eop == ir::IR_NONE {
                    return ir::IR_NONE;
                }
            }
            let mut fl: u8 = 0;
            if rd.inclusive {
                fl = 1;
            }
            self.tp(ir::TP_SLICE, 0, id);
            let pvt = self.peeled_view_ty(base);
            if pvt != TYPE_NONE && self.f.ty(pvt).kind == TypeKind::TYPE_ARRAY {
                let ut = Ast::builtin(BuiltinType::BT_USIZE);
                let vbase = self.deref_refs(base);
                let lpl = self.len_temp(vbase, sp);
                if sop == ir::IR_NONE {
                    sop = self.kop(ir::CK_INT, ut, 0, sp);
                }
                let mut excl = eop;
                if eop == ir::IR_NONE {
                    excl = self.copy_op(lpl);
                } else if rd.inclusive {
                    let lop0 = self.copy_op(lpl);
                    let ck = self.bounds_check_len(eop, lop0, NODE_NONE, sp);
                    let one = self.kop(ir::CK_INT, ut, 1, sp);
                    let ckop = self.copy_op(ck);
                    let etpl = self.rv_temp(ir::rv(ir::RV_BINARY, ckop, one, tt::TokenType::Plus as u8, ut), sp);
                    excl = self.copy_op(etpl);
                }
                let lop1 = self.copy_op(lpl);
                let start = self.t.oper_pool.len() as u32;
                self.t.oper_pool.push(sop);
                self.t.oper_pool.push(excl);
                self.t.oper_pool.push(lop1);
                let vtpl = self.rv_temp(ir::rv(ir::RV_INTRINSIC, start, 3, ir::IN_RANGE_BOUNDS, ut), sp);
                eop = self.copy_op(vtpl);
                fl = 0;
            }
            let sbase = self.deref_refs(base);
            return self.rv_temp(
                ir::Rvalue {
                    kind: ir::RV_SLICE,
                    a: sbase,
                    b: sop,
                    c: fl,
                    target: ty,
                    item: DefId { module: 0, node: eop },
                },
                sp,
            );
        }
        // Phase 3: lower scalar indexing, re-checking outer indices if evaluating `idx` mutated state, then emit bounds check + projection.
        base = self.deref_refs(base);
        let mut ety = ty;
        if self.slice_view(ty) {
            let by = *self.f.ty(self.t.places.at(base as usize).ty);
            if by.kind == TypeKind::TYPE_ARRAY {
                ety = self.storage_ty(ty, by.as_data.arr.elem);
            } else if by.kind == TypeKind::TYPE_INSTANCE {
                ety = self.storage_ty(ty, self.f.instance(by.as_data.inst).args[0]);
            }
        }
        let blk = self.cur;
        let nst = self.t.statements.len();
        let iop = self.lower_expr(d.index);
        if iop == ir::IR_NONE {
            return ir::IR_NONE;
        }
        if self.cur != blk || self.writes_since(nst) {
            base = self.recheck_indices(base, sp);
        }
        {
            let op = *self.t.operands.at(iop as usize);
            if op.kind == ir::OP_CONST {
                let cn = *self.t.constants.at(op.data as usize);
                if cn.kind == ir::CK_INT && cn.raw.end > cn.raw.start {
                    let mut dec = true;
                    for i in cn.raw.start..cn.raw.end {
                        let ch = self.src[i as usize];
                        if ch < b'0' || ch > b'9' {
                            dec = false;
                        }
                    }
                    if dec && cn.val >= 0 {
                        let vt = self.peeled_view_ty(base);
                        if self.checked_view(vt) && self.f.ty(vt).kind != TypeKind::TYPE_SIMD {
                            let _ = self.bounds_check(base, iop, sp);
                        }
                        return self.place_project(
                            base,
                            ir::Projection { kind: ir::PJ_INDEX_CONST, data: cn.val as u32, sub: 0, ty: ety },
                        );
                    }
                }
            }
        }
        let mut iop_use = iop;
        if self.checked_view(self.peeled_view_ty(base)) || self.f.index_checked(id) {
            let ck1 = self.bounds_check(base, iop, sp);
            iop_use = self.copy_op(ck1);
        }
        return self.place_project(base, ir::Projection { kind: ir::PJ_INDEX_OP, data: iop_use, sub: 0, ty: ety });
    }

    pub(module) fn lower_match(self: &mut Self, id: NodeId, dest: ir::PlaceId) bool {
        let d = self.f.node(id).as_data.match_expr;
        let sp = self.f.node(id).span;
        let taken = self.bc_profile_arm(d);
        let depth = self.ext_depth_for(id);
        if taken != NODE_NONE {
            self.scope_enter();
            self.lower_arm(taken, dest, depth);
            self.scope_exit();
            return self.err.len() == 0;
        }
        self.tp(ir::TP_MARK_PUSH, 0, id);
        let sty = self.nty(d.value);
        let mut by_value = false;
        let mut user = false;
        if sty != TYPE_NONE {
            let sk = self.f.ty(sty).kind;
            user = sk != TypeKind::TYPE_REFERENCE && sk != TypeKind::TYPE_POINTER;
            by_value = user && sk != TypeKind::TYPE_BUILTIN;
        }
        let mut guarded = false;
        for i in 0..d.arms.len {
            guarded = guarded || self.f.node(self.f.list(d.arms)[i as usize]).as_data.match_arm.guard != NODE_NONE;
        }
        let s0 = self.t.statements.len() as u32;
        let b0 = self.t.blocks.len() as u32;
        let blk0 = self.cur;
        let mut vpl = self.scrutinee_local(d.value);
        if by_value || guarded || vpl == ir::IR_NONE {
            vpl = self.value_temp(d.value, user, sp);
        }
        if vpl == ir::IR_NONE {
            return false;
        }
        let rid = self.built_def(vpl, s0, b0, blk0);
        if rid != ir::IR_NONE {
            self.note_known(self.t.places.at(vpl as usize).base, rid);
        }
        let mut own = ir::IR_NONE;
        if by_value {
            own = self.t.places.at(vpl as usize).base;
            let mut ld = *self.t.locals.at(own as usize);
            ld.decl = id;
            self.t.locals.set(own as usize, ld);
        }
        let mut orig_own = ir::IR_NONE;
        let mv_ptr = self.f.match_view(id);
        if mv_ptr != null {
            let mv = unsafe *mv_ptr;
            let sv = self.pat_deref(vpl);
            let recv = self.emit_ref_of(sv, sp);
            let vty = self.proj_subst_ty(mv.view_ty);
            let view_pl = self.emit_pat_call(mv.view_md, recv, ir::IR_NONE, TYPE_NONE, vty, sp);
            orig_own = own;
            vpl = view_pl;
            let vk = self.f.ty(vty).kind;
            if vk != TypeKind::TYPE_REFERENCE && vk != TypeKind::TYPE_POINTER && vk != TypeKind::TYPE_BUILTIN {
                own = self.t.places.at(view_pl as usize).base;
                let mut ld = *self.t.locals.at(own as usize);
                ld.decl = id;
                self.t.locals.set(own as usize, ld);
            } else {
                own = ir::IR_NONE;
            }
        }
        let ax9: u32 = ast::pick(dest != ir::IR_NONE, 1, 0);
        self.tp(ir::TP_MATCH_PRE, ax9, id);
        let mut sequential = false;
        for i in 0..d.arms.len {
            let ad = self.f.node(self.f.list(d.arms)[i as usize]).as_data.match_arm;
            if ad.guard != NODE_NONE || self.or_pattern_binds(ad.pattern) || self.has_nested_match_view(ad.pattern) {
                sequential = true;
            }
        }
        if !sequential {
            let mut cx = pat::PatCx::new(self.p(), self.f.a(), self.src);
            for i in 0..d.arms.len {
                let ad = self.f.node(self.f.list(d.arms)[i as usize]).as_data.match_arm;
                cx.add_arm(ad.pattern, i);
            }
            let tree = cx.build_tree();
            if tree.ok {
                self.lower_match_tree(id, dest, vpl, orig_own, own, &cx, &tree);
                self.tp(ir::TP_MATCH_POST, 0, id);
                return self.err.len() == 0;
            }
        }
        let join = self.open_block();
        for i in 0..d.arms.len {
            let arm = self.f.list(d.arms)[i as usize];
            let ad = self.f.node(arm).as_data.match_arm;
            let next_arm = self.open_block();
            self.scope_enter();
            self.own_scrutinee(orig_own);
            self.own_scrutinee(own);
            self.tp(ir::TP_ARM, i, arm);
            let bmark = self.moved_binds.len();
            self.lower_pattern_test(ad.pattern, vpl, next_arm);
            if self.err.len() != 0 {
                return false;
            }
            let bend = self.moved_binds.len();
            if ad.guard != NODE_NONE {
                let gop = self.lower_expr(ad.guard);
                if gop == ir::IR_NONE {
                    return false;
                }
                let ok_b = self.open_block();
                if own == ir::IR_NONE {
                    self.branch_bool(gop, ok_b, next_arm, sp);
                } else {
                    let back = self.open_block();
                    self.branch_on(gop, ok_b, back, back, sp);
                    for k in bmark..bend {
                        let l = (self.moved_binds[k] >> 32) as ir::LocalId;
                        let lk = self.f.ty(self.t.locals.at(l as usize).ty).kind;
                        if lk != TypeKind::TYPE_BUILTIN && lk != TypeKind::TYPE_POINTER && lk != TypeKind::TYPE_REFERENCE {
                            let src = self.moved_binds[k] as ir::PlaceId;
                            let op = self.copy_op(self.place_of_local(l));
                            self.assign(src, self.rv_use(op, self.t.locals.at(l as usize).ty), sp);
                        }
                    }
                    self.seal(ir::goto_term(next_arm, sp), ok_b);
                }
            }
            self.moved_binds.truncate(bmark);
            if dest != ir::IR_NONE {
                self.lower_value_into(ad.body, dest, depth);
            } else {
                self.lower_stmt(ad.body);
            }
            self.tp(ir::TP_ARM_END, i, arm);
            self.scope_exit();
            if self.err.len() != 0 {
                return false;
            }
            self.seal(ir::goto_term(join, sp), next_arm);
        }
        self.tp(ir::TP_MATCH_POST, 0, id);
        let u = ir::term0(ir::TM_UNREACHABLE, sp);
        self.seal(u, join);
        return true;
    }

    fn scrutinee_local(self: &mut Self, v: NodeId) ir::PlaceId {
        if self.f.node(v).kind != NodeKind::NODE_IDENTIFIER || !self.plain_value(v) {
            return ir::IR_NONE;
        }
        let r = self.f.res(v);
        if r.module != self.module || r.node == NODE_NONE {
            return ir::IR_NONE;
        }
        let l = self.local_of(r.node);
        if l == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let st = self.t.locals.at(l as usize).storage;
        if st != ir::LS_USER && st != ir::LS_ARG {
            return ir::IR_NONE;
        }
        return self.place_of_local(l);
    }

    fn own_scrutinee(self: &mut Self, own: ir::LocalId) {
        if own != ir::IR_NONE {
            self.scope_locals.push(own);
        }
    }

    pub(module) fn require(self: &mut Self, cond: ir::OperandId, on_fail: ir::BlockId, sp: tok::Span) {
        let ok_b = self.open_block();
        self.branch_bool(cond, ok_b, on_fail, sp);
    }

    pub(module) fn eq_test(self: &mut Self, v: ir::PlaceId, rhs: ir::OperandId, sp: tok::Span) ir::OperandId {
        return self.cmp_test(v, rhs, tt::TokenType::EqualEqual, sp);
    }

    pub(module) fn variant_test(self: &mut Self, v: ir::PlaceId, vd: DefId, sp: tok::Span, payload: &mut ir::PlaceId) ir::OperandId {
        let mut ord: i64 = 0;
        let en = self.p().variant_enum(vd, &mut ord);
        if ord < 0 {
            self.fail_at("variant-ordinal", vd.node);
            return ir::IR_NONE;
        }
        let vty = self.t.places.at(v as usize).ty;
        let mut tag: i64 = 0;
        let ut = self.tag_ty(vd.module, en, ord, &mut tag);
        let kv = self.place_variant(v);
        let cond = if kv.node != NODE_NONE {
            let hit = kv.module == vd.module && kv.node == vd.node;
            self.kop(ir::CK_BOOL, Ast::builtin(BuiltinType::BT_BOOL), pick(hit, 1i64, 0i64), sp)
        } else {
            let dp = self.rv_temp(ir::rv(ir::RV_DISCRIMINANT, v, 0, 0, ut), sp);
            let ord_op = self.kop(ir::CK_INT, ut, tag, sp);
            self.eq_test(dp, ord_op, sp)
        };
        *payload = self.place_project(
            v,
            ir::Projection { kind: ir::PJ_DOWNCAST, data: ord as u32, sub: vd.node, ty: vty },
        );
        return cond;
    }

    fn pattern_binds(self: &Self, p: NodeId) bool {
        let k = self.f.node(p).kind;
        if k == NodeKind::NODE_PATTERN_NAME {
            let vd = self.f.res(self.f.node(p).as_data.pattern.name);
            let is_var = vd.node != NODE_NONE && self.decl_kind(vd) == NodeKind::NODE_VARIANT;
            if !is_var {
                return true;
            }
        }
        if k == NodeKind::NODE_PATTERN_REST {
            let rpat = self.f.node(p).as_data.pattern.name;
            return rpat != NODE_NONE && self.pattern_binds(rpat);
        }
        if k == NodeKind::NODE_PATTERN_NAME || k == NodeKind::NODE_PATTERN_TUPLE || k == NodeKind::NODE_PATTERN_STRUCT || k == NodeKind::NODE_PATTERN_OR || k == NodeKind::NODE_PATTERN_FIELD || k == NodeKind::NODE_PATTERN_SLICE {
            let ch = self.f.node(p).as_data.pattern.children;
            for i in 0..ch.len {
                if self.pattern_binds(self.f.list(ch)[i as usize]) {
                    return true;
                }
            }
        }
        return false;
    }

    fn pat_deref(self: &mut Self, pl: ir::PlaceId) ir::PlaceId {
        let mut cur = pl;
        let mut y = *self.f.ty(self.t.places.at(cur as usize).ty);
        while y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            cur = self.place_project(cur, ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: y.as_data.elem });
            y = *self.f.ty(y.as_data.elem);
        }
        return cur;
    }

    fn emit_ref_of(self: &mut Self, pl: ir::PlaceId, sp: tok::Span) ir::OperandId {
        let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
        let rty = sa.intern_type(Ty { kind: TYPE_REFERENCE, as_data: TyAs { elem: self.t.places.at(pl as usize).ty } });
        return self.copy_op(self.rv_temp(ir::rv(ir::RV_REF, pl, 0, 0, rty), sp));
    }

    fn emit_pat_call(
        self: &mut Self,
        md: DefId,
        recv: ir::OperandId,
        arg1: ir::OperandId,
        iface: TypeId,
        ret_ty: TypeId,
        sp: tok::Span,
    ) ir::PlaceId {
        let mut argv = self.avget();
        argv.push(recv);
        if arg1 != ir::IR_NONE {
            argv.push(arg1);
        }
        let start = self.pool_ops(&argv);
        let n = argv.len() as u32;
        self.avput(argv);
        return self.emit_call_to(md, ir::IR_NONE, start, n, 0, 0, iface, TYPE_NONE, ret_ty, sp, ir::IR_NONE);
    }

    fn has_nested_match_view(self: &Self, p: NodeId) bool {
        if p == NODE_NONE {
            return false;
        }
        if self.f.match_view(p) != null {
            return true;
        }
        let k = self.f.node(p).kind;
        if k == NodeKind::NODE_PATTERN_NAME || k == NodeKind::NODE_PATTERN_TUPLE || k == NodeKind::NODE_PATTERN_STRUCT || k == NodeKind::NODE_PATTERN_OR || k == NodeKind::NODE_PATTERN_FIELD || k == NodeKind::NODE_PATTERN_SLICE {
            let ch = self.f.node(p).as_data.pattern.children;
            for i in 0..ch.len {
                if self.has_nested_match_view(self.f.list(ch)[i as usize]) {
                    return true;
                }
            }
        }
        return false;
    }

    fn lower_pattern_test(self: &mut Self, p: NodeId, v: ir::PlaceId, on_fail: ir::BlockId) {
        if self.err.len() != 0 || p == NODE_NONE {
            return;
        }
        let mv_ptr = self.f.match_view(p);
        if mv_ptr != null {
            let sp = self.f.node(p).span;
            let mv = unsafe *mv_ptr;
            let sv = self.pat_deref(v);
            let recv = self.emit_ref_of(sv, sp);
            let vty = self.proj_subst_ty(mv.view_ty);
            let view_pl = self.emit_pat_call(mv.view_md, recv, ir::IR_NONE, TYPE_NONE, vty, sp);
            let vk = self.f.ty(vty).kind;
            if vk != TypeKind::TYPE_REFERENCE && vk != TypeKind::TYPE_POINTER && vk != TypeKind::TYPE_BUILTIN {
                let vl = self.t.places.at(view_pl as usize).base;
                self.scope_locals.push(vl);
                let fail_b = self.open_block();
                self.lower_pattern_test_body(p, view_pl, fail_b);
                let cont_b = self.open_block();
                self.seal(ir::goto_term(cont_b, sp), fail_b);
                self.stmt(
                    ir::Statement {
                        kind: ir::ST_STORAGE_DEAD,
                        place: ir::IR_NONE,
                        rvalue: ir::IR_NONE,
                        a: vl,
                        span: sp,
                    },
                );
                self.seal(ir::goto_term(on_fail, sp), cont_b);
            } else {
                self.lower_pattern_test_body(p, view_pl, on_fail);
            }
            return;
        }
        self.lower_pattern_test_body(p, v, on_fail);
    }

    // Emit control flow testing AST pattern `p` against place `v`, branching to `on_fail` on mismatch and
    // binding matched identifiers in the current block on success.
    // Handles wildcards, names/variants, literals, ranges, tuples, structs, array/slice patterns (with `..rest`), and `|` or-patterns.
    fn lower_pattern_test_body(self: &mut Self, p: NodeId, v: ir::PlaceId, on_fail: ir::BlockId) {
        // Phase 1: handle wildcards, bindings, unit variants, literals, and scalar range patterns.
        if self.err.len() != 0 || p == NODE_NONE {
            return;
        }
        let k = self.f.node(p).kind;
        let sp = self.f.node(p).span;
        if k == NodeKind::NODE_PATTERN_WILDCARD {
            return;
        }
        if k == NodeKind::NODE_IDENTIFIER {
            self.bind_name(p, v, sp);
            return;
        }
        if k == NodeKind::NODE_PATTERN_NAME {
            let pd = self.f.node(p).as_data.pattern;
            let vd = self.f.res(pd.name);
            if vd.node != NODE_NONE && self.decl_kind(vd) == NodeKind::NODE_VARIANT {
                let mut payload = ir::IR_NONE;
                let cond = self.variant_test(self.pat_deref(v), vd, sp, &mut payload);
                if cond == ir::IR_NONE {
                    return;
                }
                self.require(cond, on_fail, sp);
                return;
            }
            if pd.children.len != 0 {
                self.lower_pattern_test(self.f.list(pd.children)[0], v, on_fail);
            }
            self.bind_name(p, v, sp);
            return;
        }
        if k == NodeKind::NODE_PATTERN_LITERAL {
            let val = self.f.node(p).as_data.single.value;
            let lop = self.lower_expr(val);
            if lop == ir::IR_NONE {
                return;
            }
            let cond = self.eq_test(self.pat_deref(v), lop, sp);
            self.require(cond, on_fail, sp);
            return;
        }
        if k == NodeKind::NODE_PATTERN_RANGE {
            let rd = self.f.node(p).as_pattern_range();
            let rv = self.pat_deref(v);
            if rd.start != NODE_NONE {
                let lo = self.pattern_bound(rd.start);
                let lop = self.lower_expr(lo);
                if lop == ir::IR_NONE {
                    return;
                }
                let cond = self.cmp_test(rv, lop, tt::TokenType::GreaterThanEqual, sp);
                self.require(cond, on_fail, sp);
            }
            if rd.end != NODE_NONE {
                let hi = self.pattern_bound(rd.end);
                let hop = self.lower_expr(hi);
                if hop == ir::IR_NONE {
                    return;
                }
                let rel: tt::TokenType = pick(rd.inclusive, tt::TokenType::LessThanEqual, tt::TokenType::LessThan);
                let cond = self.cmp_test(rv, hop, rel, sp);
                self.require(cond, on_fail, sp);
            }
            return;
        }
        // Phase 2: destructure tuple and struct/enum-variant compound patterns recursively.
        if k == NodeKind::NODE_PATTERN_TUPLE {
            let pd = self.f.node(p).as_data.pattern;
            if pd.name == NODE_NONE && pd.children.len == 1 {
                self.lower_pattern_test(self.f.list(pd.children)[0], v, on_fail);
                return;
            }
            let dv = self.pat_deref(v);
            let base = self.pat_variant_base(pd.name, dv, on_fail, sp);
            if base == ir::IR_NONE {
                return;
            }
            for i in 0..pd.children.len {
                let c = self.f.list(pd.children)[i as usize];
                let cpl = self.tuple_field(base, i, c);
                self.lower_pattern_test(c, cpl, on_fail);
                if self.err.len() != 0 {
                    return;
                }
            }
            if dv == v {
                self.mention_parts(v, base);
            }
            return;
        }
        if k == NodeKind::NODE_PATTERN_STRUCT {
            let pd = self.f.node(p).as_data.pattern;
            let dv = self.pat_deref(v);
            let base = self.pat_variant_base(pd.name, dv, on_fail, sp);
            if base == ir::IR_NONE {
                return;
            }
            if dv == v {
                self.mention_parts(v, base);
            }
            for i in 0..pd.children.len {
                let fid = self.f.list(pd.children)[i as usize];
                let fpd = self.f.node(fid).as_data.pattern;
                if fpd.children.len == 0 {
                    continue;
                }
                let subp = self.f.list(fpd.children)[0];
                let mut fsub = NODE_NONE;
                if fpd.name != NODE_NONE {
                    let fd = self.f.res(fpd.name);
                    if fd.node != NODE_NONE && self.decl_kind(fd) == NodeKind::NODE_FIELD {
                        fsub = fd.node;
                    }
                }
                let fpl = self.struct_field(base, i, fsub, subp);
                self.lower_pattern_test(subp, fpl, on_fail);
                if self.err.len() != 0 {
                    return;
                }
            }
            return;
        }
        // Phase 3: lower fixed-array and slice patterns (prefix, suffix, optional `..rest` subslice) and `|` or-patterns.
        if k == NodeKind::NODE_PATTERN_SLICE {
            let pd = self.f.node(p).as_data.pattern;
            let sv = self.pat_deref(v);
            let sty = self.t.places.at(sv as usize).ty;
            let sy = *self.f.ty(sty);
            let is_arr = sy.kind == TypeKind::TYPE_ARRAY;
            let spu_ptr = if is_arr {
                null
            } else {
                self.f.seq_pat(p)
            };
            if !is_arr && spu_ptr == null {
                self.fail_at("slice-pattern-type", p);
                return;
            }
            let elem_ty = if is_arr {
                sy.as_data.arr.elem
            } else {
                self.proj_subst_ty(unsafe (*spu_ptr).elem_ty)
            };
            let mut pre = Vector::<NodeId>::new();
            let mut suf = Vector::<NodeId>::new();
            let mut rest_node = NODE_NONE;
            for i in 0..pd.children.len {
                let cid = self.f.list(pd.children)[i as usize];
                if self.f.node(cid).kind == NodeKind::NODE_PATTERN_REST {
                    rest_node = cid;
                } else if rest_node == NODE_NONE {
                    pre.push(cid);
                } else {
                    suf.push(cid);
                }
            }
            let plen = pre.len() as u32;
            let slen = suf.len() as u32;
            let min_len = plen + slen;
            let ut = Ast::builtin(BuiltinType::BT_USIZE);
            let rpat = if rest_node != NODE_NONE {
                self.f.node(rest_node).as_data.pattern.name
            } else {
                NODE_NONE
            };
            if is_arr {
                for j in 0..plen {
                    let epl = self.place_project(
                        sv,
                        ir::Projection { kind: ir::PJ_INDEX_CONST, data: j, sub: 0, ty: elem_ty },
                    );
                    self.lower_pattern_test(pre[j as usize], epl, on_fail);
                    if self.err.len() != 0 {
                        return;
                    }
                }
                for k2 in 0..slen {
                    let idx = sy.as_data.arr.len - slen + k2;
                    let epl = self.place_project(
                        sv,
                        ir::Projection { kind: ir::PJ_INDEX_CONST, data: idx, sub: 0, ty: elem_ty },
                    );
                    self.lower_pattern_test(suf[k2 as usize], epl, on_fail);
                    if self.err.len() != 0 {
                        return;
                    }
                }
                if rpat != NODE_NONE {
                    let rty = self.nty(rest_node);
                    let start_op = self.kop(ir::CK_INT, ut, plen, sp);
                    let end_op = self.kop(ir::CK_INT, ut, sy.as_data.arr.len - slen, sp);
                    let sub_pl = self.rv_temp(
                        ir::Rvalue {
                            kind: ir::RV_SLICE,
                            a: sv,
                            b: start_op,
                            c: 0,
                            target: rty,
                            item: DefId { module: 0, node: end_op },
                        },
                        sp,
                    );
                    self.bind_name(rpat, sub_pl, sp);
                }
                return;
            }
            let spu = unsafe *spu_ptr;
            let rest_ty = self.proj_subst_ty(spu.rest_ty);
            let range_ty = self.proj_subst_ty(spu.range_ty);
            let index_bc = self.proj_subst_ty(spu.index_bc);
            let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
            let elem_ref_ty = sa.intern_type(Ty { kind: TYPE_REFERENCE, as_data: TyAs { elem: elem_ty } });
            let need_len = rest_node == NODE_NONE || min_len > 0 || slen > 0 || rpat != NODE_NONE;
            let mut len_pl = ir::IR_NONE;
            if need_len {
                let lrecv = self.emit_ref_of(sv, sp);
                len_pl = self.emit_pat_call(spu.len_md, lrecv, ir::IR_NONE, TYPE_NONE, ut, sp);
                if rest_node == NODE_NONE {
                    let cop = self.kop(ir::CK_INT, ut, min_len, sp);
                    let cond = self.eq_test(len_pl, cop, sp);
                    self.require(cond, on_fail, sp);
                } else if min_len > 0 {
                    let cop = self.kop(ir::CK_INT, ut, min_len, sp);
                    let cond = self.cmp_test(len_pl, cop, tt::TokenType::GreaterThanEqual, sp);
                    self.require(cond, on_fail, sp);
                }
            }
            for j in 0..plen {
                let jop = self.kop(ir::CK_INT, ut, j, sp);
                let rcv = self.emit_ref_of(sv, sp);
                let ref_pl = self.emit_pat_call(spu.index_md, rcv, jop, index_bc, elem_ref_ty, sp);
                let epl = self.place_project(
                    ref_pl,
                    ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: elem_ty },
                );
                self.lower_pattern_test(pre[j as usize], epl, on_fail);
                if self.err.len() != 0 {
                    return;
                }
            }
            for k2 in 0..slen {
                let rem = self.kop(ir::CK_INT, ut, slen - k2, sp);
                let ipl = self.rv_temp(
                    ir::rv(ir::RV_BINARY, self.copy_op(len_pl), rem, tt::TokenType::Minus as u8, ut),
                    sp,
                );
                let rcv = self.emit_ref_of(sv, sp);
                let ref_pl = self.emit_pat_call(spu.index_md, rcv, self.copy_op(ipl), index_bc, elem_ref_ty, sp);
                let epl = self.place_project(
                    ref_pl,
                    ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: elem_ty },
                );
                self.lower_pattern_test(suf[k2 as usize], epl, on_fail);
                if self.err.len() != 0 {
                    return;
                }
            }
            if rpat != NODE_NONE {
                let start_op = self.kop(ir::CK_INT, ut, plen, sp);
                let end_op = if slen == 0 {
                    self.copy_op(len_pl)
                } else {
                    let sub_c = self.kop(ir::CK_INT, ut, slen, sp);
                    let epl2 = self.rv_temp(
                        ir::rv(ir::RV_BINARY, self.copy_op(len_pl), sub_c, tt::TokenType::Minus as u8, ut),
                        sp,
                    );
                    self.copy_op(epl2)
                };
                let mut rargs = self.avget();
                rargs.push(start_op);
                rargs.push(end_op);
                rargs.push(self.kop(ir::CK_BOOL, Ast::builtin(BuiltinType::BT_BOOL), 0, sp));
                let rop = self.finish_aggregate(
                    ir::AGG_STRUCT,
                    DefId { module: 0, node: NODE_NONE },
                    &rargs,
                    range_ty,
                    sp,
                    ir::IR_NONE,
                );
                self.avput(rargs);
                if rop == ir::IR_NONE {
                    return;
                }
                let rcv = self.emit_ref_of(sv, sp);
                let sub_pl = self.emit_pat_call(spu.range_md, rcv, rop, index_bc, rest_ty, sp);
                self.bind_name(rpat, sub_pl, sp);
            }
            return;
        }
        if k == NodeKind::NODE_PATTERN_OR {
            let pd = self.f.node(p).as_data.pattern;
            if self.pattern_binds(p) {
                self.fail_at("or-pattern-binding", p);
                return;
            }
            if pd.children.len == 0 {
                return;
            }
            let ok_b = self.open_block();
            for i in 0..pd.children.len {
                let c = self.f.list(pd.children)[i as usize];
                let last = i == pd.children.len - 1;
                let next_alt: ir::BlockId = if last {
                    on_fail
                } else {
                    self.open_block()
                };
                self.lower_pattern_test(c, v, next_alt);
                if self.err.len() != 0 {
                    return;
                }
                let cont: ir::BlockId = pick(last, ok_b, next_alt);
                self.seal(ir::goto_term(ok_b, sp), cont);
            }
            return;
        }
        self.fail_at("pattern-kind", p);
    }

    fn or_pattern_binds(self: &Self, p: NodeId) bool {
        if p == NODE_NONE {
            return false;
        }
        let k = self.f.node(p).kind;
        if k == NodeKind::NODE_PATTERN_OR {
            return self.pattern_binds(p);
        }
        if k == NodeKind::NODE_PATTERN_NAME || k == NodeKind::NODE_PATTERN_TUPLE || k == NodeKind::NODE_PATTERN_STRUCT || k == NodeKind::NODE_PATTERN_FIELD || k == NodeKind::NODE_PATTERN_SLICE {
            let ch = self.f.node(p).as_data.pattern.children;
            for i in 0..ch.len {
                if self.or_pattern_binds(self.f.list(ch)[i as usize]) {
                    return true;
                }
            }
        }
        return false;
    }

    fn place_of_path(self: &mut Self, t: &pat::DecisionTree, pid: u32, vpl: ir::PlaceId, cache: &mut Vector<u32>) ir::PlaceId {
        if cache[pid as usize] != ir::IR_NONE {
            return cache[pid as usize];
        }
        let path = *t.paths.at(pid as usize);
        let mut base = vpl;
        if path.parent != pat::P_NONE {
            base = self.place_of_path(t, path.parent, vpl, cache);
        }
        if path.parent != pat::P_NONE || path.downcast >= 0 || path.fdecl != NODE_NONE || path.pat != NODE_NONE {
            base = self.pat_deref(base);
            let bty = self.t.places.at(base as usize).ty;
            let mut ty = bty;
            let mut pt = TYPE_NONE;
            if path.downcast >= 0 {
                pt = self.proj_payload_ty(bty, path.downcast, path.field);
            } else if path.fdecl != NODE_NONE {
                let mut om: ModuleId = 0;
                if self.proj_owner_decl(bty, &mut om) != NODE_NONE {
                    pt = self.proj_member_ty(bty, om, path.fdecl);
                }
            } else {
                pt = self.proj_field_ty(bty, path.field);
            }
            if pt != TYPE_NONE {
                ty = pt;
            } else if path.pat != NODE_NONE && self.nty(path.pat) != TYPE_NONE {
                ty = self.nty(path.pat);
            }
            if path.downcast >= 0 {
                base = self.place_project(
                    base,
                    ir::Projection { kind: ir::PJ_DOWNCAST, data: path.downcast as u32, sub: path.vdecl.node, ty: bty },
                );
            }
            let mut fsub2 = path.fdecl;
            if fsub2 != NODE_NONE {
                let fdk = self.decl_kind(DefId { module: path.vdecl.module, node: fsub2 });
                if fdk != NodeKind::NODE_FIELD {
                    fsub2 = NODE_NONE;
                }
            } else if path.downcast < 0 {
                fsub2 = self.named_member(bty, path.field);
            }
            base = self.place_project(
                base,
                ir::Projection { kind: ir::PJ_FIELD, data: member_data(fsub2, path.field), sub: fsub2, ty: ty },
            );
        }
        cache.set(pid as usize, base);
        return base;
    }

    pub(module) fn pattern_bind_total(self: &mut Self, p: NodeId, v: ir::PlaceId) {
        if p == NODE_NONE || self.err.len() != 0 {
            return;
        }
        let k = self.f.node(p).kind;
        let sp = self.f.node(p).span;
        if k == NodeKind::NODE_PATTERN_WILDCARD || k == NodeKind::NODE_PATTERN_LITERAL || k == NodeKind::NODE_PATTERN_RANGE {
            return;
        }
        if k == NodeKind::NODE_PATTERN_OR {
            return;
        }
        if k == NodeKind::NODE_IDENTIFIER {
            self.bind_name(p, v, sp);
            return;
        }
        if k == NodeKind::NODE_PATTERN_NAME {
            let pd = self.f.node(p).as_data.pattern;
            let vd = self.f.res(pd.name);
            if vd.node != NODE_NONE && self.decl_kind(vd) == NodeKind::NODE_VARIANT {
                return;
            }
            if pd.children.len != 0 {
                self.pattern_bind_total(self.f.list(pd.children)[0], v);
            }
            self.bind_name(p, v, sp);
            return;
        }
        if k == NodeKind::NODE_PATTERN_TUPLE || k == NodeKind::NODE_PATTERN_STRUCT {
            let pd = self.f.node(p).as_data.pattern;
            if k == NodeKind::NODE_PATTERN_TUPLE && pd.name == NODE_NONE && pd.children.len == 1 {
                self.pattern_bind_total(self.f.list(pd.children)[0], v);
                return;
            }
            let mut base = self.pat_deref(v);
            let by_value = base == v;
            let vd = if pd.name != NODE_NONE {
                self.f.res(pd.name)
            } else {
                DefId { module: 0, node: NODE_NONE }
            };
            let isv = vd.node != NODE_NONE && self.decl_kind(vd) == NodeKind::NODE_VARIANT;
            if isv {
                let mut ord: i64 = 0;
                let _ = self.p().variant_enum(vd, &mut ord);
                if ord >= 0 {
                    let bty = self.t.places.at(base as usize).ty;
                    base = self.place_project(
                        base,
                        ir::Projection { kind: ir::PJ_DOWNCAST, data: ord as u32, sub: vd.node, ty: bty },
                    );
                }
            }
            for i in 0..pd.children.len {
                let cid = self.f.list(pd.children)[i as usize];
                if k == NodeKind::NODE_PATTERN_STRUCT {
                    let fpd = self.f.node(cid).as_data.pattern;
                    if fpd.children.len == 0 {
                        continue;
                    }
                    let subp = self.f.list(fpd.children)[0];
                    let fpl = self.struct_field(base, i, self.f.res(fpd.name).node, subp);
                    self.pattern_bind_total(subp, fpl);
                } else {
                    let cpl = self.tuple_field(base, i, cid);
                    self.pattern_bind_total(cid, cpl);
                }
            }
            if by_value {
                self.mention_parts(v, base);
            }
        }
    }

    // Emit Core IR CFG blocks for compiled pattern `DecisionTree` node `node` matching scrutinee `vpl`.
    // Emits `TM_SWITCH` for enums/bools and dense integer switch plans, delegates string tables to `str_dispatch`,
    // and lowers sparse integer/range/literal tests to chained conditional branches terminating in `armb` or `TM_UNREACHABLE`.
    fn emit_tree(
        self: &mut Self,
        t: &pat::DecisionTree,
        cx: &pat::PatCx,
        node: u32,
        vpl: ir::PlaceId,
        cache: &mut Vector<u32>,
        armb: &Vector<u32>,
        cont: ir::BlockId,
        sp: tok::Span,
    ) {
        // Phase 1: emit leaves, unreachable failure nodes, and transparent tuple/struct projections.
        if self.err.len() != 0 {
            return;
        }
        let n = *t.nodes.at(node as usize);
        if n.kind == pat::DT_LEAF {
            self.seal(ir::goto_term(armb[n.arm as usize], sp), cont);
            return;
        }
        if n.kind == pat::DT_FAIL {
            self.seal(ir::term0(ir::TM_UNREACHABLE, sp), cont);
            return;
        }
        let k0 = cx.pats.at(t.edges.at(n.edge_start as usize).pat as usize).kind;
        if k0 == pat::PC_TUPLE || k0 == pat::PC_STRUCT {
            let child = t.edges.at(n.edge_start as usize).child;
            self.emit_tree(t, cx, child, vpl, cache, armb, cont, sp);
            return;
        }
        let pl = self.pat_deref(self.place_of_path(t, n.place, vpl, cache));
        // Phase 2: emit direct `TM_SWITCH` for enum discriminants (folding known variants) and booleans.
        if k0 == pat::PC_VARIANT || k0 == pat::PC_BOOL {
            let own = self.t.places.at(pl as usize).ty;
            let mut tags = self.avget();
            let mut tm9: ModuleId = 0;
            let td9 = if k0 == pat::PC_VARIANT {
                self.proj_owner_decl(own, &mut tm9)
            } else {
                NODE_NONE
            };
            let mut signed = false;
            if td9 != NODE_NONE {
                signed = self.tags_of_decl(tm9, td9, &mut tags);
            }
            let mut sw_op = ir::IR_NONE;
            if k0 == pat::PC_VARIANT {
                let ut = Ast::builtin(
                    if signed {
                        BT_I32
                    } else {
                        BT_U32
                    },
                );
                let kv = self.place_variant(pl);
                if kv.node != NODE_NONE {
                    let mut ord: i64 = 0;
                    let _ = self.p().variant_enum(kv, &mut ord);
                    let tv: u64 = if td9 != NODE_NONE {
                        tags[ord as usize]
                    } else {
                        ord as u64 & 0xFFFFFFFF
                    };
                    sw_op = self.kop(ir::CK_INT, ut, pick(signed, (tv as u32) as i32, tv as i64), sp);
                } else {
                    let dp = self.rv_temp(ir::rv(ir::RV_DISCRIMINANT, pl, 0, 0, ut), sp);
                    sw_op = self.copy_op(dp);
                }
            } else {
                sw_op = self.copy_op(pl);
            }
            let mut blocks = self.avget();
            for e in 0..n.edge_len {
                blocks.push(self.open_block());
            }
            let dflt: ir::BlockId = if n.default_child != pat::P_NONE {
                self.open_block()
            } else {
                blocks[(n.edge_len - 1) as usize]
            };
            let mut tm = ir::term0(ir::TM_SWITCH, sp);
            tm.a = sw_op;
            tm.sw_start = self.t.switch_pool.len() as u32;
            let pairs: u32 = if n.default_child != pat::P_NONE {
                n.edge_len
            } else {
                n.edge_len - 1
            };
            for e in 0..pairs {
                let ep = cx.pats.at(t.edges.at((n.edge_start + e) as usize).pat as usize);
                let cv: u64 = if td9 != NODE_NONE {
                    tags[ep.val as usize]
                } else {
                    ep.val as u64 & 0xFFFFFFFF
                };
                self.t.switch_pool.push(cv << 32 | blocks[e as usize] as u64);
            }
            self.avput(tags);
            tm.sw_len = pairs;
            tm.t0 = dflt;
            self.seal(tm, blocks[0]);
            for e in 0..n.edge_len {
                let next: ir::BlockId = if e + 1 <= n.edge_len - 1 {
                    blocks[(e + 1) as usize]
                } else if n.default_child != pat::P_NONE {
                    dflt
                } else {
                    cont
                };
                self.emit_tree(t, cx, t.edges.at((n.edge_start + e) as usize).child, vpl, cache, armb, next, sp);
            }
            if n.default_child != pat::P_NONE {
                self.emit_tree(t, cx, n.default_child, vpl, cache, armb, cont, sp);
            }
            self.avput(blocks);
            return;
        }
        // Phase 3: plan and emit dense integer jump-table switches, or fast string-length/content dispatch.
        let mut sw = self.avget();
        let mut dp = pat::P_NONE;
        let ncase = self.int_switch_plan(t, cx, &n, &mut sw, &mut dp);
        if ncase != 0 {
            let mut blocks = self.avget();
            for e in 0..n.edge_len {
                blocks.push(
                    if sw[e as usize] == 1 {
                        self.open_block()
                    } else {
                        ir::IR_NONE
                    },
                );
            }
            let dflt = self.open_block();
            let mut tm = ir::term0(ir::TM_SWITCH, sp);
            tm.a = self.copy_op(pl);
            tm.sw_start = self.t.switch_pool.len() as u32;
            let mut first = dflt;
            for e in 0..n.edge_len {
                if sw[e as usize] != 1 {
                    continue;
                }
                if first == dflt {
                    first = blocks[e as usize];
                }
                let ep = cx.pats.at(t.edges.at((n.edge_start + e) as usize).pat as usize);
                let hi = pick(ep.kind == pat::PC_INT, ep.val, ep.hi);
                let mut v = ep.val;
                while v <= hi {
                    self.t.switch_pool.push((v as u64 & 0xFFFFFFFFu64) << 32 | blocks[e as usize] as u64);
                    v += 1;
                }
            }
            tm.sw_len = ncase;
            tm.t0 = dflt;
            self.seal(tm, first);
            for e in 0..n.edge_len {
                if sw[e as usize] != 1 {
                    continue;
                }
                let mut next = dflt;
                for e2 in e + 1..n.edge_len {
                    if sw[e2 as usize] == 1 {
                        next = blocks[e2 as usize];
                        break;
                    }
                }
                self.emit_tree(t, cx, t.edges.at((n.edge_start + e) as usize).child, vpl, cache, armb, next, sp);
            }
            self.avput(blocks);
        }
        if ncase == 0 && self.str_dispatch(t, cx, &n, pl, vpl, cache, armb, cont, sp) {
            self.avput(sw);
            return;
        }
        // Phase 4: emit chained equality/range branch tests for remaining edges and dispatch default/failure fallthrough.
        for e in 0..n.edge_len {
            if ncase != 0 && (sw[e as usize] == 1 || e == dp) {
                continue;
            }
            let eid = (n.edge_start + e) as usize;
            let ep = *cx.pats.at(t.edges.at(eid).pat as usize);
            let hit = self.open_block();
            let miss = self.open_block();
            let mut cond = ir::IR_NONE;
            if ep.kind == pat::PC_INT {
                let ity = self.t.places.at(pl as usize).ty;
                let cop = if ep.node != NODE_NONE {
                    self.lower_expr(self.f.node(ep.node).as_data.single.value)
                } else {
                    self.kop(ir::CK_INT, ity, ep.val, sp)
                };
                if cop == ir::IR_NONE {
                    return;
                }
                cond = self.eq_test(pl, cop, sp);
            } else if ep.kind == pat::PC_RANGE && ep.node == NODE_NONE {
                let ity = self.t.places.at(pl as usize).ty;
                if ep.val != pat::dom_min(ep.uns, ep.bits) {
                    let lop = self.kop(ir::CK_INT, ity, ep.val, sp);
                    cond = self.cmp_test(pl, lop, tt::TokenType::GreaterThanEqual, sp);
                }
                if ep.hi != pat::dom_max(ep.uns, ep.bits) {
                    let hop = self.kop(ir::CK_INT, ity, ep.hi, sp);
                    let c2 = self.cmp_test(pl, hop, tt::TokenType::LessThanEqual, sp);
                    cond = if cond == ir::IR_NONE {
                        c2
                    } else {
                        self.bool_and(cond, c2, sp)
                    };
                }
            } else if ep.kind == pat::PC_RANGE {
                let rd = self.f.node(ep.node).as_pattern_range();
                let mut ok = true;
                if rd.start != NODE_NONE {
                    let lo = self.pattern_bound(rd.start);
                    let lop = self.lower_expr(lo);
                    if lop == ir::IR_NONE {
                        return;
                    }
                    cond = self.cmp_test(pl, lop, tt::TokenType::GreaterThanEqual, sp);
                    ok = false;
                }
                if rd.end != NODE_NONE {
                    let hi = self.pattern_bound(rd.end);
                    let hop = self.lower_expr(hi);
                    if hop == ir::IR_NONE {
                        return;
                    }
                    let rel: tt::TokenType = pick(rd.inclusive, tt::TokenType::LessThanEqual, tt::TokenType::LessThan);
                    let c2 = self.cmp_test(pl, hop, rel, sp);
                    if cond == ir::IR_NONE {
                        cond = c2;
                    } else {
                        cond = self.bool_and(cond, c2, sp);
                    }
                }
                if ok && cond == ir::IR_NONE {
                    let bt = Ast::builtin(BuiltinType::BT_BOOL);
                    cond = self.kop(ir::CK_BOOL, bt, 1, sp);
                }
            } else {
                let val = if self.f.node(ep.node).kind == NodeKind::NODE_PATTERN_LITERAL {
                    self.f.node(ep.node).as_data.single.value
                } else {
                    ep.node
                };
                let lop = self.lower_expr(val);
                if lop == ir::IR_NONE {
                    return;
                }
                cond = self.eq_test(pl, lop, sp);
            }
            self.branch_bool(cond, hit, miss, sp);
            self.emit_tree(t, cx, t.edges.at(eid).child, vpl, cache, armb, miss, sp);
        }
        self.avput(sw);
        if n.default_child != pat::P_NONE {
            self.emit_tree(t, cx, n.default_child, vpl, cache, armb, cont, sp);
        } else if dp != pat::P_NONE {
            self.emit_tree(t, cx, t.edges.at((n.edge_start + dp) as usize).child, vpl, cache, armb, cont, sp);
        } else {
            self.seal(ir::term0(ir::TM_UNREACHABLE, sp), cont);
        }
    }

    fn plain_str(self: &mut Self, node: NodeId) Option<(u32, u32)> {
        let lit = if self.f.node(node).kind == NodeKind::NODE_PATTERN_LITERAL {
            self.f.node(node).as_data.single.value
        } else {
            node
        };
        if self.f.node(lit).kind != NodeKind::NODE_LITERAL || self.f.wide_lit(lit) != null {
            return None;
        }
        let l = self.f.node(lit).as_literal();
        let raw = self.src.slice(l.raw.start as usize, l.raw.end as usize);
        if l.token_type != tt::TokenType::StringLiteral || l.seg || raw.len() < 2 || raw.byte_at(0) != b'"' || raw.byte_at(
            raw.len() - 1,
        ) != b'"' || raw.find_byte(b'\\') >= 0 {
            return None;
        }
        return Some((l.raw.start + 1, l.raw.end - 1));
    }

    fn str_dispatch(
        self: &mut Self,
        t: &pat::DecisionTree,
        cx: &pat::PatCx,
        n: &pat::DtNode,
        pl: ir::PlaceId,
        vpl: ir::PlaceId,
        cache: &mut Vector<u32>,
        armb: &Vector<u32>,
        cont: ir::BlockId,
        sp: tok::Span,
    ) bool {
        let ne = n.edge_len as usize;
        let pty = self.t.places.at(pl as usize).ty;
        let y = *self.f.ty(pty);
        if ne < STR_DISPATCH_MIN || y.kind != TypeKind::TYPE_STRUCT || !vd_is(
            self.view_decls().v_str,
            y.as_data.decl,
            y.module,
        ) {
            return false;
        }
        let mut lits = Vector::<(u32, u32)>::new();
        let mut nodes = Vector::<NodeId>::new();
        for e in 0..ne {
            let ep = *cx.pats.at(t.edges.at(n.edge_start as usize + e).pat as usize);
            if ep.kind != pat::PC_OPAQUE {
                return false;
            }
            switch self.plain_str(ep.node) {
                Some(v) => lits.push(v),
                None => {
                    return false;
                },
            }
            nodes.push(ep.node);
        }
        let mut order = Vector::<u32>::new();
        for e in 0..ne {
            let mut q = order.len();
            while q > 0 && span_len(lits[order[q - 1] as usize]) > span_len(lits[e]) {
                q -= 1;
            }
            order.insert(q, e as u32);
        }
        let mut starts = Vector::<usize>::new();
        for q in 0..ne {
            if q == 0 || span_len(lits[order[q] as usize]) != span_len(lits[order[q - 1] as usize]) {
                starts.push(q);
            }
        }
        starts.push(ne);
        let mut hits = Vector::<ir::BlockId>::new();
        for _ in 0..ne {
            hits.push(self.open_block());
        }
        let dflt = self.open_block();
        let ut = Ast::builtin(BuiltinType::BT_USIZE);
        let lp = self.len_temp(pl, sp);
        let nl = starts.len() - 1;
        for g in 0..nl {
            let len = span_len(lits[order[starts[g]] as usize]);
            let kl = self.kop(ir::CK_INT, ut, len, sp);
            let c = self.eq_test(lp, kl, sp);
            let group = self.open_block();
            let next = if g + 1 < nl {
                self.open_block()
            } else {
                hits[0]
            };
            let miss = pick(g + 1 < nl, next, dflt);
            self.branch_on(c, group, miss, group, sp);
            self.str_group(&lits, &nodes, &order, starts[g], starts[g + 1], pl, &hits, dflt, next, sp);
        }
        for e in 0..ne {
            let next = if e + 1 < ne {
                hits[e + 1]
            } else {
                dflt
            };
            self.emit_tree(t, cx, t.edges.at(n.edge_start as usize + e).child, vpl, cache, armb, next, sp);
        }
        if n.default_child != pat::P_NONE {
            self.emit_tree(t, cx, n.default_child, vpl, cache, armb, cont, sp);
        } else {
            self.seal(ir::term0(ir::TM_UNREACHABLE, sp), cont);
        }
        return true;
    }

    fn str_group(
        self: &mut Self,
        lits: &Vector<(u32, u32)>,
        nodes: &Vector<NodeId>,
        order: &Vector<u32>,
        from: usize,
        to: usize,
        pl: ir::PlaceId,
        hits: &Vector<ir::BlockId>,
        dflt: ir::BlockId,
        next: ir::BlockId,
        sp: tok::Span,
    ) {
        let len = span_len(lits[order[from] as usize]) as usize;
        let mut at: usize = 0;
        let mut most: usize = 1;
        for p in 0..ast::pick(to - from > 1, len, 0usize) {
            let mut seen = [false; 256];
            let mut k: usize = 0;
            for q in from..to {
                let v = self.src.byte_at(lits[order[q] as usize].0 as usize + p) as usize;
                if !seen[v] {
                    seen[v] = true;
                    k += 1;
                }
            }
            if k > most {
                most = k;
                at = p;
            }
        }
        let mut vals = Vector::<u8>::new();
        let mut heads = Vector::<ir::BlockId>::new();
        if most > 1 {
            for q in from..to {
                let v = self.src.byte_at(lits[order[q] as usize].0 as usize + at);
                if !vals.contains(&v) {
                    vals.push(v);
                    heads.push(self.open_block());
                }
            }
            let bt = Ast::builtin(BuiltinType::BT_U8);
            let bp = self.place_project(
                pl,
                ir::Projection { kind: ir::PJ_INDEX_CONST, data: at as u32, sub: NODE_NONE, ty: bt },
            );
            let mut tm = ir::term0(ir::TM_SWITCH, sp);
            tm.a = self.copy_op(bp);
            tm.sw_start = self.t.switch_pool.len() as u32;
            for x in 0..vals.len() {
                self.t.switch_pool.push(vals[x] as u64 << 32 | heads[x] as u64);
            }
            tm.sw_len = vals.len() as u32;
            tm.t0 = dflt;
            self.seal(tm, heads[0]);
        } else {
            vals.push(0);
        }
        for x in 0..vals.len() {
            let mut left: usize = 0;
            for q in from..to {
                left += (most <= 1 || self.src.byte_at(lits[order[q] as usize].0 as usize + at) == vals[x]) as usize;
            }
            for q in from..to {
                let e = order[q] as usize;
                if most > 1 && self.src.byte_at(lits[e].0 as usize + at) != vals[x] {
                    continue;
                }
                left -= 1;
                let val = if self.f.node(nodes[e]).kind == NodeKind::NODE_PATTERN_LITERAL {
                    self.f.node(nodes[e]).as_data.single.value
                } else {
                    nodes[e]
                };
                let lop = self.lower_expr(val);
                if lop == ir::IR_NONE {
                    return;
                }
                let c = self.eq_test(pl, lop, sp);
                let (miss, to_b) = if left != 0 {
                    let b = self.open_block();
                    (b, b)
                } else if x + 1 < vals.len() {
                    (dflt, heads[x + 1])
                } else {
                    (dflt, next)
                };
                self.branch_on(c, hits[e], miss, to_b, sp);
            }
        }
    }

    fn int_switch_plan(
        self: &Self,
        t: &pat::DecisionTree,
        cx: &pat::PatCx,
        n: &pat::DtNode,
        sw: &mut Vector<u32>,
        dp: &mut u32,
    ) u32 {
        let mut widest: i64 = 0;
        let mut wi = pat::P_NONE;
        for e in 0..n.edge_len {
            let ep = cx.pats.at(t.edges.at((n.edge_start + e) as usize).pat as usize);
            if !(ep.kind == pat::PC_INT || ep.kind == pat::PC_RANGE && ep.arity == 1) || ep.bits > 32 {
                return 0;
            }
            sw.push(0);
            let w = if ep.kind == pat::PC_INT {
                1
            } else {
                ep.hi - ep.val + 1
            };
            if n.default_child == pat::P_NONE && w > widest {
                widest = w;
                wi = e;
            }
        }
        let mut nc: i64 = 0;
        for e in 0..n.edge_len {
            let ep = cx.pats.at(t.edges.at((n.edge_start + e) as usize).pat as usize);
            let w = if ep.kind == pat::PC_INT {
                1
            } else {
                ep.hi - ep.val + 1
            };
            if e != wi && w <= SW_PIECE_MAX && nc + w <= SW_CASES_MAX {
                sw.set(e as usize, 1);
                nc += w;
            }
        }
        if nc < 2 {
            return 0;
        }
        *dp = wi;
        return nc as u32;
    }

    fn lower_match_tree(
        self: &mut Self,
        id: NodeId,
        dest: ir::PlaceId,
        vpl: ir::PlaceId,
        orig_own: ir::LocalId,
        own: ir::LocalId,
        cx: &pat::PatCx,
        t: &pat::DecisionTree,
    ) {
        let d = self.f.node(id).as_data.match_expr;
        let sp = self.f.node(id).span;
        let depth = self.ext_depth_for(id);
        let join = self.open_block();
        let mut armb = self.avget();
        for i in 0..d.arms.len {
            armb.push(self.open_block());
        }
        let mut cache = self.avget();
        for i in 0..t.paths.len() {
            cache.push(ir::IR_NONE);
        }
        let after = self.open_block();
        self.emit_tree(t, cx, t.root, vpl, &mut cache, &armb, after, sp);
        self.avput(cache);
        if self.err.len() != 0 {
            return;
        }
        self.seal_dead(after, sp);
        for i in 0..d.arms.len {
            self.cur = armb[i as usize];
            self.run_start = self.t.statements.len() as u32;
            let arm9 = self.f.list(d.arms)[i as usize];
            let ad = self.f.node(arm9).as_data.match_arm;
            self.scope_enter();
            self.own_scrutinee(orig_own);
            self.own_scrutinee(own);
            self.tp(ir::TP_ARM, i, arm9);
            self.pattern_bind_total(ad.pattern, vpl);
            if dest != ir::IR_NONE {
                self.lower_value_into(ad.body, dest, depth);
            } else {
                self.lower_stmt(ad.body);
            }
            self.tp(ir::TP_ARM_END, i, arm9);
            self.scope_exit();
            if self.err.len() != 0 {
                return;
            }
            self.seal(ir::goto_term(join, sp), join);
            if i != d.arms.len - 1 {}
        }
        self.avput(armb);
        self.cur = join;
        self.run_start = self.t.statements.len() as u32;
    }

    pub(module) fn cmp_test(self: &mut Self, v: ir::PlaceId, rhs: ir::OperandId, rel: tt::TokenType, sp: tok::Span) ir::OperandId {
        let vop = self.copy_op(v);
        return self.bool_bin(vop, rhs, rel, sp);
    }

    fn pat_variant_base(self: &mut Self, name: NodeId, v: ir::PlaceId, on_fail: ir::BlockId, sp: tok::Span) ir::PlaceId {
        if name == NODE_NONE {
            return v;
        }
        let vd = self.f.res(name);
        if vd.node == NODE_NONE || self.decl_kind(vd) != NodeKind::NODE_VARIANT {
            return v;
        }
        let mut payload = ir::IR_NONE;
        let cond = self.variant_test(v, vd, sp, &mut payload);
        if cond == ir::IR_NONE {
            return ir::IR_NONE;
        }
        self.require(cond, on_fail, sp);
        return payload;
    }

    const fn pattern_bound(self: &Self, b: NodeId) NodeId {
        if self.f.node(b).kind == NodeKind::NODE_PATTERN_LITERAL {
            return self.f.node(b).as_data.single.value;
        }
        return b;
    }

    fn tuple_field(self: &mut Self, base: ir::PlaceId, i: u32, c: NodeId) ir::PlaceId {
        let bp = *self.t.places.at(base as usize);
        let mut cty = TYPE_NONE;
        let mut sub = NODE_NONE;
        if bp.proj_len != 0 && self.t.projections.at((bp.proj_start + bp.proj_len - 1) as usize).kind == ir::PJ_DOWNCAST {
            let lp = *self.t.projections.at((bp.proj_start + bp.proj_len - 1) as usize);
            cty = self.proj_payload_ty(lp.ty, lp.data, i);
        } else {
            cty = self.proj_field_ty(bp.ty, i);
            sub = self.named_member(bp.ty, i);
        }
        if cty == TYPE_NONE {
            cty = self.nty(c);
        }
        return self.place_project(
            base,
            ir::Projection { kind: ir::PJ_FIELD, data: member_data(sub, i), sub: sub, ty: cty },
        );
    }

    fn named_member(self: &Self, owner: TypeId, i: u32) NodeId {
        let mut dm: ModuleId = 0;
        let fid = self.proj_field_node(owner, i, &mut dm);
        if fid == NODE_NONE || self.p().module_ast_const(dm).at_const(fid).kind != NodeKind::NODE_FIELD {
            return NODE_NONE;
        }
        return fid;
    }

    fn struct_field(self: &mut Self, base: ir::PlaceId, i: u32, fsub: NodeId, c: NodeId) ir::PlaceId {
        let bty = self.t.places.at(base as usize).ty;
        let mut fty = TYPE_NONE;
        let mut om: ModuleId = 0;
        if fsub != NODE_NONE && self.proj_owner_decl(bty, &mut om) != NODE_NONE {
            fty = self.proj_member_ty(bty, om, fsub);
        }
        if fty == TYPE_NONE {
            fty = self.nty(c);
        }
        return self.place_project(
            base,
            ir::Projection { kind: ir::PJ_FIELD, data: member_data(fsub, i), sub: fsub, ty: fty },
        );
    }

    fn mention_members(self: &mut Self, base: ir::PlaceId) {
        let bty = self.t.places.at(base as usize).ty;
        let mut dm: ModuleId = 0;
        let dn = self.proj_owner_decl(bty, &mut dm);
        if dn == NODE_NONE {
            return;
        }
        if self.p().module_ast_const(dm).at_const(dn).kind != NodeKind::NODE_STRUCT {
            return;
        }
        let ag = self.p().module_ast_const(dm).ext_agg(dn);
        if ag.is_union {
            return;
        }
        for k in 0..ag.members.len {
            let fid = self.proj_field_node(bty, k, &mut dm);
            if fid == NODE_NONE {
                return;
            }
            let _ = self.tuple_field(base, k, NODE_NONE);
        }
    }

    fn mention_parts(self: &mut Self, v: ir::PlaceId, base: ir::PlaceId) {
        if base == v {
            self.mention_members(base);
            return;
        }
        let bp = *self.t.places.at(base as usize);
        let lp = *self.t.projections.at((bp.proj_start + bp.proj_len - 1) as usize);
        let mut dm: ModuleId = 0;
        let vid = self.proj_variant_node(lp.ty, lp.data, &mut dm);
        if vid == NODE_NONE {
            return;
        }
        let pls = self.p().module_ast_const(dm).at_const(vid).as_data.variant.payload;
        for k in 0..pls.len {
            let pid = self.p().module_ast_const(dm).list(pls)[k as usize];
            let mut fsub = NODE_NONE;
            if self.p().module_ast_const(dm).at_const(pid).kind == NodeKind::NODE_FIELD {
                fsub = pid;
            }
            let fty = self.proj_payload_ty(lp.ty, lp.data, k);
            let _ = self.place_project(
                base,
                ir::Projection { kind: ir::PJ_FIELD, data: member_data(fsub, k), sub: fsub, ty: fty },
            );
        }
    }

    fn bind_name(self: &mut Self, p: NodeId, v: ir::PlaceId, sp: tok::Span) {
        let ty = self.t.places.at(v as usize).ty;
        let bty = self.nty(p);
        let by_ref = bty != TYPE_NONE && self.ref_depth(bty) == self.ref_depth(ty) + 1;
        let lty = pick(by_ref, bty, ty);
        let l = self.t.add_local(self.local_decl(lty, ir::LS_USER, true, sp, p));
        self.bind(p, l);
        self.user_local_live(l, sp);
        let pl = self.place_of_local(l);
        if by_ref {
            let mb: u32 = ast::pick(self.f.ty(bty).qualifier == TypeQualifier::TYPE_QUAL_MUT as u8, 1, 0);
            self.assign(pl, ir::rv(ir::RV_REF, v, mb, 0, bty), sp);
            return;
        }
        self.moved_binds.push(l as u64 << 32 | v as u64);
        let op = self.copy_op(v);
        let rv = self.rv_use(op, ty);
        self.assign(pl, rv, sp);
        self.note_known(l, self.t.rvalues.len() as u32 - 1);
    }

    fn ref_depth(self: &Self, t: TypeId) u32 {
        let mut n: u32 = 0;
        let mut y = *self.f.ty(t);
        while y.kind == TypeKind::TYPE_REFERENCE {
            n += 1;
            y = *self.f.ty(y.as_data.elem);
        }
        return n;
    }

    pub(module) fn pattern_bind(self: &mut Self, p: NodeId, v: ir::PlaceId) {
        let k = self.f.node(p).kind;
        let sp = self.f.node(p).span;
        if k == NodeKind::NODE_PATTERN_WILDCARD {
            return;
        }
        if k == NodeKind::NODE_PATTERN_NAME || k == NodeKind::NODE_IDENTIFIER {
            let pd = self.f.node(p).as_data.pattern;
            if k == NodeKind::NODE_PATTERN_NAME && pd.children.len != 0 {
                self.pattern_bind(self.f.list(pd.children)[0], v);
            }
            self.bind_name(p, v, sp);
            return;
        }
        if k == NodeKind::NODE_PATTERN_TUPLE {
            let pd = self.f.node(p).as_data.pattern;
            for i in 0..pd.children.len {
                let c = self.f.list(pd.children)[i as usize];
                let cpl = self.tuple_field(v, i, c);
                self.pattern_bind(c, cpl);
                if self.err.len() != 0 {
                    return;
                }
            }
            self.mention_members(v);
            return;
        }
        if k == NodeKind::NODE_PATTERN_STRUCT || k == NodeKind::NODE_PATTERN_LITERAL {
            let dead = self.open_block();
            self.lower_pattern_test(p, v, dead);
            self.seal_dead(dead, sp);
            return;
        }
        self.fail_at("let-pattern", p);
    }
}
