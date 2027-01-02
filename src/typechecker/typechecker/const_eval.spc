// Compile-time checks (`tc_ct_*`), linear const-generic normalization and solving (`tc_lin_*`),
// const/value-generic argument lowering, `const`/`static_assert`, and CTFE bridges.
import typechecker::typechecker::core as *;
import typechecker::typechecker::lifetimes as *;
import typechecker::typechecker::types as *;
import typechecker::typechecker::methods as *;
import typechecker::typechecker::satisfaction as *;
import typechecker::typechecker::compat as *;
import typechecker::typechecker::calls as *;
import typechecker::typechecker::exprs as *;
import typechecker::typechecker::stmts_pats as *;
import typechecker::typechecker::decls as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import graph::items as gitems;
import module::loader as loader;
import ir::interp as iri;
import typechecker::infer as inf;
import utils::errors as diag;
import ir::cpu_features as cf;
import typechecker::render as *;
import utils::diag_codes as dc;

extend<'a> TypeChecker<'a> {
    pub(module) fn tc_fold_bool(self: &mut Self, nid: NodeId, out: &mut bool) bool {
        if !self.tc_expr_closed(nid, 0) {
            return false;
        }
        if self.cir() == null {
            return false;
        }
        let v = self.ev(self.cur_module(), nid);
        if v.kind != iri::IV_BOOL {
            return false;
        }
        *out = v.i != 0;
        return true;
    }

    fn tc_expr_closed(self: &Self, nid: NodeId, depth: u32) bool {
        if nid == NODE_NONE || depth > 24 {
            return false;
        }
        let a = self.ast_ref();
        let n = a.at_const(nid);
        return switch n.kind {
            NODE_LITERAL | NODE_SIZEOF | NODE_ALIGNOF => true,
            NODE_IDENTIFIER => self.tc_def_closed(a.resolution_def(nid)),
            NODE_MEMBER => n.as_member().path && self.tc_def_closed(a.resolution_def(nid)),
            NODE_UNARY => self.tc_expr_closed(n.as_data.unary.operand, depth + 1),
            NODE_BINARY => self.tc_expr_closed(n.as_data.binary.left, depth + 1) && self.tc_expr_closed(
                n.as_data.binary.right,
                depth + 1,
            ),
            NODE_CAST => self.tc_expr_closed(n.as_data.cast.expression, depth + 1),
            _ => false,
        };
    }

    const fn tc_def_closed(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || d.module as usize >= self.pkg_count() || d.module as i32 == self.pkg().build_module {
            return false;
        }
        let dn = self.mod_ast_ref(d.module).at_const(d.node);
        if dn.kind == NodeKind::NODE_CONST {
            return !dn.as_const_def().is_static_mut && !dn.as_const_def().is_extern;
        }
        return dn.kind == NodeKind::NODE_VARIANT;
    }

    pub(module) fn tc_ct_check(self: &mut Self, id: NodeId) {
        if self.ct_dead != 0 || self.cir() == null || self.icx.current_fn != NODE_NONE && self.tc_is_test_fn(
            self.cur_module(),
            self.icx.current_fn,
        ) {
            return;
        }
        let generic = self.tc_ct_generic();
        let _ = self.tc_ct_scan(id, generic, 0);
    }

    fn tc_ct_generic(self: &mut Self) bool {
        let m = self.cur_module();
        let f = self.icx.current_fn;
        if f != NODE_NONE {
            return self.tc_fn_is_generic(m, f) || self.enclosing(m, f, NodeKind::NODE_INTERFACE) != NODE_NONE;
        }
        let e = self.current_extend;
        return e != NODE_NONE && self.ast_ref().ext(e).extend_def.generics.len != 0;
    }

    fn tc_ct_scan(self: &mut Self, id: NodeId, generic: bool, depth: u32) u8 {
        let n = *self.ast_ref().at_const(id);
        let ty = self.ast_ref().type_of(id);
        if depth > 64 || generic && (ty == TYPE_NONE || self.type_at(ty).kind != TypeKind::TYPE_BUILTIN) {
            return 0;
        }
        switch n.kind {
            NODE_BINARY => {
                let bd = n.as_binary();
                let sl = self.tc_ct_scan(bd.left, generic, depth + 1);
                if bd.op == TokenType::AmpersandAmpersand || bd.op == TokenType::PipePipe || bd.op == TokenType::Implies {
                    return pick(sl == 2, 2u8, 0u8);
                }
                let sr = self.tc_ct_scan(bd.right, generic, depth + 1);
                if sl == 2 || sr == 2 {
                    return 2;
                }
                return self.tc_ct_op(id, bd.op, bd.left, bd.right, sl == 1, sr == 1, generic);
            },
            NODE_ASSIGNMENT => {
                let bd = n.as_binary();
                let sr = self.tc_ct_scan(bd.right, generic, depth + 1);
                if sr == 2 {
                    return 2;
                }
                let _ = self.tc_ct_op(id, bd.op, bd.left, bd.right, false, sr == 1, generic);
                return 0;
            },
            NODE_UNARY => {
                let op = n.as_unary().op;
                let s = self.tc_ct_scan(n.as_data.unary.operand, generic, depth + 1);
                if s != 1 || op != TokenType::Minus {
                    return pick(
                        s == 2 || s == 1 && (op == TokenType::Bang || op == TokenType::Tilde || op == TokenType::Unsafe),
                        s,
                        0u8,
                    );
                }
                return self.tc_ct_op(id, op, NODE_NONE, n.as_data.unary.operand, true, true, generic);
            },
            NODE_CAST => {
                return self.tc_ct_scan(n.as_data.cast.expression, generic, depth + 1);
            },
            NODE_LITERAL | NODE_IDENTIFIER | NODE_MEMBER | NODE_SIZEOF | NODE_ALIGNOF => {
                return pick(self.tc_ct_leaf(id, generic), 1u8, 0u8);
            },
            _ => {},
        }
        return 0;
    }

    fn tc_ct_leaf(self: &Self, n: NodeId, generic: bool) bool {
        if self.tc_lim(n) != 0 {
            return true;
        }
        if !self.tc_expr_closed(n, 0) {
            return false;
        }
        let a = self.ast_ref();
        let k = a.at_const(n).kind;
        if !generic || k == NodeKind::NODE_LITERAL {
            return true;
        }
        if k == NodeKind::NODE_SIZEOF || k == NodeKind::NODE_ALIGNOF {
            return false;
        }
        let d = a.resolution_def(n);
        let dn = self.mod_ast_ref(d.module).at_const(d.node);
        return dn.kind == NodeKind::NODE_VARIANT || !dn.as_const_def().is_local && self.mod_ast_ref(d.module).container_of(
            d.node,
        ) == NODE_NONE;
    }

    fn tc_ct_op(self: &mut Self, id: NodeId, op: TokenType, l: NodeId, r: NodeId, lc: bool, rc: bool, generic: bool) u8 {
        let lt = pick(l == NODE_NONE, self.ast_ref().type_of(id), self.ast_ref().type_of(l));
        let lb = self.bt_of(lt);
        if lt == TYPE_NONE || !bt_is_int(lb) || !bt_is_int(self.bt_of(self.ast_ref().type_of(r))) {
            return pick(lc && rc, 1u8, 0u8);
        }
        let div = op == TokenType::Slash || op == TokenType::Percent || op == TokenType::SlashEqual || op == TokenType::PercentEqual;
        let shift = op == TokenType::LeftShift || op == TokenType::RightShift || op == TokenType::LeftShiftEqual || op == TokenType::RightShiftEqual;
        if lc && rc {
            if !div && !shift && op != TokenType::Plus && op != TokenType::Minus && op != TokenType::Star {
                return 1;
            }
            if l != NODE_NONE {
                let ln = self.ast_ref().at_const(l);
                let rn = self.ast_ref().at_const(r);
                if ln.kind == NodeKind::NODE_LITERAL && rn.kind == NodeKind::NODE_LITERAL {
                    let lv = bc_decimal(self.source, ln.as_data.literal.raw);
                    let rv = bc_decimal(self.source, rn.as_data.literal.raw);
                    if lv >= 0 && rv >= 0 && self.tc_ct_safe_lit(lb, op, lv as u64, rv as u64) {
                        return 1;
                    }
                }
            }
            let err0 = self.ev_err;
            self.ev_err = false;
            let v = self.ev(self.cur_module(), id);
            let refused = self.ev_err;
            self.ev_err = err0;
            if v.kind != iri::IV_NONE {
                return 1;
            }
            let tk = self.cir_mut().trap_kind_get();
            if refused || self.cir_mut().trap_in_item() || tk != iri::IT_TRAP_UB_OVERFLOW && tk != iri::IT_TRAP_UB_DIV_ZERO && tk != iri::IT_TRAP_UB_SHIFT {
                return 0;
            }
            let trap = String::from(self.cir_mut().trap_get());
            self.tc_ct_report(id, &trap, generic);
            return 2;
        }
        if !rc || !div && !shift {
            return 0;
        }
        let rn = self.ast_ref().at_const(r);
        let mut cv: i64 = -1;
        if rn.kind == NodeKind::NODE_LITERAL {
            cv = bc_decimal(self.source, rn.as_data.literal.raw);
        }
        if cv < 0 {
            let v = self.ev(self.cur_module(), r);
            if v.kind != iri::IV_INT {
                return 0;
            }
            cv = v.i;
        }
        if div && cv == 0 {
            self.tc_ct_report(id, "division by zero", generic);
            return 2;
        }
        if shift && (cv < 0 || cv >= bt_int_width(lb, self.tc_ptr32()) as i64) {
            self.tc_ct_report(id, "shift out of range", generic);
            return 2;
        }
        return 0;
    }

    const fn tc_ct_safe_lit(self: &Self, lb: BuiltinType, op: TokenType, lv: u64, rv: u64) bool {
        let bits = bt_int_width(lb, self.tc_ptr32()) as u64;
        if bits == 0 || bits > 64 {
            return false;
        }
        let signed = lb == BuiltinType::BT_I8 || lb == BuiltinType::BT_I16 || lb == BuiltinType::BT_I32 || lb == BuiltinType::BT_I64 || lb == BuiltinType::BT_ISIZE;
        let max_v: u64 = if signed {
            (1u64 << bits - 1) - 1
        } else if bits == 64 {
            u64::MAX
        } else {
            (1u64 << bits) - 1
        };
        if lv > max_v || rv > max_v {
            return false;
        }
        if op == TokenType::Slash || op == TokenType::Percent || op == TokenType::SlashEqual || op == TokenType::PercentEqual {
            return rv != 0;
        }
        if op == TokenType::LeftShift || op == TokenType::RightShift || op == TokenType::LeftShiftEqual || op == TokenType::RightShiftEqual {
            return rv < bits;
        }
        if op == TokenType::Plus {
            return lv <= max_v - rv;
        }
        if op == TokenType::Minus {
            return signed || lv >= rv;
        }
        if op == TokenType::Star {
            return rv == 0 || lv <= max_v / rv;
        }
        return false;
    }

    @cold
    fn tc_ct_report(self: &mut Self, id: NodeId, why: str, generic: bool) {
        self.ct_n += 1;
        let sp = self.ast_ref().at_const(id).span;
        if self.ct_item != NODE_NONE && self.icx.closure_depth == self.ct_cd {
            let cd = self.ast_ref().at_const(self.ct_item).as_const_def();
            let nsp = self.name_span(cd.name);
            self.errors.emit_span(
                dc::CANNOT_EVALUATED_COMPILE_TIME,
                sp,
                format(
                    "{} '{}' cannot be evaluated at compile time: {}",
                    pick(cd.is_static_mut, "static", "constant"),
                    diag::span_str(self.source, nsp.start, nsp.end),
                    why,
                ),
            );
            return;
        }
        if self.ct_ctx.len() != 0 {
            self.errors.emit_span(dc::CONST_EVAL_FAILED, sp, format("{}: {}", self.ct_ctx, why));
            return;
        }
        self.errors.emit_span(
            dc::OPERATION_UNDEFINED_BEHAVIOR_WHEN_EXECUTED,
            sp,
            format("this operation is undefined behavior when executed: {}", why),
        );
        if generic {
            self.errors.note(format("its operands do not depend on a type parameter: every instantiation traps"));
        }
    }

    pub(module) fn tc_fold_int(self: &mut Self, nid: NodeId, out: &mut i64) bool {
        if self.cir() == null {
            return false;
        }
        let n = self.ast_ref().at_const(nid);
        if n.kind == NodeKind::NODE_LITERAL {
            let cv = bc_decimal(self.source, n.as_data.literal.raw);
            if cv >= 0 && cv <= 127 {
                *out = cv;
                return true;
            }
        }
        let v = self.ev(self.cur_module(), nid);
        if v.kind != iri::IV_INT {
            return false;
        }
        *out = v.i;
        return true;
    }

    pub(module) fn tc_lin_range(self: &Self, l: &ConstLin, lo: &mut i128, hi: &mut i128) bool {
        let ptr32 = self.tc_ptr32();
        let mut a = l.k;
        let mut b = l.k;
        for i in 0..l.n {
            let c = l.c[i as usize];
            let p = l.p[i as usize];
            if c.is_zero() {
                continue;
            }
            if self.mod_ast_ref(p.module).at_const(p.node).kind != NodeKind::NODE_GENERIC_PARAM {
                return false;
            }
            let pbt = self.pkg().const_param_bt(p.module, p.node);
            if pbt == BuiltinType::BT_COUNT {
                return false;
            }
            let mut plo = i128::zero();
            let mut phi = i128::zero();
            bt_range(pbt, ptr32, &mut plo, &mut phi);
            let neg = c.is_negative();
            if !lin_acc(&mut a, c, pick(neg, phi, plo)) || !lin_acc(&mut b, c, pick(neg, plo, phi)) {
                return false;
            }
        }
        a = l.floor_of(a);
        b = l.floor_of(b);
        let mut tlo = i128::zero();
        let mut thi = i128::zero();
        bt_range(l.ty, ptr32, &mut tlo, &mut thi);
        let mut ulo = i128::zero();
        let mut uhi = i128::zero();
        bt_range(l.to, ptr32, &mut ulo, &mut uhi);
        if a < tlo {
            a = tlo;
        }
        if a < ulo {
            a = ulo;
        }
        if b > thi {
            b = thi;
        }
        if b > uhi {
            b = uhi;
        }
        *lo = a;
        *hi = b;
        return a <= b;
    }

    const fn tc_lin_floor(self: &Self, lhs: &ConstLin, d: i128, out: &mut ConstLin) bool {
        let one = i128::one();
        if d <= one || lhs.div_of() != one {
            return false;
        }
        if !out.k.is_zero() || out.n != 0 || out.div_of() != one {
            return false;
        }
        *out = *lhs;
        out.div = d;
        return true;
    }

    fn tc_lin(self: &mut Self, m: ModuleId, id: NodeId, out: &mut ConstLin, depth: i32) bool {
        if !self.tc_lin_i(m, id, out, depth) {
            return false;
        }
        let k = self.mod_ast_ref(m).at_const(id).kind;
        if k == NodeKind::NODE_BINARY || k == NodeKind::NODE_UNARY {
            self.lin_steps.push(LinStep { node: id, lin: *out, div: i128::zero() });
        }
        return true;
    }

    fn tc_ev_inst_const(self: &mut Self, m: ModuleId, id: NodeId, c: DefId, ext: NodeId) iri::IVal {
        let none = iri::IVal { kind: iri::IV_NONE, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 };
        let n = *self.mod_ast_ref(m).at_const(id);
        if n.kind != NodeKind::NODE_MEMBER || self.cir() == null {
            return none;
        }
        let spec = n.as_data.member.object;
        if self.mod_ast_ref(m).at_const(spec).kind != NodeKind::NODE_GENERIC_SPECIALIZATION {
            return none;
        }
        let d = self.mod_ast_ref(m).resolution_def(self.mod_ast_ref(m).at_const(spec).as_data.specialization.expression);
        let inst = self.tc_value_inst(m, spec, d);
        let mut gm: ModuleId = 0;
        let mut gd = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if inst == TYPE_NONE || inst == TYPE_ERROR || !self.aggregate_of(
            inst,
            &mut gm,
            &mut gd,
            &mut gp,
            &mut ga,
            &mut gn,
        ) {
            return none;
        }
        let mut ea = Tys8 {};
        let en = self.tc_ext_args(c.module, ext, &ga, gn, &mut ea);
        if en <= 0 {
            return none;
        }
        let gens = self.mod_ast_ref(c.module).ext(ext).extend_def.generics;
        let mut pn = Array::<NodeId, 8> {};
        let mut am = Array::<ModuleId, 8> {};
        let mut k: u32 = 0;
        for i in 0..gens.len {
            let g = self.mod_ast_ref(c.module).list(gens)[i as usize];
            if self.mod_ast_ref(c.module).ext_gparam(g).is_lifetime {
                continue;
            }
            if k >= en as u32 || !self.type_at(ea[k as usize]).concrete {
                return none;
            }
            pn[k as usize] = g;
            am[k as usize] = self.cur_module();
            k += 1;
        }
        self.eng_read(true);
        let prev_fn = self.cir_mut().cur_fn;
        self.cir_mut().cur_fn = DefId { module: self.cur_module(), node: self.icx.current_fn };
        self.cir_mut().err_refused = false;
        let cval = self.mod_ast_ref(c.module).at_const(c.node).as_data.const_def.value;
        let v = self.cir_mut().eval_typed(c.module, cval, c.module, &pn[0], &am[0], &ea[0], k as u8);
        self.cir_mut().cur_fn = prev_fn;
        self.ev_err = self.ev_err || self.cir_mut().err_refused;
        self.eng_read(false);
        return v;
    }

    // Normalize a const-generic expression AST node (`m`, `id`) into canonical linear form `ConstLin`
    // (`depth <= 12`). Evaluates integer literals, `sizeof`/`alignof`, named consts, and linear
    // combinations of const generic parameters; rejects non-linear ops or division-after-division.
    fn tc_lin_i(self: &mut Self, m: ModuleId, id: NodeId, out: &mut ConstLin, depth: i32) bool {
        if id == NODE_NONE || depth > 12 {
            return false;
        }
        let node = *self.mod_ast_ref(m).at_const(id);
        let mut hd = DefId { module: 0, node: NODE_NONE };
        let vp = if node.kind == NodeKind::NODE_TYPE_PATH || node.kind == NodeKind::NODE_MEMBER {
            self.tc_value_path(m, id, &mut hd)
        } else {
            hd
        };
        if vp.node != NODE_NONE && self.tc_is_int_limit(vp, hd) {
            if self.cir() == null {
                return false;
            }
            let lv = self.ev(vp.module, vp.node);
            if lv.kind != iri::IV_INT {
                return false;
            }
            let v = iri::iv_exact(&lv);
            self.lin_lits.push(LinLeaf { node: id, v: v });
            return self.tc_lin_add(out, v);
        }
        let d = if vp.node != NODE_NONE {
            vp
        } else if node.kind == NodeKind::NODE_IDENTIFIER || node.kind == NodeKind::NODE_MEMBER {
            self.mod_ast_ref(m).resolution_def(id)
        } else {
            DefId { module: 0, node: NODE_NONE }
        };
        if d.node != NODE_NONE {
            let dk = self.mod_ast_ref(d.module).at_const(d.node).kind;
            if dk == NodeKind::NODE_GENERIC_PARAM {
                self.tc_lin_join(self.pkg().const_param_bt(d.module, d.node), id);
                return out.add_term(d, i128::one());
            }
            if dk == NodeKind::NODE_CONST {
                let ext = pick(vp.node != NODE_NONE, self.enclosing(d.module, d.node, NodeKind::NODE_EXTEND), NODE_NONE);
                if ext != NODE_NONE && self.mod_ast_ref(d.module).ext(ext).extend_def.generics.len != 0 {
                    let v = self.tc_ev_inst_const(m, id, d, ext);
                    if v.kind != iri::IV_INT {
                        return false;
                    }
                    self.tc_lin_join(self.bt_of(self.decl_type_in(d.module, d.node)), id);
                    return self.tc_lin_add(out, iri::iv_exact(&v));
                }
                self.tc_lin_join(self.bt_of(self.decl_type_in(d.module, d.node)), id);
                if self.cir() != null {
                    let cv = if vp.node != NODE_NONE {
                        self.ev(d.module, d.node)
                    } else {
                        self.ev(m, id)
                    };
                    if cv.kind == iri::IV_INT {
                        return self.tc_lin_add(out, iri::iv_exact(&cv));
                    }
                }
                return out.add_term(d, i128::one());
            }
        }
        if node.kind == NodeKind::NODE_LITERAL && node.as_literal().token_type == TokenType::IntegerLiteral {
            let mut mag: u64 = 0;
            if !self.lit_mag_in(m, id, &mut mag) {
                return false;
            }
            let mut v = i128::zero();
            v.set_limb(0, mag);
            let r = node.as_data.literal.raw;
            let mut sfx: u32 = 0;
            let b = ast_numeric_suffix(self.mod_src(m), r.start, r.end, &mut sfx);
            if b == BuiltinType::BT_COUNT {
                self.lin_lits.push(LinLeaf { node: id, v: v });
            } else {
                self.tc_lin_join(b, id);
            }
            return self.tc_lin_add(out, v);
        }
        if node.kind == NodeKind::NODE_UNARY && node.as_unary().op == TokenType::Minus {
            let mut sub = ConstLin::new(BuiltinType::BT_COUNT);
            return self.tc_lin(m, node.as_data.unary.operand, &mut sub, depth + 1) && self.tc_lin_scale(
                &sub,
                i128::from_i64(-1),
                out,
            );
        }
        if node.kind == NodeKind::NODE_BINARY {
            let op = node.as_binary().op;
            let lid = node.as_data.binary.left;
            let rid = node.as_data.binary.right;
            if op == TokenType::Plus || op == TokenType::Minus {
                if !self.tc_lin(m, lid, out, depth + 1) {
                    return false;
                }
                let mut rhs = ConstLin::new(BuiltinType::BT_COUNT);
                if !self.tc_lin(m, rid, &mut rhs, depth + 1) {
                    return false;
                }
                let sign = i128::from_i64(pick(op == TokenType::Plus, 1i64, -1i64));
                if rhs.is_concrete() {
                    let mut cd = i128::zero();
                    let d = out.div_of();
                    if !lin_acc(&mut cd, rhs.value(), d) || !lin_acc(&mut out.k, sign, cd) {
                        self.lin_ovf = true;
                        return false;
                    }
                    return true;
                }
                if rhs.div_of() != i128::one() {
                    return false;
                }
                if !lin_acc(&mut out.k, sign, rhs.k) {
                    self.lin_ovf = true;
                    return false;
                }
                for i in 0..rhs.n {
                    let mut cf = i128::zero();
                    if !lin_acc(&mut cf, sign, rhs.c[i as usize]) {
                        self.lin_ovf = true;
                        return false;
                    }
                    if !out.add_term(rhs.p[i as usize], cf) {
                        return false;
                    }
                }
                return true;
            }
            let mut lhs = ConstLin::new(BuiltinType::BT_COUNT);
            let mut rhs = ConstLin::new(BuiltinType::BT_COUNT);
            if !self.tc_lin(m, lid, &mut lhs, depth + 1) || !self.tc_lin(m, rid, &mut rhs, depth + 1) {
                return false;
            }
            if !rhs.is_concrete() {
                if op == TokenType::Star && lhs.is_concrete() {
                    return self.tc_lin_scale(&rhs, lhs.value(), out);
                }
                return false;
            }
            let r = rhs.value();
            if op == TokenType::Star {
                return self.tc_lin_scale(&lhs, r, out);
            }
            if op == TokenType::LeftShift || op == TokenType::RightShift {
                if r.is_negative() || r >= i128::from_i64(64) {
                    return false;
                }
                let s = r.to_i64();
                self.lin_shift = self.lin_shift.max(s);
                let p = i128::one().shl(s as usize);
                if op == TokenType::LeftShift {
                    return self.tc_lin_scale(&lhs, p, out);
                }
                if lhs.is_concrete() {
                    return self.tc_lin_add(out, lhs.value().div_euclid(&p));
                }
                return lin_divide(&lhs, p, out) || self.tc_lin_floor(&lhs, p, out);
            }
            if op == TokenType::Slash && !r.is_zero() {
                if lhs.is_concrete() {
                    if let Some(q) = lhs.value().checked_div(&r) {
                        return self.tc_lin_add(out, q);
                    }
                    self.lin_ovf = true;
                    return false;
                }
                if lin_divide(&lhs, r, out) {
                    return true;
                }
                if !self.tc_lin_floor(&lhs, r, out) {
                    return false;
                }
                self.lin_steps.push(LinStep { node: id, lin: lhs, div: r });
                return true;
            }
            return false;
        }
        if node.kind == NodeKind::NODE_CALL && node.as_data.call.args.len == 0 {
            let cid = node.as_data.call.callee;
            let cn = *self.mod_ast_ref(m).at_const(cid);
            if cn.kind == NodeKind::NODE_GENERIC_SPECIALIZATION && cn.as_data.specialization.types.len == 1 {
                let fd = self.mod_ast_ref(m).resolution_def(cn.as_data.specialization.expression);
                if fd.node != NODE_NONE && self.mod_ast_ref(fd.module).at_const(fd.node).kind == NodeKind::NODE_FUNCTION {
                    if let Some(at) = self.tc_attr_ref(fd.module, fd.node, AttrKind::ATTR_INTRINSIC) {
                        if diag::span_str(self.mod_src(fd.module), at.str_span.start, at.str_span.end) == "simd.native_lanes" {
                            let tn = self.mod_ast_ref(m).list(cn.as_data.specialization.types)[0];
                            let rt = if m == self.cur_module() {
                                self.resolve_type(tn)
                            } else {
                                self.mod_ast_ref(m).type_of(tn)
                            };
                            if rt != TYPE_NONE && rt != TYPE_ERROR {
                                let ry = *self.mod_ast_ref(m).type_at(rt);
                                if ry.kind == TypeKind::TYPE_BUILTIN {
                                    let fs = if self.icx.current_fn != NODE_NONE {
                                        self.pkg().fn_set(self.cur_module(), self.icx.current_fn)
                                    } else {
                                        self.pkg().features
                                    };
                                    let pb = pick(self.tc_ptr32(), 4u32, 8u32);
                                    let nl = cf::native_lanes(
                                        fs,
                                        self.pkg().simd_width,
                                        cf::simd_elem_bytes(ry.builtin(), pb),
                                    );
                                    self.tc_lin_join(BuiltinType::BT_USIZE, id);
                                    return self.tc_lin_add(out, i128::from_i64(nl));
                                }
                            }
                        }
                    }
                }
            }
        }
        if self.cir() != null {
            let lv = self.ev(m, id);
            if lv.kind == iri::IV_INT {
                let v = iri::iv_exact(&lv);
                let b = self.tc_lin_leaf_bt(&lv);
                if b == BuiltinType::BT_COUNT {
                    self.lin_lits.push(LinLeaf { node: id, v: v });
                } else {
                    self.tc_lin_join(b, id);
                }
                return self.tc_lin_add(out, v);
            }
        }
        return false;
    }

    fn tc_lin_add(self: &mut Self, out: &mut ConstLin, v: i128) bool {
        let d = out.div_of();
        if !lin_acc(&mut out.k, v, d) {
            self.lin_ovf = true;
            return false;
        }
        return true;
    }

    fn tc_lin_scale(self: &mut Self, src: &ConstLin, f: i128, out: &mut ConstLin) bool {
        if src.scale(f, out) {
            return true;
        }
        self.lin_ovf = src.div_of() == i128::one() && out.div_of() == i128::one();
        return false;
    }

    const fn tc_lin_leaf_bt(self: &Self, lv: &iri::IVal) BuiltinType {
        if lv.ty >= Ast::builtin(BuiltinType::BT_BOOL) && lv.ty < Ast::builtin(BuiltinType::BT_COUNT) {
            return (lv.ty - Ast::builtin(BuiltinType::BT_BOOL)) as BuiltinType;
        }
        return BT_COUNT;
    }

    const fn tc_lin_join(self: &mut Self, b: BuiltinType, at: NodeId) {
        if !bt_is_int(b) || self.lin_mis != NODE_NONE || self.lin_ty == b {
            return;
        }
        if self.lin_ty == BuiltinType::BT_COUNT || bt_widens(self.lin_ty, b) {
            self.lin_ty = b;
        } else if !bt_widens(b, self.lin_ty) {
            self.lin_mis = at;
            self.lin_mis_bt = b;
        }
    }

    pub(module) fn tc_lin_top(self: &mut Self, m: ModuleId, id: NodeId, want: BuiltinType, out: &mut ConstLin) bool {
        self.lin_ovf = false;
        self.lin_err = false;
        self.lin_ty = BT_COUNT;
        self.lin_mis = NODE_NONE;
        self.lin_lits.clear();
        self.lin_shift = 0;
        self.lin_steps.clear();
        *out = ConstLin::new(BuiltinType::BT_COUNT);
        if !self.tc_lin(m, id, out, 0) {
            return false;
        }
        let local = m == self.cur_module();
        self.lin_err = true;
        if self.lin_mis != NODE_NONE {
            if local {
                self.errors.emit_span(
                    dc::MISMATCHED_TYPES_EXPECTED_FOUND,
                    self.mod_ast_ref(m).at_const(self.lin_mis).span,
                    format(
                        "mismatched types: expected '{}', found '{}'",
                        bt_name(self.lin_ty),
                        bt_name(self.lin_mis_bt),
                    ),
                );
            }
            return false;
        }
        let mut ty = self.lin_ty;
        if ty == BuiltinType::BT_COUNT {
            ty = pick(want != BuiltinType::BT_COUNT, want, BuiltinType::BT_I64);
            if want == BuiltinType::BT_COUNT && out.is_concrete() && !bt_holds(ty, out.value(), self.tc_ptr32()) {
                ty = BT_U64;
            }
        }
        for i in 0..self.lin_lits.len() {
            let lf = *self.lin_lits.at(i);
            if lf.node != id && !bt_holds(ty, lf.v, self.tc_ptr32()) {
                if local {
                    self.errors.emit_span(
                        dc::INTEGER_LITERAL_OUT_RANGE,
                        self.mod_ast_ref(m).at_const(lf.node).span,
                        format("integer literal is out of range for '{}'", bt_name(ty)),
                    );
                }
                return false;
            }
        }
        if self.lin_shift >= bt_int_width(ty, self.tc_ptr32()) as i64 {
            if local {
                self.errors.emit_span(
                    dc::SHIFT_COUNT_OUT_RANGE,
                    self.mod_ast_ref(m).at_const(id).span,
                    format("shift count {} is out of range for '{}'", self.lin_shift, bt_name(ty)),
                );
            }
            return false;
        }
        if want != BuiltinType::BT_COUNT && ty != want && !bt_widens(ty, want) {
            if local {
                self.errors.emit_span(
                    dc::MISMATCHED_TYPES_EXPECTED_FOUND,
                    self.mod_ast_ref(m).at_const(id).span,
                    format("mismatched types: expected '{}', found '{}'", bt_name(want), bt_name(ty)),
                );
            }
            return false;
        }
        for i in 0..self.lin_steps.len() {
            let st = self.lin_steps.at(i);
            let between = st.div.is_zero() && st.node != id && st.lin.is_concrete();
            if between && !bt_holds(ty, st.lin.value(), self.tc_ptr32()) {
                if local {
                    let sp = paren_span(self.mod_src(m), self.mod_ast_ref(m).at_const(st.node).span);
                    self.errors.emit_span(
                        dc::CONST_EXPRESSION_OVERFLOWS,
                        sp,
                        format(
                            "const expression {{{}}} overflows {}",
                            self.mod_src(m).slice(sp.start as usize, sp.end as usize),
                            bt_name(ty),
                        ),
                    );
                }
                return false;
            }
        }
        self.lin_err = false;
        out.ty = ty;
        out.to = pick(want != BuiltinType::BT_COUNT, want, ty);
        if !out.is_concrete() {
            self.tc_lin_record(m, id, out);
        }
        return true;
    }

    fn tc_lin_record(self: &mut Self, m: ModuleId, id: NodeId, out: &ConstLin) {
        for i in 0..self.lin_steps.len() {
            let st = *self.lin_steps.at(i);
            if st.div.is_zero() && st.lin.is_concrete() {
                continue;
            }
            let root = st.div.is_zero() && st.node == id;
            let mut l = st.lin;
            if root {
                l = *out;
            } else {
                l.ty = out.ty;
                l.to = out.ty;
            }
            let cs = ConstStep {
                lin: l,
                div: st.div,
                key: id,
                owner: NODE_NONE,
                module: m,
                span: paren_span(self.mod_src(m), self.mod_ast_ref(m).at_const(st.node).span),
                root: root,
                canon: false,
                idx: false,
            };
            self.tc_step_emit(m, cs);
        }
    }

    pub(module) fn tc_index_step(self: &mut Self, id: NodeId, lt: TypeId, v: i64) {
        let y = *self.type_at(lt);
        let mut l = ConstLin::new(BuiltinType::BT_USIZE);
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            l = *self.ast_ref().const_lin_at(y.as_data.inst);
        } else if y.kind == TypeKind::TYPE_GENERIC {
            l = ConstLin::new(self.pkg().const_param_bt(y.module, y.as_data.decl));
            let _ = l.add_term(DefId { module: y.module, node: y.as_data.decl }, i128::one());
        } else {
            return;
        }
        let m = self.cur_module();
        let cs = ConstStep {
            lin: l,
            div: i128::from_i64(v),
            key: id,
            owner: NODE_NONE,
            module: m,
            span: self.ast_ref().at_const(id).span,
            root: false,
            canon: false,
            idx: true,
        };
        self.tc_step_emit(m, cs);
    }

    fn tc_step_emit(self: &mut Self, m: ModuleId, s: ConstStep) {
        if self.st_capture != 0 {
            self.st_cap.push(s);
            return;
        }
        if m != self.cur_module() {
            return;
        }
        let owner = self.tc_step_owner(m, s.key);
        if owner == loader::ITEM_NONE {
            return;
        }
        let mut t = s;
        t.owner = self.pkg().idx().items.at(owner as usize).node;
        let pubd = &self.ast_ref().csteps;
        for i in 0..pubd.len() {
            if pubd.at(i).same(&t) {
                return;
            }
        }
        for i in 0..self.st_pend.len() {
            if self.st_pend.at(i).s.same(&t) {
                return;
            }
        }
        self.st_pend.push(PendStep { owner: owner, s: t });
    }

    fn tc_step_owner(self: &Self, m: ModuleId, key: NodeId) loader::ItemId {
        let p = self.pkg();
        let it = gitems::owner_of(p, m, key);
        if it == loader::ITEM_NONE || Ast::in_body(key) {
            return it;
        }
        let up = p.idx().items.at(it as usize).owner;
        if up == loader::ITEM_NONE {
            return it;
        }
        let en = self.mod_ast_ref(m).at_const(p.idx().items.at(up as usize).node);
        if en.kind == NodeKind::NODE_EXTEND && (key <= self.mod_ast_ref(m).ext(p.idx().items.at(up as usize).node).extend_def.target_type || self.mod_ast_ref(
            m,
        ).ext(p.idx().items.at(up as usize).node).extend_def.interface_type != NODE_NONE && key <= self.mod_ast_ref(m).ext(
            p.idx().items.at(up as usize).node,
        ).extend_def.interface_type) {
            return up;
        }
        return it;
    }

    pub(module) fn tc_publish_steps(self: &mut Self, it: loader::ItemId) {
        if self.st_pend.len() == 0 {
            return;
        }
        let mut keep: usize = 0;
        for i in 0..self.st_pend.len() {
            let ps = *self.st_pend.at(i);
            let own_match = ps.owner == it || self.pkg().idx().items.at(ps.owner as usize).owner == it;
            if own_match {
                self.ast_mut().publish_step(ps.s);
            } else {
                self.st_pend.set(keep, ps);
                keep += 1;
            }
        }
        self.st_pend.truncate(keep);
    }

    pub(module) fn tc_intern_form(self: &mut Self, l: &ConstLin) TypeId {
        let mut hit: i32 = -1;
        let mut nz: i32 = 0;
        for i in 0..l.n {
            if !l.c[i as usize].is_zero() {
                hit = i;
                nz += 1;
            }
        }
        if nz == 1 && l.k.is_zero() && l.div_of() == i128::one() && l.c[hit as usize] == i128::one() && l.ty == l.to {
            let d = l.p[hit as usize];
            if self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM && self.pkg().const_param_bt(
                d.module,
                d.node,
            ) == l.to {
                return self.ast_mut().intern_type(
                    Ty { kind: TYPE_GENERIC, module: d.module, as_data: TyAs { decl: d.node } },
                );
            }
        }
        return self.ast_mut().intern_const_lin(l);
    }

    pub(module) fn tc_lin_subst(
        self: &mut Self,
        idx: u32,
        params: *const DefId,
        args: *const TypeId,
        n: i32,
        out: &mut ConstLin,
    ) bool {
        return lin_subst(self.ast_ref(), self.ast_ref(), idx, params, args, n, out, self.tc_ptr32(), 0);
    }

    pub(module) fn tc_const_expr_same(self: &mut Self, a: TypeId, b: TypeId) bool {
        if a == b {
            return true;
        }
        if a == TYPE_NONE || b == TYPE_NONE {
            return false;
        }
        let ya = *self.type_at(a);
        let yb = *self.type_at(b);
        if ya.kind == TypeKind::TYPE_CONST_EXPR && yb.kind == TypeKind::TYPE_CONST_EXPR {
            return const_lin_eq(
                self.ast_ref().const_lin_at(ya.as_data.inst),
                self.ast_ref().const_lin_at(yb.as_data.inst),
            );
        }
        if ya.kind != yb.kind {
            return false;
        }
        if ya.kind == TypeKind::TYPE_POINTER || ya.kind == TypeKind::TYPE_REFERENCE || ya.kind == TypeKind::TYPE_SLICE {
            return ya.qualifier == yb.qualifier && self.tc_const_expr_same(ya.as_data.elem, yb.as_data.elem);
        }
        if ya.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let ia = *self.ast_ref().instance(ya.as_data.inst);
        let ib = *self.ast_ref().instance(yb.as_data.inst);
        if ia.module != ib.module || ia.decl != ib.decl || ia.n != ib.n {
            return false;
        }
        let mut all = false;
        for i in 0..ia.n {
            if !self.tc_const_expr_same(ia.args[i as usize], ib.args[i as usize]) {
                return false;
            }
            all = true;
        }
        return all;
    }

    fn tc_lin_solve_ev(self: &mut Self, l: &ConstLin, v: i128) {
        if l.n != 1 || l.div_of() != i128::one() || l.c[0].is_zero() {
            return;
        }
        let d = l.p[0];
        let slot = self.icx.sv.slot_of(d);
        let bt = self.pkg().const_param_bt(d.module, d.node);
        let ptr32 = self.tc_ptr32();
        if slot < 0 || !bt_holds(l.ty, v, ptr32) || !bt_holds(l.to, v, ptr32) {
            return;
        }
        let mut num = v;
        let mut q = i128::zero();
        if !lin_acc(&mut num, i128::from_i64(-1), l.k) || !lin_div_exact(num, l.c[0], &mut q) || !bt_holds(bt, q, ptr32) {
            return;
        }
        let cv = self.ast_mut().const_value(cval_bits(q), bt);
        self.icx.sv.s_eq(slot as u32, cv);
    }

    pub(module) fn tc_slot_const(self: &mut Self, slot: u32, ty: TypeId) TypeId {
        let d = self.icx.sv.slot_def(slot);
        let gp = self.mod_ast_ref(d.module).at_const(d.node);
        if gp.kind != NodeKind::NODE_GENERIC_PARAM || !self.mod_ast_ref(d.module).ext_gparam(d.node).is_const {
            return ty;
        }
        let want = self.pkg().const_param_bt(d.module, d.node);
        if ty == TYPE_ERROR {
            return ty;
        }
        let r = self.tc_const_as(ty, want, true);
        if r == TYPE_NONE && ty != TYPE_NONE {
            self.icx.sv.cconflicts.push(inf::TypeConflict { first: ty, later: Ast::builtin(want) });
        }
        return r;
    }

    pub(module) fn tc_infer_ev(self: &mut Self, param_ty: TypeId, arg_ty: TypeId, top: bool) {
        if param_ty == TYPE_NONE || arg_ty == TYPE_NONE {
            return;
        }
        if arg_ty == TYPE_ERROR {
            self.tc_infer_poison(param_ty);
            return;
        }
        let p = *self.type_at(param_ty);
        if p.kind == TypeKind::TYPE_CONST_EXPR {
            let l = *self.ast_ref().const_lin_at(p.as_data.inst);
            let slot = self.icx.sv.slot_of(l.p[0]);
            if l.k.is_zero() && l.n == 1 && l.c[0] == i128::one() && l.div_of() == i128::one() && slot >= 0 {
                let at = self.tc_slot_const(slot as u32, arg_ty);
                if at != TYPE_NONE {
                    self.icx.sv.s_eq(slot as u32, at);
                }
            } else {
                let ay9 = *self.type_at(arg_ty);
                if ay9.kind == TypeKind::TYPE_CONST {
                    self.tc_lin_solve_ev(&l, ay9.cval());
                }
            }
            return;
        }
        if p.kind == TypeKind::TYPE_GENERIC {
            let slot = self.icx.sv.slot_of(DefId { module: p.module, node: p.as_data.decl });
            if slot >= 0 {
                let at = self.tc_slot_const(slot as u32, arg_ty);
                if at == TYPE_NONE {
                    return;
                }
                if top {
                    self.icx.sv.s_lb(slot as u32, at);
                } else {
                    self.icx.sv.s_eq(slot as u32, at);
                }
            }
            return;
        }
        let a_t = *self.type_at(arg_ty);
        let mut se: TypeId = TYPE_NONE;
        if top && a_t.kind == TypeKind::TYPE_ARRAY && self.slice_kind(param_ty, &mut se) != 0 {
            self.tc_infer_ev(se, a_t.as_data.arr.elem, false);
            return;
        }
        if top && a_t.kind == TypeKind::TYPE_REFERENCE && self.slice_kind(param_ty, &mut se) != 0 {
            let ve = self.tc_view_elem(a_t.as_data.elem);
            if ve != TYPE_NONE {
                self.tc_infer_ev(se, ve, false);
                return;
            }
        }
        if top && p.kind == TypeKind::TYPE_POINTER && a_t.kind == TypeKind::TYPE_REFERENCE {
            self.tc_infer_ev(p.as_data.elem, a_t.as_data.elem, false);
            return;
        }
        if a_t.kind == p.kind && (p.kind == TypeKind::TYPE_POINTER || p.kind == TypeKind::TYPE_REFERENCE || p.kind == TypeKind::TYPE_SLICE || p.arr_like()) {
            self.tc_infer_ev(p.as_data.elem, a_t.as_data.elem, false);
            if p.arr_sym() {
                let alt = if a_t.arr_sym() {
                    a_t.as_data.arr.len
                } else {
                    self.ast_mut().const_value(a_t.as_data.arr.len, BuiltinType::BT_USIZE)
                };
                self.tc_infer_ev(p.as_data.arr.len, alt, false);
            }
        } else if p.kind == TypeKind::TYPE_INSTANCE && a_t.kind == TypeKind::TYPE_INSTANCE {
            let pi = *self.ast_ref().instance(p.as_data.inst);
            let ai = *self.ast_ref().instance(a_t.as_data.inst);
            let view = top && self.slice_kind(param_ty, null) == 1 && self.slice_kind(arg_ty, null) == 2;
            if (pi.decl == ai.decl && pi.module == ai.module || view) && pi.n == ai.n {
                for i in 0..pi.n {
                    self.tc_infer_ev(pi.args[i as usize], ai.args[i as usize], false);
                }
            }
        } else if p.kind == TypeKind::TYPE_FUNCTION && a_t.kind == TypeKind::TYPE_FUNCTION {
            let ps = self.fn_sig(param_ty);
            let as2 = self.fn_sig(arg_ty);
            if ps.np == as2.np {
                for i in 0..ps.np {
                    self.tc_infer_ev(self.fn_param(&ps, i), self.fn_param(&as2, i), false);
                }
                self.tc_infer_ev(ps.ret, as2.ret, false);
            }
        }
    }

    fn tc_infer_poison(self: &mut Self, param_ty: TypeId) {
        let p = *self.type_at(param_ty);
        if p.kind == TypeKind::TYPE_GENERIC {
            let slot = self.icx.sv.slot_of(DefId { module: p.module, node: p.as_data.decl });
            if slot >= 0 {
                self.icx.sv.s_eq(slot as u32, TYPE_ERROR);
            }
        } else if p.kind == TypeKind::TYPE_CONST_EXPR {
            let l = *self.ast_ref().const_lin_at(p.as_data.inst);
            for i in 0..l.n {
                let slot = self.icx.sv.slot_of(l.p[i as usize]);
                if slot >= 0 {
                    self.icx.sv.s_eq(slot as u32, TYPE_ERROR);
                }
            }
        } else if p.kind == TypeKind::TYPE_POINTER || p.kind == TypeKind::TYPE_REFERENCE || p.kind == TypeKind::TYPE_SLICE {
            self.tc_infer_poison(p.as_data.elem);
        } else if p.arr_like() {
            self.tc_infer_poison(p.as_data.arr.elem);
            if p.arr_sym() {
                self.tc_infer_poison(p.as_data.arr.len);
            }
        } else if p.rec() != NO_REC {
            let it = *self.ast_ref().instance(p.rec());
            for i in 0..it.n {
                self.tc_infer_poison(it.args[i as usize]);
            }
        }
    }

    @cold
    pub(module) fn tc_report_const_conflicts(self: &mut Self, sp: tok::Span) {
        for ci in self.icx.sv.sess.cconflicts as usize..self.icx.sv.cconflicts.len() {
            let cf = *self.icx.sv.cconflicts.at(ci);
            let oldy = *self.type_at(cf.first);
            let newy = *self.type_at(cf.later);
            if oldy.kind == TypeKind::TYPE_CONST && newy.kind == TypeKind::TYPE_CONST {
                self.errors.emit_span(
                    dc::CONFLICTING_CONST_GENERIC_ARGUMENTS_INFERRED_BOTH,
                    sp,
                    format("conflicting const generic arguments: inferred both {} and {}", oldy.cval(), newy.cval()),
                );
            } else if oldy.kind == TypeKind::TYPE_CONST && newy.kind == TypeKind::TYPE_BUILTIN {
                self.errors.emit_span(
                    dc::CONST_GENERIC_ARGUMENT_OUT_RANGE,
                    sp,
                    format("const generic argument {} is out of range for '{}'", oldy.cval(), bt_name(newy.builtin())),
                );
            } else {
                self.errors.emit_span(
                    dc::CONFLICTING_CONST_GENERIC_ARGUMENTS_CALL,
                    sp,
                    format("conflicting const generic arguments for this call"),
                );
            }
        }
        self.icx.sv.cconflicts.truncate(self.icx.sv.sess.cconflicts as usize);
    }

    @cold
    pub(module) fn tc_report_type_conflicts(self: &mut Self, sp: tok::Span) {
        for ci in self.icx.sv.sess.type_conflicts as usize..self.icx.sv.type_conflicts.len() {
            let cf = *self.icx.sv.type_conflicts.at(ci);
            let first = self.type_str(cf.first);
            let later = self.type_str(cf.later);
            self.errors.emit_span(
                dc::MISMATCHED_TYPES_GENERIC_PARAMETER_WAS_CONSTRAINED,
                sp,
                format(
                    "mismatched types: generic parameter was constrained to both '{}' and '{}'",
                    first.as_str(),
                    later.as_str(),
                ),
            );
        }
        self.icx.sv.type_conflicts.truncate(self.icx.sv.sess.type_conflicts as usize);
    }

    pub(module) fn tc_arg_is_const(self: &mut Self, m: ModuleId, aid: NodeId) bool {
        let k = self.mod_ast_ref(m).at_const(aid).kind;
        if k == NodeKind::NODE_LITERAL || self.mod_ast_ref(m).is_const_expr_arg(aid) {
            return true;
        }
        if k != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let tp = self.mod_ast_ref(m).at_const(aid).as_data.type_path;
        if tp.parts.len == tp.head + 2 {
            let mut hd = DefId { module: 0, node: NODE_NONE };
            if self.tc_value_path(m, aid, &mut hd).node != NODE_NONE {
                return true;
            }
            if hd.node == NODE_NONE {
                return false;
            }
            let ms = self.mod_ast_ref(m).at_const(self.mod_ast_ref(m).list(tp.parts)[(tp.head + 1) as usize]).as_data.name.text;
            let mut cs = Defs8 {};
            return self.tc_assoc_consts(
                m,
                hd.module,
                hd.node,
                self.mod_src(m).slice(ms.start as usize, ms.end as usize),
                &mut cs,
            ) != 0;
        }
        if tp.parts.len != tp.head + 1 || tp.args.len != 0 {
            return false;
        }
        let d = self.mod_ast_ref(m).resolution_def(aid);
        if d.node == NODE_NONE {
            return false;
        }
        let dk = self.mod_ast_ref(d.module).at_const(d.node).kind;
        return dk != NodeKind::NODE_STRUCT && dk != NodeKind::NODE_ENUM && dk != NodeKind::NODE_TYPE_ALIAS && dk != NodeKind::NODE_INTERFACE && dk != NodeKind::NODE_GENERIC_PARAM && dk != NodeKind::NODE_IMPORT;
    }

    pub(module) fn tc_gen_bt(self: &Self, d: DefId, i: u32) BuiltinType {
        let gid = self.tc_gen_param(d, i);
        if gid == NODE_NONE {
            return BT_COUNT;
        }
        return self.tc_arg_bt(d.module, gid);
    }

    pub(module) fn tc_arg_bt(self: &Self, pm: ModuleId, gid: NodeId) BuiltinType {
        let ct = self.mod_ast_ref(pm).ext(gid).generic_param.const_type;
        if self.pkg().type_enum(pm, ct).node != NODE_NONE {
            return BT_COUNT;
        }
        return self.pkg().const_param_bt(pm, gid);
    }

    pub(module) fn tc_gen_param(self: &Self, d: DefId, i: u32) NodeId {
        let gid = self.tc_gen_slot(d, i);
        if gid == NODE_NONE || !self.mod_ast_ref(d.module).ext_gparam(gid).is_const {
            return NODE_NONE;
        }
        return gid;
    }

    pub(module) fn tc_arg_kind(self: &mut Self, t: TypeId, m: ModuleId, aid: NodeId, d: DefId, i: u32, is_const: bool) TypeId {
        let gid = self.tc_gen_slot(d, i);
        if gid == NODE_NONE || t == TYPE_ERROR || t == TYPE_NONE {
            return t;
        }
        let gp = self.mod_ast_ref(d.module).ext_gparam(gid);
        if is_const == gp.is_const {
            return t;
        }
        let y = *self.type_at(t);
        let mut cparam = false;
        if y.kind == TypeKind::TYPE_GENERIC {
            let yn = self.mod_ast_ref(y.module).at_const(y.as_data.decl);
            cparam = yn.kind == NodeKind::NODE_GENERIC_PARAM && self.mod_ast_ref(y.module).ext_gparam(y.as_data.decl).is_const;
        }
        if !is_const && (y.kind == TypeKind::TYPE_CONST || y.kind == TypeKind::TYPE_CONST_EXPR || cparam) {
            return t;
        }
        if m != self.cur_module() {
            return TYPE_ERROR;
        }
        let gn = self.mod_ast_ref(d.module).at_const(gp.name).as_data.name.text;
        let pname = diag::span_str(self.mod_src(d.module), gn.start, gn.end);
        let sp = self.mod_ast_ref(m).at_const(aid).span;
        if is_const {
            self.errors.emit_span(
                dc::EXPECTED_TYPE_GENERIC_PARAMETER_FOUND_CONSTANT,
                sp,
                format("expected a type for generic parameter '{}', found a constant", pname),
            );
            return TYPE_ERROR;
        }
        let ty = self.type_str(t);
        self.errors.emit_span(
            dc::EXPECTED_CONSTANT_CONST_PARAMETER_FOUND_TYPE,
            sp,
            format("expected a constant for const parameter '{}', found type '{}'", pname, ty.as_str()),
        );
        return TYPE_ERROR;
    }

    pub(module) fn tc_gen_list(self: &Self, d: DefId) NodeList {
        if d.node == NODE_NONE {
            return NodeList { start: 0, len: 0 };
        }
        let dn = self.mod_ast_ref(d.module).at_const(d.node);
        return if dn.kind == NodeKind::NODE_STRUCT || dn.kind == NodeKind::NODE_ENUM {
            self.mod_ast_ref(d.module).ext(d.node).aggregate.generics
        } else if dn.kind == NodeKind::NODE_TYPE_ALIAS {
            dn.as_data.type_alias.generics
        } else if dn.kind == NodeKind::NODE_FUNCTION {
            self.mod_ast_ref(d.module).ext(d.node).function.generics
        } else if dn.kind == NodeKind::NODE_INTERFACE {
            self.mod_ast_ref(d.module).ext(d.node).interface_def.generics
        } else {
            NodeList { start: 0, len: 0 }
        };
    }

    pub(module) fn tc_gen_slot(self: &Self, d: DefId, i: u32) NodeId {
        let da = self.mod_ast_ref(d.module);
        let gens = self.tc_gen_list(d);
        let mut k: u32 = 0;
        for j in 0..gens.len {
            let gid = da.list(gens)[j as usize];
            let gp = da.ext_gparam(gid);
            if gp.is_lifetime {
                continue;
            }
            if k == i {
                return gid;
            }
            k = k + 1;
        }
        return NODE_NONE;
    }

    fn tc_const_arg_enum(self: &mut Self, m: ModuleId, aid: NodeId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let mut hd = none;
        let vp = self.tc_value_path(m, aid, &mut hd);
        if vp.node != NODE_NONE {
            let vn = self.mod_ast_ref(vp.module).at_const(vp.node);
            if vn.kind == NodeKind::NODE_VARIANT {
                return hd;
            }
            return self.pkg().type_enum(vp.module, vn.as_data.const_def.ty);
        }
        let an = self.mod_ast_ref(m).at_const(aid);
        if an.kind == NodeKind::NODE_MEMBER && an.as_member().path {
            let ed = self.mod_ast_ref(m).resolution_def(an.as_data.member.object);
            if ed.node != NODE_NONE && self.mod_ast_ref(ed.module).at_const(ed.node).kind == NodeKind::NODE_ENUM {
                return ed;
            }
            return none;
        }
        if an.kind != NodeKind::NODE_TYPE_PATH && an.kind != NodeKind::NODE_IDENTIFIER {
            return none;
        }
        let d = self.mod_ast_ref(m).resolution_def(aid);
        if d.node == NODE_NONE {
            return none;
        }
        let dn = self.mod_ast_ref(d.module).at_const(d.node);
        if dn.kind == NodeKind::NODE_CONST {
            return self.pkg().type_enum(d.module, dn.as_data.const_def.ty);
        }
        if dn.kind == NodeKind::NODE_GENERIC_PARAM && self.mod_ast_ref(d.module).ext_gparam(d.node).is_const {
            return self.pkg().type_enum(d.module, self.mod_ast_ref(d.module).ext(d.node).generic_param.const_type);
        }
        return none;
    }

    pub(module) fn tc_value_path(self: &mut Self, m: ModuleId, id: NodeId, head: &mut DefId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let n = *self.mod_ast_ref(m).at_const(id);
        if n.kind == NodeKind::NODE_TYPE_PATH {
            let tp = self.mod_ast_ref(m).at_const(id).as_data.type_path;
            if tp.parts.len != tp.head + 2 || tp.args.len != 0 {
                return none;
            }
            return self.tc_value_member(
                m,
                self.mod_ast_ref(m).resolution_def(id),
                self.mod_ast_ref(m).at_const(self.mod_ast_ref(m).list(tp.parts)[tp.head as usize]).as_data.name.text,
                self.mod_ast_ref(m).at_const(self.mod_ast_ref(m).list(tp.parts)[(tp.head + 1) as usize]).as_data.name.text,
                TYPE_NONE,
                head,
            );
        }
        if n.kind != NodeKind::NODE_MEMBER || !n.as_member().path {
            return none;
        }
        let mut qid = n.as_data.member.object;
        let mut o = *self.mod_ast_ref(m).at_const(qid);
        let spec = o.kind == NodeKind::NODE_GENERIC_SPECIALIZATION;
        if spec {
            qid = o.as_data.specialization.expression;
            o = *self.mod_ast_ref(m).at_const(qid);
        }
        let hs = if o.kind == NodeKind::NODE_IDENTIFIER {
            o.as_data.name.text
        } else if o.kind == NodeKind::NODE_MEMBER && o.as_member().path {
            self.mod_ast_ref(m).at_const(o.as_data.member.member).as_data.name.text
        } else {
            return none;
        };
        let d = self.mod_ast_ref(m).resolution_def(qid);
        if (spec || o.kind == NodeKind::NODE_MEMBER) && d.node == NODE_NONE {
            return none;
        }
        let inst = if spec {
            self.tc_value_inst(m, n.as_data.member.object, d)
        } else {
            TYPE_NONE
        };
        if inst == TYPE_ERROR {
            return none;
        }
        return self.tc_value_member(
            m,
            d,
            hs,
            self.mod_ast_ref(m).at_const(n.as_data.member.member).as_data.name.text,
            inst,
            head,
        );
    }

    fn tc_value_inst(self: &mut Self, m: ModuleId, spec: NodeId, d: DefId) TypeId {
        let dk = self.mod_ast_ref(d.module).at_const(d.node).kind;
        if dk != NodeKind::NODE_STRUCT && dk != NodeKind::NODE_ENUM || self.tc_gen_slot(d, 0) == NODE_NONE {
            return TYPE_NONE;
        }
        let types = self.mod_ast_ref(m).at_const(spec).as_data.specialization.types;
        if !self.tc_targ_count_ok(m, types, d, spec) {
            self.ev_err = true;
            return TYPE_ERROR;
        }
        let mut ta = Tys8 {};
        let mut tn: u8 = 0;
        for i in 0..types.len {
            let tid = self.mod_ast_ref(m).list(types)[i as usize];
            if self.mod_ast_ref(m).at_const(tid).kind == NodeKind::NODE_LIFETIME {
                continue;
            }
            let is_c = self.tc_arg_is_const(m, tid);
            let want = self.tc_gen_bt(d, tn);
            let t = if is_c {
                self.tc_const_arg(m, tid, want)
            } else {
                self.tc_const_pos(self.lower_type_in(m, tid), want, m, tid)
            };
            let k = self.tc_arg_kind(t, m, tid, d, tn, is_c);
            if k == TYPE_ERROR || k == TYPE_NONE {
                self.ev_err = true;
                return TYPE_ERROR;
            }
            ta[tn as usize] = k;
            tn += 1;
        }
        self.apply_default_args(d.module, d.node, &mut ta, &mut tn);
        return self.ast_mut().intern_instance(d.module, d.node, ta.as_slice()[0..tn as usize]);
    }

    pub(module) fn tc_value_member(
        self: &mut Self,
        m: ModuleId,
        d: DefId,
        hs: tok::Span,
        ms: tok::Span,
        inst: TypeId,
        head: &mut DefId,
    ) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let mut tm: ModuleId = self.pkg().core_module;
        let mut td = NODE_NONE;
        if d.node == NODE_NONE {
            let b = bt_of_name(self.mod_src(m), hs);
            if b < 0 {
                return none;
            }
            td = self.pkg().builtin_decl(b as BuiltinType);
        } else {
            let dn = *self.mod_ast_ref(d.module).at_const(d.node);
            let agg = dn.kind == NodeKind::NODE_STRUCT || dn.kind == NodeKind::NODE_ENUM;
            if !agg && (dn.kind != NodeKind::NODE_TYPE_ALIAS || dn.as_data.type_alias.generics.len != 0) {
                return none;
            }
            tm = d.module;
            td = d.node;
            if dn.kind == NodeKind::NODE_TYPE_ALIAS {
                let y = *self.type_at(self.named_type_of(d.module, d.node));
                if y.kind == TypeKind::TYPE_BUILTIN {
                    tm = self.pkg().core_module;
                    td = self.pkg().builtin_decl(y.builtin());
                } else if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
                    tm = y.module;
                    td = y.as_data.decl;
                } else {
                    return none;
                }
            }
        }
        if td == NODE_NONE {
            return none;
        }
        *head = DefId { module: tm, node: td };
        let name = self.mod_src(m).slice(ms.start as usize, ms.end as usize);
        if self.mod_ast_ref(tm).at_const(td).kind == NodeKind::NODE_ENUM {
            let v = self.find_member_cstr(tm, td, name);
            if v != NODE_NONE && self.mod_ast_ref(tm).at_const(v).kind == NodeKind::NODE_VARIANT {
                return DefId { module: tm, node: v };
            }
        }
        let mut cs = Defs8 {};
        let n = self.tc_assoc_consts(m, tm, td, name, &mut cs);
        if n == 0 || n > cs.len() {
            return none;
        }
        if inst != TYPE_NONE {
            let mut gm: ModuleId = 0;
            let mut gd = NODE_NONE;
            let mut gp = Defs8 {};
            let mut ga = Tys8 {};
            let mut gn: i32 = 0;
            if !self.aggregate_of(inst, &mut gm, &mut gd, &mut gp, &mut ga, &mut gn) {
                return none;
            }
            for i in 0..n {
                let ext = self.enclosing(cs[i].module, cs[i].node, NodeKind::NODE_EXTEND);
                let mut ea = Tys8 {};
                if self.tc_ext_args(cs[i].module, ext, &ga, gn, &mut ea) >= 0 {
                    return cs[i];
                }
            }
            return none;
        }
        let mut fit = none;
        for i in 0..n {
            if self.mod_ast_ref(cs[i].module).ext(self.enclosing(cs[i].module, cs[i].node, NodeKind::NODE_EXTEND)).extend_def.generics.len != 0 || n > 1 && (self.vm_want == TYPE_NONE || self.decl_type_in(
                cs[i].module,
                cs[i].node,
            ) != self.vm_want) {
                continue;
            }
            if fit.node != NODE_NONE {
                return none;
            }
            fit = cs[i];
        }
        return fit;
    }

    pub(module) fn tc_type_tail(self: &mut Self, id: NodeId, d: DefId, lit: bool) bool {
        let tp = self.ast_ref().at_const(id).as_data.type_path;
        let h = tp.head;
        let seg = self.ast_ref().list(tp.parts)[(h + 1) as usize];
        let ms = self.name_span(seg);
        let mut hd = DefId { module: 0, node: NODE_NONE };
        let v = self.tc_value_member(
            self.cur_module(),
            d,
            self.name_span(self.ast_ref().list(tp.parts)[h as usize]),
            ms,
            TYPE_NONE,
            &mut hd,
        );
        let start = self.name_span(self.ast_ref().list(tp.parts)[0]).start;
        let prefix = self.name_span(self.ast_ref().list(tp.parts)[h as usize]).end;
        let variant = v.node != NODE_NONE && self.mod_ast_ref(v.module).at_const(v.node).kind == NodeKind::NODE_VARIANT;
        if variant && lit {
            if tp.parts.len == h + 2 {
                self.ast_mut().set_resolution_def(seg, v);
                return true;
            }
            let next = self.name_span(self.ast_ref().list(tp.parts)[(h + 2) as usize]);
            if !self.tc_report_once(id) {
                return false;
            }
            self.errors.emit_span(
                dc::NO_TYPE,
                next,
                format(
                    "no type '{}' in '{}'",
                    diag::span_str(self.source, next.start, next.end),
                    diag::span_str(self.source, start, ms.end),
                ),
            );
            return false;
        }
        if !self.tc_report_once(id) {
            return false;
        }
        if v.node != NODE_NONE {
            self.errors.emit_span(
                dc::EXPECTED_TYPE_FOUND,
                tok::Span { start: start, end: ms.end },
                format(
                    "expected a type, found {} '{}'",
                    pick(variant, "variant", "constant"),
                    diag::span_str(self.source, start, ms.end),
                ),
            );
            return false;
        }
        let en = lit && hd.node != NODE_NONE && self.mod_ast_ref(hd.module).at_const(hd.node).kind == NodeKind::NODE_ENUM;
        self.errors.emit_span(
            dc::UNKNOWN_TYPE_OR_VARIANT,
            ms,
            format(
                "no {} '{}' {} '{}'",
                pick(en, "variant", "type"),
                diag::span_str(self.source, ms.start, ms.end),
                pick(en, "on", "in"),
                diag::span_str(self.source, start, prefix),
            ),
        );
        return false;
    }

    pub(module) fn tc_report_once(self: &mut Self, id: NodeId) bool {
        if self.st_nocache != 0 {
            return false;
        }
        let key = self.cur_module() as u64 << 32 | id as u64;
        if self.reported.contains(&key) {
            return false;
        }
        self.reported.insert(key);
        return true;
    }

    pub(module) fn tc_arg_type(self: &mut Self, m: ModuleId, aid: NodeId, d: DefId, i: u32) TypeId {
        let an = *self.mod_ast_ref(m).at_const(aid);
        if an.kind != NodeKind::NODE_TYPE_PATH || self.mod_ast_ref(m).at_const(aid).as_data.type_path.parts.len <= self.mod_ast_ref(
            m,
        ).at_const(aid).as_data.type_path.head + 1 || self.tc_gen_param(d, i) == NODE_NONE {
            return self.lower_type_in(m, aid);
        }
        if m == self.cur_module() && self.tc_report_once(aid) {
            let tp = self.mod_ast_ref(m).at_const(aid).as_data.type_path;
            let h = tp.head;
            let ms = self.name_span(self.mod_ast_ref(m).list(tp.parts)[(h + 1) as usize]);
            let mut hd = DefId { module: 0, node: NODE_NONE };
            let v = self.tc_value_member(
                m,
                self.mod_ast_ref(m).resolution_def(aid),
                self.name_span(self.mod_ast_ref(m).list(tp.parts)[h as usize]),
                ms,
                TYPE_NONE,
                &mut hd,
            );
            let at = pick(v.node != NODE_NONE, h + 2, h + 1);
            let bad = self.name_span(self.mod_ast_ref(m).list(tp.parts)[at as usize]);
            let en = v.node == NODE_NONE && hd.node != NODE_NONE && self.mod_ast_ref(hd.module).at_const(hd.node).kind == NodeKind::NODE_ENUM;
            self.errors.emit_span(
                dc::NO,
                bad,
                format(
                    "no {} '{}' on '{}'",
                    pick(en, "variant or associated constant", "associated constant"),
                    diag::span_str(self.source, bad.start, bad.end),
                    diag::span_str(
                        self.source,
                        self.name_span(self.mod_ast_ref(m).list(tp.parts)[0]).start,
                        self.name_span(self.mod_ast_ref(m).list(tp.parts)[(at - 1) as usize]).end,
                    ),
                ),
            );
        }
        return TYPE_ERROR;
    }

    fn tc_is_int_limit(self: &Self, c: DefId, head: DefId) bool {
        let b = self.pkg().builtin_of_decl(head.module, head.node);
        if b < 0 || !bt_is_int(b as BuiltinType) || self.mod_ast_ref(c.module).at_const(c.node).kind != NodeKind::NODE_CONST {
            return false;
        }
        let ns = self.mod_ast_ref(c.module).at_const(self.mod_ast_ref(c.module).at_const(c.node).as_data.const_def.name).as_data.name.text;
        let nm = self.mod_src(c.module).slice(ns.start as usize, ns.end as usize);
        return nm == "MIN" || nm == "MAX";
    }

    pub(module) fn tc_const_enum_arg(self: &mut Self, t: TypeId, m: ModuleId, aid: NodeId, pm: ModuleId, gid: NodeId) TypeId {
        if gid == NODE_NONE || t == TYPE_ERROR {
            return t;
        }
        let want = self.pkg().type_enum(pm, self.mod_ast_ref(pm).ext(gid).generic_param.const_type);
        let have = self.tc_const_arg_enum(m, aid);
        if want.module == have.module && want.node == have.node {
            return pick(want.node == NODE_NONE, t, self.tc_const_as(t, self.pkg().const_param_bt(pm, gid), true));
        }
        if m == self.cur_module() {
            let wn = if want.node == NODE_NONE {
                format("{}", bt_name(self.pkg().const_param_bt(pm, gid)))
            } else {
                self.tc_decl_name(want)
            };
            let hn = if have.node != NODE_NONE {
                self.tc_decl_name(have)
            } else if self.type_at(t).kind == TypeKind::TYPE_CONST {
                let y = *self.type_at(t);
                let lit = self.mod_ast_ref(m).at_const(aid).kind == NodeKind::NODE_LITERAL && bt_holds(
                    BuiltinType::BT_I32,
                    y.cval(),
                    false,
                );
                format("{}", bt_name(pick(lit, BuiltinType::BT_I32, y.cbt())))
            } else {
                format("integer")
            };
            self.errors.emit_span(
                dc::MISMATCHED_TYPES_EXPECTED_FOUND,
                self.mod_ast_ref(m).at_const(aid).span,
                format("mismatched types: expected '{}', found '{}'", wn.as_str(), hn.as_str()),
            );
        }
        return TYPE_ERROR;
    }

    fn tc_decl_name(self: &Self, d: DefId) String {
        let da = self.mod_ast_ref(d.module);
        let ns = da.at_const(da.ext_name(d.node)).as_data.name.text;
        return String::from_str(self.mod_src(d.module).slice(ns.start as usize, ns.end as usize));
    }

    pub(module) fn tc_const_as(self: &mut Self, t: TypeId, want: BuiltinType, narrow: bool) TypeId {
        if !bt_is_int(want) || t == TYPE_NONE {
            return t;
        }
        let y = *self.type_at(t);
        if y.kind == TypeKind::TYPE_CONST {
            if y.cbt() == want {
                return t;
            }
            let v = y.cval();
            if !bt_holds(want, v, self.tc_ptr32()) {
                return TYPE_NONE;
            }
            return self.ast_mut().const_value(cval_bits(v), want);
        }
        let mut l = ConstLin::new(BuiltinType::BT_COUNT);
        if y.kind == TypeKind::TYPE_GENERIC {
            let gp = self.mod_ast_ref(y.module).at_const(y.as_data.decl);
            if gp.kind != NodeKind::NODE_GENERIC_PARAM || !self.mod_ast_ref(y.module).ext_gparam(y.as_data.decl).is_const {
                return t;
            }
            let have = self.pkg().const_param_bt(y.module, y.as_data.decl);
            if have == want || !bt_is_int(have) {
                return t;
            }
            l = ConstLin::new(have);
            let _ = l.add_term(DefId { module: y.module, node: y.as_data.decl }, i128::one());
        } else if y.kind == TypeKind::TYPE_CONST_EXPR {
            l = *self.ast_ref().const_lin_at(y.as_data.inst);
            if l.to == want {
                return t;
            }
        } else {
            return t;
        }
        if !narrow && l.ty != want && !bt_widens(l.ty, want) {
            return TYPE_NONE;
        }
        l.to = want;
        return self.ast_mut().intern_const_lin(&l);
    }

    pub(module) fn tc_const_pos(self: &mut Self, t: TypeId, want: BuiltinType, m: ModuleId, aid: NodeId) TypeId {
        let r = self.tc_const_as(t, want, false);
        if r != TYPE_NONE || t == TYPE_NONE {
            return r;
        }
        if m == self.cur_module() {
            let sp = self.ast_ref().at_const(aid).span;
            let y = *self.type_at(t);
            if y.kind == TypeKind::TYPE_CONST {
                self.errors.emit_span(
                    dc::CONST_GENERIC_ARGUMENT_OUT_RANGE,
                    sp,
                    format("const generic argument {} is out of range for '{}'", y.cval(), bt_name(want)),
                );
            } else {
                let have = if y.kind == TypeKind::TYPE_GENERIC {
                    self.pkg().const_param_bt(y.module, y.as_data.decl)
                } else {
                    self.ast_ref().const_lin_at(y.as_data.inst).ty
                };
                self.errors.emit_span(
                    dc::MISMATCHED_TYPES_EXPECTED_FOUND,
                    sp,
                    format("mismatched types: expected '{}', found '{}'", bt_name(want), bt_name(have)),
                );
            }
        }
        return TYPE_ERROR;
    }

    pub(module) fn tc_const_arg(self: &mut Self, m: ModuleId, aid: NodeId, want: BuiltinType) TypeId {
        self.eng_hold(true);
        let w0 = self.vm_want;
        self.vm_want = pick(bt_is_int(want), Ast::builtin(want), TYPE_NONE);
        let r9 = self.tc_const_arg_i(m, aid, want);
        self.vm_want = w0;
        self.eng_hold(false);
        return r9;
    }

    @cold
    pub(module) fn err_assoc_const_args(self: &mut Self, at: tok::Span, nm: str, cs: &Defs8, n: usize) {
        self.errors.emit_span(
            dc::CANNOT_INFER_GENERIC_ARGUMENTS_ASSOCIATED_CONSTANT,
            at,
            format("cannot infer the generic arguments of associated constant '{}'; give explicit type arguments", nm),
        );
        for i in 0..pick(n < cs.len(), n, cs.len()) {
            self.note_decl_site("a candidate is declared here", cs[i]);
        }
    }

    fn tc_const_arg_i(self: &mut Self, m: ModuleId, aid: NodeId, want: BuiltinType) TypeId {
        self.ev_err = false;
        let mut ed = DefId { module: 0, node: NODE_NONE };
        let vp = self.tc_value_path(m, aid, &mut ed);
        let hd = ed;
        let an = *self.mod_ast_ref(m).at_const(aid);
        let mut target = NODE_NONE;
        if vp.node != NODE_NONE && self.mod_ast_ref(vp.module).at_const(vp.node).kind == NodeKind::NODE_VARIANT {
            target = vp.node;
        } else if vp.node == NODE_NONE && an.kind == NodeKind::NODE_MEMBER && an.as_member().path {
            ed = self.mod_ast_ref(m).resolution_def(an.as_data.member.object);
        } else {
            ed = DefId { module: 0, node: NODE_NONE };
        }
        if ed.node != NODE_NONE && self.mod_ast_ref(ed.module).at_const(ed.node).kind == NodeKind::NODE_ENUM {
            let ms = self.mod_ast_ref(ed.module).ext(ed.node).aggregate.members;
            let mut next: i64 = 0;
            let mut known = true;
            for j in 0..ms.len {
                let mid = self.mod_ast_ref(ed.module).list(ms)[j as usize];
                let vv = self.mod_ast_ref(ed.module).at_const(mid).as_data.variant.value;
                if vv != NODE_NONE {
                    if self.cir() == null {
                        known = false;
                        break;
                    }
                    let ev = self.ev(ed.module, vv);
                    if ev.kind != iri::IV_INT {
                        known = false;
                        break;
                    }
                    next = ev.i;
                }
                if mid == target {
                    return self.tc_const_value(m, aid, i128::from_i64(next), want);
                }
                next = next + 1;
            }
            if known {
                if m == self.cur_module() {
                    let vn = self.mod_ast_ref(m).at_const(an.as_data.member.member).as_data.name.text;
                    let en = self.tc_decl_name(ed);
                    self.errors.emit_span(
                        dc::NO_VARIANT,
                        vn,
                        format(
                            "no variant '{}' on '{}'",
                            self.mod_src(m).slice(vn.start as usize, vn.end as usize),
                            en.as_str(),
                        ),
                    );
                }
                return TYPE_ERROR;
            }
        } else if vp.node == NODE_NONE && hd.node != NODE_NONE && (an.kind == NodeKind::NODE_MEMBER || an.kind == NodeKind::NODE_TYPE_PATH) {
            if m == self.cur_module() {
                let mut os = an.span;
                let vn = if an.kind == NodeKind::NODE_MEMBER {
                    os = self.mod_ast_ref(m).at_const(an.as_data.member.object).span;
                    self.mod_ast_ref(m).at_const(an.as_data.member.member).as_data.name.text
                } else {
                    let tp = self.mod_ast_ref(m).at_const(aid).as_data.type_path;
                    let hn = self.mod_ast_ref(m).list(tp.parts)[tp.head as usize];
                    os.end = self.mod_ast_ref(m).at_const(hn).span.end;
                    self.mod_ast_ref(m).at_const(self.mod_ast_ref(m).list(tp.parts)[(tp.head + 1) as usize]).as_data.name.text
                };
                let nm = self.mod_src(m).slice(vn.start as usize, vn.end as usize);
                let mut cs = Defs8 {};
                let n = self.tc_assoc_consts(m, hd.module, hd.node, nm, &mut cs);
                if n == 0 || an.kind == NodeKind::NODE_MEMBER && self.mod_ast_ref(m).at_const(an.as_data.member.object).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                    self.errors.emit_span(
                        dc::NO_ASSOCIATED_CONSTANT,
                        vn,
                        format(
                            "no associated constant '{}' on '{}'",
                            nm,
                            self.mod_src(m).slice(os.start as usize, os.end as usize),
                        ),
                    );
                } else {
                    self.err_assoc_const_args(vn, nm, &cs, n);
                }
            }
            return TYPE_ERROR;
        }
        let mut lin = ConstLin::new(BuiltinType::BT_COUNT);
        if self.tc_lin_top(m, aid, want, &mut lin) {
            if !lin.is_concrete() {
                return self.tc_intern_form(&lin);
            }
            let v = lin.value();
            if bt_is_int(want) && !bt_holds(lin.ty, v, self.tc_ptr32()) {
                return self.tc_const_value(m, aid, v, lin.ty);
            }
            return self.tc_const_value(m, aid, v, want);
        }
        if self.lin_err || self.ev_err || m != self.cur_module() {
            return TYPE_ERROR;
        }
        let sp = self.mod_ast_ref(m).at_const(aid).span;
        if self.lin_ovf {
            if bt_is_int(want) {
                self.errors.emit_span(
                    dc::CONST_GENERIC_ARGUMENT_OVERFLOWS,
                    sp,
                    format("const generic argument overflows '{}'", bt_name(want)),
                );
            } else {
                self.errors.emit_span(
                    dc::CONST_GENERIC_ARGUMENT_OVERFLOWS,
                    sp,
                    format("const generic argument overflows"),
                );
            }
        } else if self.cir() != null && self.cir_mut().trap_get().len() != 0 {
            self.errors.emit_span(
                dc::CONST_GENERIC_ARGUMENT_MUST_CONSTANT_INTEGER,
                sp,
                format("const generic argument must be a constant integer: {}", self.cir_mut().trap_detail()),
            );
        } else {
            self.errors.emit_span(
                dc::CONST_GENERIC_ARGUMENT_MUST_CONSTANT_INTEGER,
                sp,
                format("const generic argument must be a constant integer"),
            );
        }
        return TYPE_ERROR;
    }

    fn tc_const_value(self: &mut Self, m: ModuleId, aid: NodeId, v: i128, want: BuiltinType) TypeId {
        let mut bt = want;
        if !bt_is_int(bt) {
            bt = pick(bt_holds(BuiltinType::BT_I64, v, false), BuiltinType::BT_I64, BuiltinType::BT_U64);
        }
        if !bt_holds(bt, v, self.tc_ptr32()) {
            if m == self.cur_module() {
                self.errors.emit_span(
                    dc::CONST_GENERIC_ARGUMENT_OUT_RANGE,
                    self.mod_ast_ref(m).at_const(aid).span,
                    format("const generic argument {} is out of range for '{}'", v, bt_name(bt)),
                );
            }
            return TYPE_ERROR;
        }
        return self.ast_mut().const_value(cval_bits(v), bt);
    }

    pub(module) fn tc_alias_use_steps(
        self: &mut Self,
        m: ModuleId,
        id: NodeId,
        d: DefId,
        prm: *const DefId,
        ta: *const TypeId,
        tn: u8,
    ) {
        let r = self.tc_alias_steps(d);
        let ptr32 = self.tc_ptr32();
        for i in (r >> 32) as usize..((r >> 32) + (r & 0xFFFFFFFFu64)) as usize {
            let st = *self.alias_pool.at(i);
            let mut l = ConstLin::new(st.lin.ty);
            if !lin_subst_form(self.ast_ref(), &st.lin, prm, ta, tn, &mut l, ptr32, 0) {
                if m == self.cur_module() && self.st_capture == 0 {
                    let an = self.tc_decl_name_of(d);
                    self.errors.emit_span(
                        dc::CONST_EXPRESSION_ALIAS_HAS_NO_LINEAR,
                        self.ast_ref().at_const(id).span,
                        format(
                            "const expression {{{}}} of alias '{}' has no linear form for these arguments",
                            self.mod_src(st.module).slice(st.span.start as usize, st.span.end as usize),
                            an.as_str(),
                        ),
                    );
                }
                return;
            }
            l.ty = st.lin.ty;
            l.to = st.lin.to;
            let mut cs = st;
            cs.lin = l;
            cs.key = id;
            self.tc_step_use(m, id, cs);
        }
        let an = self.mod_ast_ref(m).at_const(id);
        let args = if an.kind == NodeKind::NODE_TYPE_PATH {
            self.mod_ast_ref(m).at_const(id).as_data.type_path.args
        } else if an.kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            an.as_data.specialization.types
        } else {
            NodeList { start: 0, len: 0 }
        };
        let mut w: u32 = 0;
        for j in 0..tn {
            let mut wn = NODE_NONE;
            while w < args.len && wn == NODE_NONE {
                let c = self.mod_ast_ref(m).list(args)[w as usize];
                w += 1;
                if self.mod_ast_ref(m).at_const(c).kind != NodeKind::NODE_LIFETIME {
                    wn = c;
                }
            }
            let y = *self.type_at(unsafe ta[j as usize]);
            if y.kind != TypeKind::TYPE_CONST_EXPR {
                continue;
            }
            let braced = wn != NODE_NONE && self.mod_ast_ref(m).is_const_expr_arg(wn);
            let at = pick(braced, wn, id);
            let cs = ConstStep {
                lin: *self.ast_ref().const_lin_at(y.as_data.inst),
                div: i128::zero(),
                key: id,
                owner: NODE_NONE,
                module: m,
                span: paren_span(self.mod_src(m), self.mod_ast_ref(m).at_const(at).span),
                root: false,
                canon: !braced,
                idx: false,
            };
            self.tc_step_emit(m, cs);
        }
    }

    fn tc_step_use(self: &mut Self, m: ModuleId, uid: NodeId, s: ConstStep) {
        if !s.lin.is_concrete() {
            self.tc_step_emit(m, s);
            return;
        }
        if s.holds(s.lin.k, self.tc_ptr32()) || m != self.cur_module() || self.st_capture != 0 {
            return;
        }
        let sp = self.ast_ref().at_const(uid).span;
        if s.canon {
            self.errors.emit_span(
                dc::CONST_GENERIC_ARGUMENT_OUT_RANGE,
                sp,
                format("const generic argument {} is out of range for '{}'", s.lin.value(), bt_name(s.lin.ty)),
            );
            return;
        }
        let text = self.mod_src(s.module).slice(s.span.start as usize, s.span.end as usize);
        if s.div.is_zero() {
            let bt = pick(bt_holds(s.lin.ty, s.lin.value(), self.tc_ptr32()), s.lin.to, s.lin.ty);
            self.errors.emit_span(
                dc::CONST_EXPRESSION_OVERFLOWS,
                sp,
                format("const expression {{{}}} overflows {}", text, bt_name(bt)),
            );
        } else {
            self.errors.emit_span(
                dc::CONST_EXPRESSION_TRUNCATES_NEGATIVE_QUOTIENT_CONST,
                sp,
                format(
                    "const expression {{{}}} truncates the negative quotient {} / {}: a const-generic division needs a dividend that is not negative or a divisor that divides it",
                    text,
                    s.lin.k,
                    s.div,
                ),
            );
        }
        let sm = self.pkg();
        self.errors.note(
            format(
                "the alias computes it here\n{}",
                diag::render_site(
                    &sm.modules[s.module as usize].source,
                    &sm.modules[s.module as usize].file,
                    s.span.start,
                    s.span.end - s.span.start,
                ).as_str(),
            ),
        );
    }

    fn tc_alias_steps(self: &mut Self, d: DefId) u64 {
        let key = d.module as u64 << 32 | d.node as u64;
        switch self.alias_steps.get(&key) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
        self.alias_steps.insert(key, 0);
        let mark = self.st_cap.len();
        self.st_capture += 1;
        self.st_nocache += 1;
        let held = replace(&mut self.errors, diag::Errors::new());
        let _ = self.lower_type_in(d.module, self.mod_ast_ref(d.module).at_const(d.node).as_data.type_alias.ty);
        self.errors = held;
        self.st_nocache -= 1;
        self.st_capture -= 1;
        let start = self.alias_pool.len();
        for i in mark..self.st_cap.len() {
            self.alias_pool.push(*self.st_cap.at(i));
        }
        self.st_cap.truncate(mark);
        let r = start as u64 << 32 | (self.alias_pool.len() - start) as u64;
        self.alias_steps.insert(key, r);
        return r;
    }
}

fn lin_div_exact(x: i128, d: i128, q: &mut i128) bool {
    let mut r = i128::zero();
    let v = x.divmod(&d, &mut r);
    if !r.is_zero() {
        return false;
    }
    *q = v;
    return true;
}

const fn paren_span(src: str, sp: tok::Span) tok::Span {
    let mut open: i64 = 0;
    for i in sp.start..sp.end {
        if src[i as usize] == b'(' {
            open += 1;
        } else if src[i as usize] == b')' {
            open -= 1;
        }
    }
    let mut r = sp;
    let mut k = r.start;
    while open < 0 && k > 0 {
        k -= 1;
        let c = src[k as usize];
        if c == b'(' {
            open += 1;
            r.start = k;
        } else if c != b' ' && c != b'\t' && c != b'\n' && c != b'\r' {
            break;
        }
    }
    k = r.end;
    while open > 0 && k as usize < src.len() {
        let c = src[k as usize];
        k += 1;
        if c == b')' {
            open -= 1;
            r.end = k;
        } else if c != b' ' && c != b'\t' && c != b'\n' && c != b'\r' {
            break;
        }
    }
    return r;
}

fn lin_divide(src: &ConstLin, d: i128, out: &mut ConstLin) bool {
    if src.div_of() != i128::one() {
        return false;
    }
    let mut r = *out;
    let mut q = i128::zero();
    if !lin_div_exact(src.k, d, &mut q) || !lin_acc(&mut r.k, i128::one(), q) {
        return false;
    }
    for i in 0..src.n {
        if !lin_div_exact(src.c[i as usize], d, &mut q) || !r.add_term(src.p[i as usize], q) {
            return false;
        }
    }
    *out = r;
    return true;
}

extend TypeChecker {
    fn expr_has_call(self: &Self, id: NodeId, depth: u32) bool {
        if id == NODE_NONE || depth > 64 {
            return depth > 64;
        }
        let a = self.ast_ref();
        let n = a.at_const(id);
        switch n.kind {
            NODE_CALL => {
                return true;
            },
            NODE_UNARY => {
                return self.expr_has_call(n.as_data.unary.operand, depth + 1);
            },
            NODE_BINARY | NODE_ASSIGNMENT => {
                return self.expr_has_call(n.as_data.binary.left, depth + 1) || self.expr_has_call(
                    n.as_data.binary.right,
                    depth + 1,
                );
            },
            NODE_CAST => {
                return self.expr_has_call(n.as_data.cast.expression, depth + 1);
            },
            NODE_MEMBER => {
                if n.as_member().path {
                    return false;
                }
                return self.expr_has_call(n.as_data.member.object, depth + 1);
            },
            NODE_INDEX => {
                return self.expr_has_call(n.as_data.index.object, depth + 1) || self.expr_has_call(
                    n.as_data.index.index,
                    depth + 1,
                );
            },
            NODE_STRUCT_INITIALIZER => {
                let fields = n.as_data.struct_initializer.fields;
                for i in 0..fields.len {
                    let fid = a.list(fields)[i as usize];
                    if a.at_const(fid).kind == NodeKind::NODE_FIELD_INITIALIZER && self.expr_has_call(
                        a.at_const(fid).as_data.field_initializer.value,
                        depth + 1,
                    ) {
                        return true;
                    }
                }
                return false;
            },
            NODE_ARRAY_LITERAL | NODE_TUPLE => {
                let elements = n.as_data.array_literal.elements;
                for i in 0..elements.len {
                    if self.expr_has_call(a.list(elements)[i as usize], depth + 1) {
                        return true;
                    }
                }
                return false;
            },
            NODE_IF | NODE_MATCH | NODE_BLOCK => {
                return true;
            },
            _ => {},
        }
        return false;
    }

    fn tc_mandatory_const(self: &mut Self, id: NodeId, value: NodeId, ty: TypeId) {
        self.eng_hold(true);
        self.tc_mandatory_const_i(id, value, ty);
        self.eng_hold(false);
    }

    fn tc_mandatory_const_i(self: &mut Self, id: NodeId, value: NodeId, ty: TypeId) {
        if self.cir() == null {
            return;
        }
        let m = self.cur_module();
        self.ev_err = false;
        let calls = self.expr_has_call(value, 0);
        if calls && self.ev_static(m, value).ok {
            return;
        }
        let v = self.ev(m, value);
        if v.kind != iri::IV_NONE || self.ev_err {
            return;
        }
        if self.cir_mut().trap_get().len() == 0 && !calls && self.cir_mut().folded_agg(m, value) {
            return;
        }
        let tk = self.cir_mut().trap_kind_get();
        if !calls && tk != iri::IT_TRAP_NONE && tk != iri::IT_TRAP_CYCLE && self.cir_mut().trap_in_item() {
            return;
        }
        if self.cir_mut().trap_get().len() != 0 {
            let cd = self.ast_ref().at_const(id).as_const_def();
            let sp = self.name_span(cd.name);
            self.errors.emit_span(
                dc::CANNOT_EVALUATED_COMPILE_TIME,
                sp,
                format(
                    "{} '{}' cannot be evaluated at compile time: {}",
                    pick(cd.is_static_mut, "static", "constant"),
                    diag::span_str(self.source, sp.start, sp.end),
                    self.cir_mut().trap_detail(),
                ),
            );
        } else {
            let cd = self.ast_ref().at_const(id).as_const_def();
            let strict = if cd.is_local {
                !self.tc_local_const_per_inst(id, ty)
            } else {
                self.ast_ref().container_of(id) == NODE_NONE
            };
            self.cir_mut().defer_const(m, id, strict);
        }
    }

    pub(module) fn check_static_assert(self: &mut Self, id: NodeId) {
        self.eng_hold(true);
        self.check_static_assert_i(id);
        self.eng_hold(false);
    }

    fn check_static_assert_i(self: &mut Self, id: NodeId) {
        let left = self.ast_ref().at_const(id).as_data.binary.left;
        let ct0 = self.ct_n;
        let cx0 = self.ct_ctx;
        self.ct_ctx = "static assertion cannot be evaluated";
        let ok = self.check_cond(left, "static_assert");
        self.ct_ctx = cx0;
        if !ok || self.ct_n != ct0 {
            return;
        }
        let sp = self.ast_ref().at_const(left).span;
        if self.cir() == null {
            return;
        }
        self.ev_err = false;
        let v = self.ev(self.cur_module(), left);
        if v.kind == iri::IV_BOOL && v.i == 0 {
            let mut msg = String::from_str("static assertion failed");
            let right = self.ast_ref().at_const(id).as_data.binary.right;
            if right != NODE_NONE {
                let raw = self.ast_ref().at_const(right).as_data.literal.raw;
                if raw.end > raw.start + 2 {
                    msg.format_into(": {}", diag::span_str(self.source, raw.start + 1, raw.end - 1));
                }
            }
            self.errors.emit_span(dc::STATIC_ASSERTION_FAILED, sp, msg);
        } else if v.kind == iri::IV_NONE && !self.ev_err {
            let trap = self.cir_mut().trap_get();
            if trap.len() != 0 {
                self.errors.emit_span(
                    dc::STATIC_ASSERTION_CANNOT_EVALUATED,
                    sp,
                    format("static assertion cannot be evaluated: {}", self.cir_mut().trap_detail()),
                );
            } else {
                let cm = self.cur_module();
                let non_gen = !self.tc_generic_body();
                self.cir_mut().defer_assert(cm, left, non_gen);
            }
        }
    }

    pub(module) fn check_const_decl(self: &mut Self, id: NodeId, declared: TypeId) {
        let cd = self.ast_ref().at_const(id).as_const_def();
        self.tc_check_link_section(id, false);
        self.tc_no_reg(cd.ty, declared);
        if cd.c_macro && declared != TYPE_ERROR && !self.is_int(declared) && !self.is_bool(declared) {
            self.errors.emit_span(
                dc::CONSTANT_EXTERN_C_BLOCK_VALUE_INTEGER,
                self.ast_ref().at_const(cd.ty).span,
                format(
                    "a constant of an 'extern \"C\"' block with a value is an integer or a 'bool': the build checks it against the header",
                ),
            );
        }
        let dtk = self.type_at(declared).kind;
        if !cd.is_extern && !cd.is_static_mut && dtk != TypeKind::TYPE_BUILTIN {
            let bad = self.tc_const_alloc_state(declared, 0);
            if bad != TYPE_NONE {
                let sp = self.name_span(cd.name);
                let tn = self.type_str(bad);
                self.errors.emit_span(
                    dc::CONSTANT_CANNOT_USE_STATEFUL_ALLOCATOR,
                    sp,
                    format("a constant cannot use the stateful allocator '{}'", tn.as_str()),
                );
                self.errors.note(
                    format(
                        "a constant's storage is static data that no allocator provided, so allocator state beside it describes memory that does not exist; use a zero-sized allocator",
                    ),
                );
            }
        }
        if !cd.is_extern && !cd.is_static_mut && self.tc_has_interior(declared, 0) && !self.type_satisfies(
            declared,
            self.marker_iface(true),
            0,
        ) {
            let sp = self.name_span(cd.name);
            let tn = self.type_str(declared);
            self.errors.emit_span(
                dc::CONSTANT_TYPE_HOLDS_UNSAFECELL_BUT_NOT,
                sp,
                format(
                    "a constant of type '{}' holds an 'UnsafeCell' but is not 'Sync': every task shares it",
                    tn.as_str(),
                ),
            );
        }
        if cd.value != NODE_NONE {
            let init0 = self.const_init;
            if cd.is_local && !cd.is_static_mut {
                let vsp = self.ast_ref().at_const(cd.value).span;
                self.const_init = vsp.start as u64 << 32 | vsp.end as u64;
            }
            let ct0 = self.ct_n;
            let item0 = self.ct_item;
            let cd0 = self.ct_cd;
            self.ct_item = id;
            self.ct_cd = self.icx.closure_depth;
            self.check_expr_w(cd.value, declared);
            self.ct_item = item0;
            self.ct_cd = cd0;
            self.const_init = init0;
            self.const_value = !cd.is_static_mut;
            if !self.compatible(declared, cd.value) {
                self.err_mismatch_ann(cd.value, declared, self.cur_module(), cd.ty);
            }
            self.const_value = false;
            if !cd.is_extern && self.ct_n == ct0 {
                self.tc_mandatory_const(id, cd.value, declared);
            }
        }
        let mut et = declared;
        while self.type_at(et).kind == TypeKind::TYPE_ARRAY {
            et = self.type_at(et).as_data.arr.elem;
        }
        let etk = self.type_at(et).kind;
        if cd.is_static_mut && etk != TypeKind::TYPE_POINTER && etk != TypeKind::TYPE_REFERENCE && self.tc_type_is_free(
            declared,
        ) {
            let sp = self.ast_ref().at_const(id).span;
            self.errors.emit_span(
                dc::STATIC_MUT_CANNOT_HOLD_OWNING_FREE,
                sp,
                format("a 'static mut' cannot hold an owning (Free) type"),
            );
            self.errors.note(format("no scope ever frees a global; store a scalar/view or manage the value locally"));
        }
    }

    pub(module) fn reach_ready(self: &mut Self) {
        let p = unsafe &*self.package;
        if p.sched.ncomp != 0 && self.cur_item != loader::ITEM_NONE {
            self.reach.of_comp(p, p.sched.comp[self.cur_item as usize]);
        }
    }

    pub(module) fn eng_hold(self: &Self, on: bool) {
        let ce = self.cir();
        if ce != null {
            let c = unsafe &mut *ce;
            if on {
                c.eng_lock();
            } else {
                c.eng_unlock();
            }
        }
    }

    fn eng_read(self: &mut Self, on: bool) {
        if on {
            let ce = unsafe &mut *self.cir();
            ce.eng_lock();
            ce.set_reader(self.cur_item, &mut self.reach);
        } else {
            self.cir_mut().set_reader(loader::ITEM_NONE, null);
            self.cir_mut().eng_unlock();
        }
    }

    pub(module) fn ev(self: &mut Self, m: ModuleId, id: NodeId) iri::IVal {
        self.eng_read(true);
        let prev_fn = self.cir_mut().cur_fn;
        self.cir_mut().cur_fn = DefId { module: self.cur_module(), node: self.icx.current_fn };
        self.cir_mut().err_refused = false;
        let v = self.cir_mut().eval(m, id);
        self.cir_mut().cur_fn = prev_fn;
        self.ev_err = self.ev_err || self.cir_mut().err_refused;
        self.eng_read(false);
        return v;
    }

    pub(module) fn ev_static(self: &mut Self, m: ModuleId, id: NodeId) iri::StaticRes {
        self.eng_read(true);
        let prev_fn = self.cir_mut().cur_fn;
        self.cir_mut().cur_fn = DefId { module: self.cur_module(), node: self.icx.current_fn };
        self.cir_mut().err_refused = false;
        let r = self.cir_mut().eval_static(m, id);
        self.cir_mut().cur_fn = prev_fn;
        self.ev_err = self.ev_err || self.cir_mut().err_refused;
        self.eng_read(false);
        return r;
    }

    pub(module) fn fn_recheck_as(self: &mut Self, m: ModuleId, id: NodeId) u8 {
        self.eng_read(true);
        self.cir_mut().err_refused = false;
        let r = self.cir_mut().fn_recheck(m, id);
        self.ev_err = self.ev_err || self.cir_mut().err_refused;
        self.eng_read(false);
        return r;
    }
}
