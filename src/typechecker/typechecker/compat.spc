// Literal adoption and wide literals (`tc_lit_*`, `check_literal`), type compatibility,
// coercions and casts (`tc_coerce_*`, `tc_cast_*`), feature/assignability/mutability checks.
import typechecker::typechecker::core as *;
import typechecker::typechecker::const_eval as *;
import typechecker::typechecker::lifetimes as *;
import typechecker::typechecker::types as *;
import typechecker::typechecker::methods as *;
import typechecker::typechecker::gen_reflect as *;
import typechecker::typechecker::satisfaction as *;
import typechecker::typechecker::obligations as *;
import typechecker::typechecker::calls as *;
import typechecker::typechecker::ops_fmt as *;
import typechecker::typechecker::exprs as *;
import typechecker::typechecker::decls as *;
import std::spec::seq as *;
import math;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import module::loader as loader;
import pattern::pattern as pat;
import ir::interp as iri;
import typechecker::infer as inf;
import utils::errors as diag;
import typechecker::render as *;
import utils::diag_codes as dc;

extend<'a> TypeChecker<'a> {
    @cold
    fn err_lit_range(self: &mut Self, node: NodeId, ty: TypeId) {
        let tn = self.type_str(ty);
        let sp = self.ast_ref().at_const(node).span;
        self.errors.emit_span(
            dc::INTEGER_LITERAL_OUT_RANGE,
            sp,
            format("integer literal is out of range for '{}'", tn.as_str()),
        );
    }

    @cold
    pub(module) fn err_neg_unsigned(self: &mut Self, node: NodeId, ty: TypeId) {
        let tn = self.type_str(ty);
        let sp = self.ast_ref().at_const(node).span;
        self.errors.emit_span(
            dc::CANNOT_APPLY_UNARY_OPERATOR_TYPE,
            sp,
            format("cannot apply unary operator '-' to type '{}'", tn.as_str()),
        );
    }

    pub(module) fn lit_adopt(self: &mut Self, lit: NodeId, k: u8, ty: TypeId) bool {
        let b = self.bt_of(ty);
        if k == 3 {
            if bt_is_int(b) {
                self.ast_mut().set_type(lit, ty);
            }
        } else if bt_is_int(b) {
            if k == 2 {
                return false;
            }
            let _ = self.tc_lit_set_int(lit, ty, true, false, false);
        } else if k == 1 && bt_is_float(b) {
            return false;
        } else if k == 2 && bt_is_float(b) {
            self.tc_lit_set_flt(lit, ty);
            let _ = self.tc_lit_frange(lit, ty, true);
        }
        return true;
    }

    fn tc_lit_leafk(self: &Self, n: NodeId) u8 {
        let a = self.ast_ref();
        let mut lit = n;
        if a.at_const(n).kind == NodeKind::NODE_UNARY {
            lit = a.at_const(n).as_data.unary.operand;
        }
        let lk = self.tc_lim(lit);
        if lk != 0 {
            return lk;
        }
        let nd = a.at_const(lit);
        if nd.kind != NodeKind::NODE_LITERAL || self.tc_literal_pinned(lit) {
            return 0;
        }
        let tt = nd.as_literal().token_type;
        if tt == TokenType::IntegerLiteral && !lit_width_suffix(self.source, nd.as_data.literal.raw) {
            return 1;
        }
        if tt == TokenType::FloatLiteral {
            return 2;
        }
        return 0;
    }

    pub(module) const fn tc_char_lit(self: &Self, n: NodeId) bool {
        let nd = self.ast_ref().at_const(n);
        if nd.kind != NodeKind::NODE_LITERAL {
            return false;
        }
        let tt = nd.as_literal().token_type;
        return tt == TokenType::CharacterLiteral || tt == TokenType::ByteCharacterLiteral;
    }

    const fn tc_lit_is_leaf(self: &Self, n: NodeId) bool {
        let a = self.ast_ref();
        let nd = a.at_const(n);
        let lit = if nd.kind == NodeKind::NODE_UNARY {
            nd.as_data.unary.operand
        } else {
            n
        };
        return a.at_const(lit).kind == NodeKind::NODE_LITERAL && (lit == n || nd.as_unary().op == TokenType::Minus) || self.tc_lim(
            lit,
        ) != 0 && (lit == n || nd.as_unary().op == TokenType::Minus);
    }

    pub(module) const fn tc_lim(self: &Self, n: NodeId) u8 {
        let a = self.ast_ref();
        let nd = a.at_const(n);
        if nd.kind != NodeKind::NODE_MEMBER || !nd.as_member().path {
            return 0;
        }
        let obj = nd.as_data.member.object;
        if a.at_const(obj).kind != NodeKind::NODE_IDENTIFIER || a.resolution_def(obj).node != NODE_NONE {
            return 0;
        }
        let ms = a.at_const(nd.as_data.member.member).as_data.name.text;
        if !span_is(self.source, ms, "MIN") && !span_is(self.source, ms, "MAX") {
            return 0;
        }
        let b = bt_of_name(self.source, a.at_const(obj).span);
        if b < 0 {
            return 0;
        }
        if bt_is_int(b as BuiltinType) {
            return 1;
        }
        return pick(bt_is_float(b as BuiltinType), 2u8, 0u8);
    }

    const fn tc_lim_of(self: &Self, n: NodeId, is_max: &mut bool) BuiltinType {
        let a = self.ast_ref();
        let nd = a.at_const(n);
        *is_max = span_is(self.source, a.at_const(nd.as_data.member.member).as_data.name.text, "MAX");
        return bt_of_name(self.source, a.at_const(nd.as_data.member.object).span) as BuiltinType;
    }

    pub(module) const fn tc_lim_int(self: &Self, n: NodeId, mag: &mut u64, neg: &mut bool) {
        let mut is_max = false;
        let b = self.tc_lim_of(n, &mut is_max);
        let mx = bt_int_max(b, self.tc_ptr32());
        let signed = b == BuiltinType::BT_I8 || b == BuiltinType::BT_I16 || b == BuiltinType::BT_I32 || b == BuiltinType::BT_I64 || b == BuiltinType::BT_ISIZE;
        *neg = signed && !is_max;
        if is_max {
            *mag = pick(mx == 0, 0xFFFFFFFFFFFFFFFFu64, mx);
        } else {
            *mag = pick(signed, mx + 1, 0u64);
        }
    }

    const fn tc_lim_flt(self: &Self, n: NodeId) f64 {
        let mut is_max = false;
        let b = self.tc_lim_of(n, &mut is_max);
        let v: f64 = if b == BuiltinType::BT_F32 {
            3.4028234663852886e38
        } else {
            1.7976931348623157e308
        };
        return pick(is_max, v, -v);
    }

    fn tc_leaf_mag(self: &Self, lit: NodeId, mag: &mut u64, neg: &mut bool) bool {
        if self.tc_lim(lit) == 1 {
            self.tc_lim_int(lit, mag, neg);
            return true;
        }
        *neg = false;
        return self.lit_mag(lit, mag);
    }

    const fn tc_lit_below(self: &Self, n: NodeId) NodeId {
        let nd = self.ast_ref().at_const(n);
        if nd.kind == NodeKind::NODE_BINARY {
            return nd.as_data.binary.left;
        }
        return nd.as_data.unary.operand;
    }

    pub(module) fn tc_lit_kind(self: &Self, id: NodeId) u8 {
        let a = self.ast_ref();
        let mut n = id;
        let mut k: u8 = 0;
        let mut int_only = false;
        while !self.tc_lit_is_leaf(n) {
            let nd = a.at_const(n);
            if nd.kind == NodeKind::NODE_BINARY {
                let ok = lit_arith_op(nd.as_binary().op);
                if ok == 0 {
                    return 0;
                }
                int_only = int_only || ok == 2;
                let rk = self.tc_lit_kind(nd.as_data.binary.right);
                if rk == 0 || int_only && rk == 2 || k != 0 && k != rk {
                    return 0;
                }
                k = rk;
            } else if nd.kind != NodeKind::NODE_UNARY || nd.as_unary().op != TokenType::Minus {
                return 0;
            }
            n = self.tc_lit_below(n);
        }
        let lk = self.tc_lit_leafk(n);
        if lk == 0 || int_only && lk == 2 || k != 0 && k != lk {
            return 0;
        }
        return lk;
    }

    pub(module) fn tc_lit_step(self: &Self, b: NodeId, k: u8) u8 {
        let bd = self.ast_ref().at_const(b).as_binary();
        let ok = lit_arith_op(bd.op);
        if ok == 0 {
            return 0;
        }
        let rk = self.tc_lit_kind(bd.right);
        if rk != k || ok == 2 && k != 1 {
            return 0;
        }
        return k;
    }

    fn tc_lit_leaf_ival(self: &Self, n: NodeId, bt: BuiltinType, out: &mut i64) u8 {
        let a = self.ast_ref();
        let minus = a.at_const(n).kind == NodeKind::NODE_UNARY;
        let lit = if minus {
            a.at_const(n).as_data.unary.operand
        } else {
            n
        };
        let mut mag: u64 = 0;
        let mut lneg = false;
        if !self.tc_leaf_mag(lit, &mut mag, &mut lneg) {
            return 2;
        }
        let neg = minus != lneg && mag != 0;
        if bt == BuiltinType::BT_U64 {
            if neg && mag != 0 {
                return 1;
            }
        } else if !tc_lit_in_range(bt, mag, neg, false) {
            return 1;
        }
        *out = if neg {
            mag.wrapping_neg() as i64
        } else {
            mag as i64
        };
        return 0;
    }

    fn tc_lit_ival(self: &Self, id: NodeId, bt: BuiltinType, out: &mut i64) u8 {
        let a = self.ast_ref();
        let mut spine = Vector::<NodeId>::new();
        let mut n = id;
        while !self.tc_lit_is_leaf(n) {
            spine.push(n);
            n = self.tc_lit_below(n);
        }
        let mut v: i64 = 0;
        let st = self.tc_lit_leaf_ival(n, bt, &mut v);
        if st != 0 {
            return st;
        }
        let mut i = spine.len();
        while i > 0 {
            i -= 1;
            let nd = a.at_const(*spine.at(i));
            let mut r: i64 = 0;
            let mut os: u8 = 0;
            if nd.kind == NodeKind::NODE_BINARY {
                let mut rv: i64 = 0;
                let rs = self.tc_lit_ival(nd.as_data.binary.right, bt, &mut rv);
                if rs != 0 {
                    return rs;
                }
                os = lit_int_op(nd.as_binary().op, v, rv, bt, &mut r);
            } else {
                os = lit_int_op(TokenType::Minus, 0, v, bt, &mut r);
            }
            if os != 0 {
                return os;
            }
            v = r;
        }
        *out = v;
        return 0;
    }

    fn tc_lit_set_int(self: &mut Self, id: NodeId, ty: TypeId, report: bool, probe: bool, first: bool) bool {
        let tb = self.bt_of(ty);
        let mut ok = true;
        let mut n = id;
        let uns = bt_is_uint(tb);
        while !self.tc_lit_is_leaf(n) {
            if !probe {
                self.ast_mut().set_type(n, ty);
            }
            if self.ast_ref().at_const(n).kind == NodeKind::NODE_BINARY {
                ok = self.tc_lit_set_int(self.ast_ref().at_const(n).as_data.binary.right, ty, report, probe, first) && ok;
                if !ok && probe {
                    return false;
                }
            } else if uns {
                if probe {
                    return false;
                }
                ok = false;
                if report {
                    self.err_neg_unsigned(n, ty);
                }
            }
            n = self.tc_lit_below(n);
        }
        let lit = if self.ast_ref().at_const(n).kind == NodeKind::NODE_UNARY {
            self.ast_ref().at_const(n).as_data.unary.operand
        } else {
            n
        };
        if self.tc_lim(lit) != 0 {
            self.tc_lim_resolve(lit);
        } else if first {
            let _ = self.check_literal(lit, TYPE_NONE);
        }
        let mut mag: u64 = 0;
        let mut lneg = false;
        if uns && lit != n {
            if probe {
                return false;
            }
            ok = false;
            if report {
                self.err_neg_unsigned(n, ty);
            }
        } else if self.tc_leaf_mag(lit, &mut mag, &mut lneg) && !tc_lit_in_range(
            tb,
            mag,
            lit != n != lneg && mag != 0,
            self.tc_ptr32(),
        ) {
            if probe {
                return false;
            }
            ok = false;
            if report {
                self.err_lit_range(n, ty);
            }
        }
        if !probe {
            self.ast_mut().set_type(n, ty);
            self.ast_mut().set_type(lit, ty);
        }
        return ok;
    }

    fn tc_lit_set_flt(self: &mut Self, id: NodeId, ty: TypeId) {
        let mut n = id;
        while !self.tc_lit_is_leaf(n) {
            self.ast_mut().set_type(n, ty);
            if self.ast_ref().at_const(n).kind == NodeKind::NODE_BINARY {
                self.tc_lit_set_flt(self.ast_ref().at_const(n).as_data.binary.right, ty);
            }
            n = self.tc_lit_below(n);
        }
        let lit = self.tc_lit_below_leaf(n);
        if self.tc_lim(lit) != 0 {
            self.tc_lim_resolve(lit);
        }
        self.ast_mut().set_type(n, ty);
        self.ast_mut().set_type(lit, ty);
    }

    fn tc_lim_resolve(self: &mut Self, lit: NodeId) {
        let mem = self.ast_ref().at_const(lit).as_data.member.member;
        if self.ast_ref().resolution_def(mem).node == NODE_NONE {
            let _ = self.check_path_member(lit, TYPE_NONE);
        }
    }

    const fn tc_lit_below_leaf(self: &Self, n: NodeId) NodeId {
        let nd = self.ast_ref().at_const(n);
        if nd.kind == NodeKind::NODE_UNARY {
            return nd.as_data.unary.operand;
        }
        return n;
    }

    pub(module) fn tc_float_lit_unpinned(self: &Self, node: NodeId) bool {
        let mut v = self.ast_ref().at_const(node);
        let mut vid = node;
        if v.kind == NodeKind::NODE_UNARY && v.as_unary().op == TokenType::Minus {
            vid = v.as_data.unary.operand;
            v = self.ast_ref().at_const(vid);
        }
        return v.kind == NodeKind::NODE_LITERAL && v.as_literal().token_type == TokenType::FloatLiteral && !self.tc_literal_pinned(
            vid,
        );
    }

    fn tc_flit_value(self: &Self, lit: NodeId, out: &mut f64) bool {
        let lr = self.ast_ref().at_const(lit).as_data.literal.raw;
        return switch float_literal_value(self.source, lr, false) {
            Some(v) => {
                *out = v;
                true
            },
            None => false,
        };
    }

    fn tc_lit_fval(self: &Self, id: NodeId, out: &mut f64, flags: &mut u8) bool {
        let a = self.ast_ref();
        let mut spine = Vector::<NodeId>::new();
        let mut n = id;
        while !self.tc_lit_is_leaf(n) {
            spine.push(n);
            n = self.tc_lit_below(n);
        }
        let mut v: f64 = 0.0;
        let lit = self.tc_lit_below_leaf(n);
        if self.tc_lim(lit) == 2 {
            v = self.tc_lim_flt(lit);
        } else if !self.tc_flit_value(lit, &mut v) {
            return false;
        }
        if n != lit {
            v = -v;
        }
        if v - v != 0.0 {
            *flags = *flags | 2;
        } else if past_f32(v) {
            *flags = *flags | 1;
        }
        let mut i = spine.len();
        while i > 0 {
            i -= 1;
            let nd = a.at_const(*spine.at(i));
            if nd.kind != NodeKind::NODE_BINARY {
                v = -v;
                continue;
            }
            let mut c: f64 = 0.0;
            if !self.tc_lit_fval(nd.as_data.binary.right, &mut c, flags) {
                return false;
            }
            let op = nd.as_binary().op;
            let r = if op == TokenType::Plus {
                v + c
            } else if op == TokenType::Minus {
                v - c
            } else if op == TokenType::Star {
                v * c
            } else if op == TokenType::Slash {
                v / c
            } else {
                math::fmod(v, c)
            };
            if r - r != 0.0 {
                if v - v == 0.0 && c - c == 0.0 && !(op == TokenType::Slash && c == 0.0) {
                    *flags = *flags | 2;
                }
            } else if past_f32(r) {
                *flags = *flags | 1;
            }
            v = r;
        }
        *out = v;
        return true;
    }

    fn tc_lit_frange(self: &mut Self, id: NodeId, fty: TypeId, declared: bool) TypeId {
        let mut v: f64 = 0.0;
        let mut fl: u8 = 0;
        if !self.tc_lit_fval(id, &mut v, &mut fl) || fl == 0 {
            return fty;
        }
        let f64t = Ast::builtin(BuiltinType::BT_F64);
        if (fl & 2) == 0 && self.bt_of(fty) == BuiltinType::BT_F64 {
            return fty;
        }
        let mut t = fty;
        if !declared {
            t = f64t;
            self.tc_lit_set_flt(id, t);
            if (fl & 2) == 0 {
                return t;
            }
        }
        let tn = self.type_str(t);
        let what = pick(self.tc_lit_is_leaf(id), "float literal", "float constant expression");
        let sp = self.ast_ref().at_const(id).span;
        self.errors.emit_span(dc::OUT_RANGE, sp, format("{} is out of range for '{}'", what, tn.as_str()));
        return t;
    }

    pub(module) fn tc_lit_arith(self: &mut Self, id: NodeId, k: u8, expected: TypeId) TypeId {
        let eb = if expected != TYPE_NONE {
            self.bt_of(expected)
        } else {
            BuiltinType::BT_COUNT
        };
        if k == 2 {
            let declared = bt_is_float(eb);
            let fty = if declared {
                expected
            } else {
                Ast::builtin(BuiltinType::BT_F32)
            };
            self.tc_lit_set_flt(id, fty);
            return self.tc_lit_frange(id, fty, declared);
        }
        if bt_is_int(eb) {
            let _ = self.tc_lit_set_int(id, expected, true, false, true);
            return expected;
        }
        for b in [BuiltinType::BT_I32, BuiltinType::BT_I64, BuiltinType::BT_U64] {
            let mut v: i64 = 0;
            if self.tc_lit_ival(id, b, &mut v) != 1 {
                let t = Ast::builtin(b);
                let _ = self.tc_lit_set_int(id, t, true, false, true);
                return t;
            }
        }
        if self.ghost != 0 {
            let t = Ast::builtin(BuiltinType::BT_INT);
            let _ = self.tc_lit_set_int(id, t, true, false, true);
            return t;
        }
        let sp = self.ast_ref().at_const(id).span;
        self.errors.emit_span(
            dc::INTEGER_CONSTANT_EXPRESSION_DOES_NOT_FIT,
            sp,
            format("integer constant expression does not fit in 'i32', 'i64' or 'u64'"),
        );
        let t = Ast::builtin(BuiltinType::BT_I64);
        let _ = self.tc_lit_set_int(id, t, false, false, true);
        return t;
    }

    fn dyn_coerce_alloc(self: &mut Self, node: NodeId, src: TypeId, dyn_ty: TypeId, balloc: TypeId, probe: bool) bool {
        let dy = *self.type_at(dyn_ty);
        let iface = DefId { module: dy.module, node: self.ast_ref().dyn_decl_of(&dy) };
        let sy = *self.type_at(src);
        let sp = self.ast_ref().at_const(node).span;
        if sy.kind == TypeKind::TYPE_GENERIC {
            if probe {
                return false;
            }
            self.errors.emit_span(
                dc::CANNOT_ERASE_GENERIC_TYPE_PARAMETER_DYN,
                sp,
                format("cannot erase a generic type parameter to 'dyn'"),
            );
            return true;
        }
        let mut tmod: ModuleId = 0;
        let mut tdecl = NODE_NONE;
        if !self.aggregate_decl(src, &mut tmod, &mut tdecl) {
            if sy.kind == TypeKind::TYPE_BUILTIN && self.pkg().builtin_decl(sy.builtin()) != NODE_NONE {
                tmod = self.pkg().core_module;
                tdecl = self.pkg().builtin_decl(sy.builtin());
            } else {
                return false;
            }
        }
        let di = *self.ast_ref().instance(dy.as_data.inst);
        let mut conf = DefId { module: 0, node: NODE_NONE };
        if di.n != 0 {
            let r = self.tc_dyn_conf(src, tmod, tdecl, iface, &di, dyn_ty, sp, probe, &mut conf);
            if r != DYN_CONF_OK {
                return r == DYN_CONF_REPORTED;
            }
        } else if !self.type_satisfies(src, iface, 0) {
            return false;
        }
        let isrc = self.mod_src(iface.module);
        let items = self.mod_ast_ref(iface.module).ext(iface.node).interface_def.items;
        for i in 0..items.len {
            let mid = self.mod_ast_ref(iface.module).list(items)[i as usize];
            if self.tc_takes_self(DefId { module: iface.module, node: mid }) {
                let mn = self.mod_ast_ref(iface.module).at_const(self.mod_ast_ref(iface.module).ext_name(mid)).as_data.name.text;
                let nm = isrc.slice(mn.start as usize, mn.end as usize);
                let cm = self.tc_ext_method(conf, nm);
                if cm.node != NODE_NONE {
                    self.tc_mark_method_used(cm);
                    continue;
                }
                if self.find_method_cstr(tmod, tdecl, nm).node != NODE_NONE {
                    continue;
                }
                if self.has_gen_syntax {
                    let gi = self.tc_gen_ext_expand(src, sp, false);
                    if gi >= 0 {
                        let mut gfound = false;
                        let ngm = self.gen_ext_infos[gi as usize].methods.len();
                        for gk in 0..ngm {
                            if self.gen_ext_infos[gi as usize].methods.at(gk).name.as_str() == nm {
                                gfound = true;
                                break;
                            }
                        }
                        if gfound {
                            continue;
                        }
                    }
                }
                let mut emod: ModuleId = 0;
                if self.mod_ast_ref(iface.module).ext(mid).function.body != NODE_NONE && self.find_extend_as(
                    tmod,
                    tdecl,
                    iface,
                    &mut emod,
                ) != NODE_NONE {
                    continue;
                }
                if probe {
                    return false;
                }
                let tn = self.type_str(src);
                self.errors.emit_span(
                    dc::CANNOT_ERASE_DYN_METHOD_HAS_NO,
                    sp,
                    format("cannot erase '{}' to 'dyn': method '{}' has no emittable implementation", tn.as_str(), nm),
                );
                self.errors.note(format("implement the method in an 'extend .. as ..' block or give it a default body"));
                return true;
            }
        }
        if probe {
            return true;
        }
        let mut sclo = Tys8 {};
        let nsc = self.tc_dyn_supers(iface, di.args[0..di.n as usize], dy.qualifier, &mut sclo);
        let mut si: i32 = 1;
        while si < nsc {
            self.ast_mut().add_dyn_use_alloc(node, src, sclo[si as usize], balloc);
            si = si + 1;
        }
        self.ast_mut().add_dyn_use_alloc(node, src, dyn_ty, balloc);
        return true;
    }

    @cold
    pub(module) fn tc_cast_drop_fix(self: &mut Self, id: NodeId) {
        let csp = self.ast_ref().at_const(id).span;
        let esp = self.ast_ref().at_const(self.ast_ref().at_const(id).as_data.cast.expression).span;
        if esp.end >= csp.end || esp.start < csp.start {
            return;
        }
        let mut fs = esp.end;
        let mut j = esp.end;
        while j < csp.end && self.source[j as usize] != b'a' {
            if self.source[j as usize] == b')' {
                fs = j + 1;
            }
            j = j + 1;
        }
        self.errors.fix(fs, csp.end, 0);
    }

    @cold
    pub(module) fn tc_lint_redundant_coalesce(self: &mut Self, expected: TypeId, node: NodeId) {
        let mut nid = node;
        while self.ast_ref().at_const(nid).kind == NodeKind::NODE_UNARY && (self.ast_ref().at_const(nid).as_unary().op == TokenType::Move || self.ast_ref().at_const(
            nid,
        ).as_unary().op == TokenType::Unsafe) {
            nid = self.ast_ref().at_const(nid).as_data.unary.operand;
        }
        if self.ast_ref().at_const(nid).kind != NodeKind::NODE_CAST {
            return;
        }
        let opn = self.ast_ref().at_const(nid).as_data.cast.expression;
        if !self.ast_ref().valid(opn) {
            return;
        }
        let ot = self.ast_ref().type_of(opn);
        if ot == TYPE_ERROR {
            return;
        }
        if ot == expected {
            return;
        }
        if ot == TYPE_NONE {
            let on = self.ast_ref().at_const(opn);
            if on.kind != NodeKind::NODE_LITERAL || on.as_literal().token_type != TokenType::Null {
                return;
            }
        }
        if !self.compatible_in(expected, opn, true) {
            return;
        }
        let key = self.cur_module() as u64 << 32 | nid as u64;
        if self.reported.contains(&key) {
            return;
        }
        self.reported.insert(key);
        let f = if ot == TYPE_NONE {
            String::from_str("null")
        } else {
            self.type_str(ot)
        };
        let d = self.type_str(expected);
        let sp = self.ast_ref().at_const(nid).span;
        self.errors.warn_span(
            dc::UNNECESSARY_CAST_CONVERTS_IMPLICITLY_HERE,
            sp,
            format("unnecessary cast: '{}' converts to '{}' implicitly here", f.as_str(), d.as_str()),
        );
        self.tc_cast_drop_fix(nid);
    }

    pub(module) fn compatible(self: &mut Self, expected: TypeId, node: NodeId) bool {
        return self.compatible_in(expected, node, false);
    }

    pub(module) fn compatible_in(self: &mut Self, expected: TypeId, node: NodeId, probe: bool) bool {
        if !probe && self.dfr_holes.len() != 0 && node != NODE_NONE {
            let at = self.ast_ref().type_of(node);
            if (self.tc_dfr_holds(expected, 0) || self.tc_dfr_holds(at, 0)) && self.tc_dfr_unify(
                expected,
                at,
                self.tc_peek_lit_class(node),
                self.ast_ref().at_const(node).span,
                0,
            ) {
                return true;
            }
        }
        let o = self.lt_conv;
        self.lt_conv = node;
        let mut r = self.compatible_core(expected, node, probe) || self.tc_coerce_from(expected, node, probe);
        if r && expected != TYPE_NONE && self.ast_ref().type_of(node) == expected {
            let ey = *self.type_at(expected);
            let sig = if ey.kind == TypeKind::TYPE_DYN {
                self.tc_dyn_fn_sig(&ey)
            } else {
                expected
            };
            if sig != TYPE_NONE && self.type_at(sig).fn_sig() && self.tc_has_outer(self.type_at(sig)) {
                r = self.tc_lt_value_fits(sig, sig);
            }
        }
        if r && self.lt_pend.len() != 0 {
            let p = self.tc_pend_of(node);
            if p >= 0 && self.lt_pend.at(p as usize).owner != NODE_NONE {
                r = self.tc_pend_bind(node, p);
            }
        }
        self.lt_conv = o;
        return r;
    }

    pub(module) fn tc_unpat(self: &mut Self, id: NodeId, t: TypeId) TypeId {
        if t == TYPE_NONE || t == TYPE_ERROR || !self.type_at(t).has_pat() {
            return t;
        }
        let b = self.ast_mut().pat_base(t);
        self.ast_mut().set_type(id, b);
        return b;
    }

    fn tc_pat_compat(self: &mut Self, expected: TypeId, actual: TypeId, node: NodeId, probe: bool) bool {
        let ep = self.type_at(expected).pat();
        let ap = self.type_at(actual).pat();
        let eb = self.ast_mut().pat_base(expected);
        let ab = self.ast_mut().pat_base(actual);
        if ep != TYPE_NONE && ap != TYPE_NONE && eb == ab && self.tc_pat_within(ap, ep) {
            return true;
        }
        if ap != TYPE_NONE {
            self.ast_mut().set_type(node, ab);
        }
        let ok = self.compatible_core(eb, node, probe);
        if !ok || probe {
            self.ast_mut().set_type(node, actual);
        }
        if !ok || ep == TYPE_NONE {
            return ok;
        }
        let k = self.tc_pat_const(node, expected);
        if k == 2 {
            if !probe {
                self.errors.emit_span(
                    dc::PATTERN_TYPE_VALUE,
                    self.ast_ref().at_const(node).span,
                    format("this value does not match '{}'", self.type_str(expected).as_str()),
                );
            }
            return probe == false;
        }
        if !probe {
            self.ast_mut().set_type(node, expected);
            if k == 0 {
                self.ast_mut().set_coerce(node, expected, DefId { module: 0, node: NODE_NONE });
            }
        }
        return true;
    }

    pub(module) fn tc_checked_cast(self: &mut Self, id: NodeId) TypeId {
        let cd = self.ast_ref().at_const(id).as_cast();
        let dst = self.resolve_type(cd.ty);
        if dst == TYPE_ERROR || dst == TYPE_NONE {
            let _ = self.check_expr(cd.expression);
            return TYPE_ERROR;
        }
        if !self.type_at(dst).has_pat() {
            let _ = self.check_expr(cd.expression);
            self.errors.emit_span(
                dc::CHECKED_CAST_TARGET,
                self.ast_ref().at_const(cd.ty).span,
                format("'as?' converts into a pattern type, not '{}'", self.type_str(dst).as_str()),
            );
            return TYPE_ERROR;
        }
        let base = self.ast_mut().pat_base(dst);
        let _ = self.check_expr_w(cd.expression, base);
        if !self.compatible(base, cd.expression) {
            self.err_mismatch(cd.expression, base);
            return TYPE_ERROR;
        }
        if self.ph_option.node == NODE_NONE {
            return TYPE_ERROR;
        }
        let omid = self.ph_option.mid;
        let onode = self.ph_option.node;
        let a1 = [dst];
        return self.ast_mut().intern_instance(omid, onode, a1[0..1]);
    }

    fn tc_pat_within(self: &Self, inner: TypeId, outer: TypeId) bool {
        if inner == outer {
            return true;
        }
        let a = self.ast_ref();
        let (mut il, mut ih, mut ol, mut oh) = (i128::zero(), i128::zero(), i128::zero(), i128::zero());
        let (mut ihl, mut ihh, mut ohl, mut ohh) = (false, false, false, false);
        if !pat_range(a, inner, &mut il, &mut ih, &mut ihl, &mut ihh) || !pat_range(
            a,
            outer,
            &mut ol,
            &mut oh,
            &mut ohl,
            &mut ohh,
        ) {
            return false;
        }
        return (!ohl || ihl && ol <= il) && (!ohh || ihh && ih <= oh);
    }

    fn tc_pat_const(self: &mut Self, node: NodeId, t: TypeId) u8 {
        let y = *self.type_at(t);
        let p = *self.type_at(y.pat());
        let n = node;
        let nd = *self.ast_ref().at_const(n);
        if (p.qualifier & PK_VARIANT) != 0 {
            let mut vd = DefId { module: 0, node: NODE_NONE };
            if nd.kind == NodeKind::NODE_CALL {
                vd = self.ast_ref().resolution_def(nd.as_data.call.callee);
                let cn = *self.ast_ref().at_const(nd.as_data.call.callee);
                if cn.kind == NodeKind::NODE_MEMBER && cn.as_member().path {
                    vd = self.ast_ref().resolution_def(cn.as_data.member.member);
                }
            } else if nd.kind == NodeKind::NODE_IDENTIFIER {
                vd = self.ast_ref().resolution_def(n);
            } else if nd.kind == NodeKind::NODE_MEMBER && nd.as_member().path {
                vd = self.ast_ref().resolution_def(nd.as_data.member.member);
            } else if nd.kind == NodeKind::NODE_STRUCT_INITIALIZER {
                let stn = nd.as_data.struct_initializer.ty;
                vd = self.ast_ref().resolution_def(stn);
                if self.ast_ref().at_const(stn).kind == NodeKind::NODE_TYPE_PATH {
                    let tp = self.ast_ref().at_const(stn).as_data.type_path;
                    if tp.parts.len != 0 {
                        vd = self.ast_ref().resolution_def(self.ast_ref().list(tp.parts)[(tp.parts.len - 1) as usize]);
                    }
                }
            }
            if vd.node == NODE_NONE || self.mod_ast_ref(vd.module).at_const(vd.node).kind != NodeKind::NODE_VARIANT {
                return 0;
            }
            let mut ord: i64 = 0;
            let _ = self.pkg().variant_enum(vd, &mut ord);
            return pick(ord == self.ast_ref().type_at(p.as_data.arr.elem).as_data.value, 1u8, 2u8);
        }
        let lit = nd.kind == NodeKind::NODE_LITERAL || nd.kind == NodeKind::NODE_UNARY && nd.as_unary().op == TokenType::Minus && self.ast_ref().at_const(
            nd.as_data.unary.operand,
        ).kind == NodeKind::NODE_LITERAL;
        let mut named = false;
        if nd.kind == NodeKind::NODE_IDENTIFIER || nd.kind == NodeKind::NODE_MEMBER && nd.as_member().path {
            let d = self.ast_ref().resolution_def(
                pick(nd.kind == NodeKind::NODE_IDENTIFIER, n, nd.as_data.member.member),
            );
            named = d.node != NODE_NONE && self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_CONST;
        }
        if !lit && !named && !self.const_value || self.cir() == null {
            return 0;
        }
        let mut l = i128::zero();
        let mut h = i128::zero();
        let mut hl = false;
        let mut hh = false;
        if !pat_range(self.ast_ref(), y.pat(), &mut l, &mut h, &mut hl, &mut hh) {
            return 0;
        }
        self.ev_err = false;
        let lv = self.ev(self.cur_module(), n);
        if lv.kind != iri::IV_INT || self.ev_err {
            return 0;
        }
        let v = cval_exact(lv.i, y.builtin());
        return pick((!hl || l <= v) && (!hh || v <= h), 1u8, 2u8);
    }

    fn tc_coerce_from(self: &mut Self, expected: TypeId, node: NodeId, probe: bool) bool {
        if expected == TYPE_NONE || node == NODE_NONE || self.icx.coerce_depth > 2 {
            return false;
        }
        let want = self.strip(expected);
        let wk = self.type_at(want).kind;
        if wk != TypeKind::TYPE_STRUCT && wk != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let mut m: ModuleId = 0;
        let mut decl = NODE_NONE;
        if !self.aggregate_decl(want, &mut m, &mut decl) {
            return false;
        }
        let md = self.find_method_cstr(m, decl, "from");
        if md.node != NODE_NONE {
            let pt = self.tc_method_param(want, md, 0);
            if pt != TYPE_NONE && pt != want && self.is_int(pt) {
                self.icx.coerce_depth = self.icx.coerce_depth + 1;
                let fits = self.compatible_in(pt, node, true);
                self.icx.coerce_depth = self.icx.coerce_depth - 1;
                if fits {
                    if !probe {
                        self.icx.coerce_depth = self.icx.coerce_depth + 1;
                        let _ = self.compatible_in(pt, node, false);
                        self.icx.coerce_depth = self.icx.coerce_depth - 1;
                        self.ast_mut().set_coerce(node, want, md);
                    }
                    return true;
                }
            }
        }
        return self.tc_coerce_named(want, node, "widen", probe);
    }

    pub(module) fn tc_cast_conv(self: &mut Self, id: NodeId, expr: NodeId, src: TypeId, dst: TypeId) bool {
        let sk = self.type_at(src).kind;
        let dk = self.type_at(dst).kind;
        if sk != TypeKind::TYPE_INSTANCE && dk != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let value_kinds = (sk == TypeKind::TYPE_INSTANCE || sk == TypeKind::TYPE_STRUCT || sk == TypeKind::TYPE_BUILTIN) && (dk == TypeKind::TYPE_INSTANCE || dk == TypeKind::TYPE_STRUCT || dk == TypeKind::TYPE_BUILTIN);
        if !value_kinds {
            return false;
        }
        if dk == TypeKind::TYPE_INSTANCE {
            if self.tc_coerce_named(dst, expr, "cast_unsigned", false) || self.tc_coerce_named(
                dst,
                expr,
                "cast_signed",
                false,
            ) {
                return true;
            }
            if self.tc_coerce_from(dst, expr, false) {
                return true;
            }
            if sk == TypeKind::TYPE_BUILTIN && bt_is_float(self.type_at(src).builtin()) {
                let mut m: ModuleId = 0;
                let mut decl = NODE_NONE;
                if self.aggregate_decl(dst, &mut m, &mut decl) {
                    let md = self.find_method_cstr(m, decl, "from_f64");
                    if md.node != NODE_NONE {
                        self.ast_mut().set_coerce(expr, dst, md);
                        return true;
                    }
                }
            }
        }
        if sk == TypeKind::TYPE_INSTANCE && dk == TypeKind::TYPE_BUILTIN {
            let dst_int = self.is_int(dst);
            let dst_flt = bt_is_float(self.type_at(dst).builtin());
            let mut m: ModuleId = 0;
            let mut decl = NODE_NONE;
            if (dst_int || dst_flt) && self.aggregate_decl(src, &mut m, &mut decl) {
                let mut md = DefId { module: 0, node: NODE_NONE };
                if dst_int {
                    md = self.find_method_cstr(m, decl, "to_u64");
                    if md.node == NODE_NONE {
                        md = self.find_method_cstr(m, decl, "to_i64");
                    }
                    let bt = self.bt_of(dst);
                    if md.node != NODE_NONE && (bt == BuiltinType::BT_INT || bt == BuiltinType::BT_NAT) {
                        return true;
                    }
                } else {
                    if self.type_at(dst).builtin() == BuiltinType::BT_F32 {
                        md = self.find_method_cstr(m, decl, "to_f32");
                    }
                    if md.node == NODE_NONE {
                        md = self.find_method_cstr(m, decl, "to_f64");
                    }
                }
                if md.node != NODE_NONE {
                    let ret = self.tc_method_ret(src, md);
                    if ret != TYPE_NONE && self.type_at(ret).kind == TypeKind::TYPE_BUILTIN {
                        self.ast_mut().set_coerce(expr, ret, md);
                        return true;
                    }
                }
            }
        }
        let s = self.type_str(src);
        let d = self.type_str(dst);
        let sp = self.ast_ref().at_const(id).span;
        self.errors.emit_span(dc::INVALID_CAST, sp, format("invalid cast from '{}' to '{}'", s.as_str(), d.as_str()));
        return true;
    }

    const fn tc_const_arg_shrinks(self: &mut Self, want: TypeId, actual: TypeId) bool {
        let wy = *self.type_at(want);
        let ay = *self.type_at(actual);
        if wy.kind != TypeKind::TYPE_INSTANCE || ay.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let wi = *self.ast_ref().instance(wy.as_data.inst);
        let ai = *self.ast_ref().instance(ay.as_data.inst);
        if wi.decl != ai.decl || wi.module != ai.module || wi.n != 1 || ai.n != 1 {
            return false;
        }
        let wa = *self.type_at(wi.args[0]);
        let aa = *self.type_at(ai.args[0]);
        if wa.kind != TypeKind::TYPE_CONST || aa.kind != TypeKind::TYPE_CONST {
            return false;
        }
        return aa.cval() > wa.cval();
    }

    fn tc_coerce_named(self: &mut Self, want: TypeId, node: NodeId, lit: str, probe: bool) bool {
        let mut m: ModuleId = 0;
        let mut decl = NODE_NONE;
        if !self.aggregate_decl(want, &mut m, &mut decl) {
            return false;
        }
        let actual = self.strip(self.ast_ref().type_of(node));
        if actual == TYPE_NONE || actual == want || !self.type_at(actual).concrete {
            return false;
        }
        let mut cands = Cands {};
        let mut nc = self.find_method_all(m, decl, tok::Span::empty(), lit, &mut cands);
        if nc as usize > cands.len() {
            nc = cands.len() as i32;
        }
        for c in 0..nc {
            let md = cands[c as usize];
            let gens = self.mod_ast_ref(md.module).ext(md.node).function.generics;
            if gens.len == 0 || gens.len > 8 {
                continue;
            }
            let mut pt = self.tc_method_param(want, md, 0);
            if pt == TYPE_NONE {
                continue;
            }
            if self.type_at(pt).kind == TypeKind::TYPE_REFERENCE {
                pt = self.type_at(pt).as_data.elem;
            }
            let mark = self.icx.sv.probe_begin();
            let mut prm = Defs8 {};
            let mut bnd = Tys8 {};
            let mut np: i32 = 0;
            while np < gens.len as i32 && np < 8 {
                let pgid = self.mod_ast_ref(md.module).list(gens)[np as usize];
                prm[np as usize] = DefId { module: md.module, node: pgid };
                let is_c9 = self.mod_ast_ref(md.module).ext_gparam(pgid).is_const;
                let _ = self.icx.sv.map_param(DefId { module: md.module, node: pgid }, is_c9);
                np = np + 1;
            }
            self.tc_infer_ev(pt, actual, false);
            let mut all = true;
            for i in 0..np {
                bnd[i as usize] = self.icx.sv.s_resolve(mark.base + i as u32, it_conv_join);
                if bnd[i as usize] == TYPE_NONE {
                    all = false;
                }
            }
            self.icx.sv.probe_end(&mark);
            if !all || self.subst_type(pt, &prm[0], &bnd[0], np) != actual {
                continue;
            }
            if lit == "widen" && self.tc_const_arg_shrinks(want, actual) {
                continue;
            }
            if !probe {
                self.mark(want);
                self.tc_mark_method_used(md);
                self.ast_mut().set_coerce(node, want, md);
            }
            return true;
        }
        return false;
    }

    // Single implicit-conversion oracle shared by checking, overload probes, and redundant-cast lint.
    // When `probe` is true, paths that would emit diagnostics return false and no AST facts are written.
    fn compatible_core(self: &mut Self, expected: TypeId, node: NodeId, probe: bool) bool {
        let actual = self.ast_ref().type_of(node);
        if expected == TYPE_ERROR || actual == TYPE_ERROR {
            return true;
        }
        if actual == TYPE_NONE && expected != TYPE_NONE {
            // `null` is untyped (`TYPE_NONE`) and matches only raw pointers or function pointers, never references.
            let n = self.ast_ref().at_const(node);
            if n.kind == NodeKind::NODE_LITERAL && n.as_literal().token_type == TokenType::Null {
                let ek = self.type_at(expected).kind;
                return ek == TypeKind::TYPE_POINTER || ek == TypeKind::TYPE_FUNCTION;
            }
        }
        if expected == TYPE_NONE || expected == actual {
            if self.lint && expected != TYPE_NONE && !probe {
                self.tc_lint_redundant_coalesce(expected, node);
            }
            return true;
        }
        if actual == TYPE_NONE {
            // Treat untyped nodes as wildcards only for error recovery after an earlier diagnostic.
            return self.errors.errors.len() != 0;
        }
        if self.type_at(expected).has_pat() || self.type_at(actual).has_pat() {
            return self.tc_pat_compat(expected, actual, node, probe);
        }
        let ex = *self.type_at(expected);
        let ac = *self.type_at(actual);
        if ac.kind == TypeKind::TYPE_NEVER {
            return true;
        }
        if self.tc_const_expr_same(expected, actual) {
            return true;
        }
        // Coercing `&T` / `&mut T` to `*const T` / `*mut T` erases the borrow so pointer rules apply transitively.
        let mut acp = ac;
        if ac.kind == TypeKind::TYPE_REFERENCE && ex.kind == TypeKind::TYPE_POINTER {
            acp.kind = TYPE_POINTER;
            if acp.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                acp.qualifier = TypeQualifier::TYPE_QUAL_CONST as u8;
            }
        }
        if ex.kind == TypeKind::TYPE_REFERENCE && ac.kind == TypeKind::TYPE_REFERENCE && ex.as_data.elem == ac.as_data.elem && ex.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && ac.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
            return true;
        }
        if ex.kind == TypeKind::TYPE_POINTER && acp.kind == TypeKind::TYPE_POINTER && (ex.as_data.elem == acp.as_data.elem || ex.as_data.elem == Ast::builtin(
            BuiltinType::BT_VOID,
        )) && (ex.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8 || acp.qualifier != TypeQualifier::TYPE_QUAL_CONST as u8) {
            return true;
        }
        if ex.kind == TypeKind::TYPE_FUNCTION && ac.kind == TypeKind::TYPE_FUNCTION {
            if self.fn_compatible(expected, actual) {
                return true;
            }
            return !probe && self.tc_coerce_generic_fn(expected, node);
        }
        if ex.kind == TypeKind::TYPE_ARRAY && ac.kind == TypeKind::TYPE_ARRAY {
            let an = *self.ast_ref().at_const(node);
            let lit = an.kind == NodeKind::NODE_ARRAY_LITERAL && !an.as_array_literal().repeat;
            let same_len = ex.arr_sym() == ac.arr_sym() && (ex.as_data.arr.len == ac.as_data.arr.len || ex.arr_sym() && self.tc_const_expr_same(
                ex.as_data.arr.len,
                ac.as_data.arr.len,
            ));
            if !same_len && lit && !ex.arr_sym() && !ac.arr_sym() {
                let mut sparse = false;
                let ext = self.tc_array_lit_extent(node, &mut sparse);
                let bad = ext > ex.as_data.arr.len as i64 || !sparse && ext < ex.as_data.arr.len as i64;
                if bad && probe {
                    return false;
                }
                if bad {
                    self.errors.emit_span(
                        dc::ARRAY_LITERAL_HAS_ELEMENTS_BUT_EXPECTED,
                        an.span,
                        format(
                            "array literal has {} elements but the expected type has length {}",
                            ext,
                            ex.as_data.arr.len,
                        ),
                    );
                    return true;
                }
                if !probe {
                    let wide = self.ast_mut().intern_type(
                        Ty {
                            kind: TYPE_ARRAY,
                            as_data: TyAs { arr: TyArr { elem: ac.as_data.arr.elem, len: ex.as_data.arr.len } },
                        },
                    );
                    self.ast_mut().set_type(node, wide);
                }
            } else if !same_len {
                return false;
            }
            if ex.as_data.arr.elem == ac.as_data.arr.elem {
                return true;
            }
            let ee = self.type_at(ex.as_data.arr.elem).kind;
            let ae = self.type_at(ac.as_data.arr.elem).kind;
            return ee == TypeKind::TYPE_FUNCTION && ae == TypeKind::TYPE_FUNCTION && self.fn_compatible(
                ex.as_data.arr.elem,
                ac.as_data.arr.elem,
            );
        }
        if ex.kind == TypeKind::TYPE_SIMD && ac.kind == TypeKind::TYPE_ARRAY && self.ast_ref().at_const(node).kind == NodeKind::NODE_ARRAY_LITERAL {
            let n = self.ast_ref().lanes(&ex) as i64;
            let fits = ex.as_data.arr.elem == ac.as_data.arr.elem && self.tc_arr_lanes(&ac, &ex);
            if !fits && !probe && ex.as_data.arr.elem == ac.as_data.arr.elem && !ac.arr_sym() && n != 0 {
                let sp = self.ast_ref().at_const(node).span;
                self.errors.emit_span(
                    dc::ARRAY_LITERAL_HAS_ELEMENTS_BUT_VECTOR,
                    sp,
                    format("array literal has {} elements but the vector has {} lanes", ac.as_data.arr.len, n),
                );
                return true;
            }
            if fits && !probe {
                self.ast_mut().set_type(node, expected);
            }
            return fits;
        }
        {
            let mut ae: TypeId = TYPE_NONE;
            let mut ee: TypeId = TYPE_NONE;
            if self.slice_kind(actual, &mut ae) == 2 && self.slice_kind(expected, &mut ee) == 1 && ae == ee {
                if !probe {
                    self.ast_mut().set_coerce(node, expected, DefId { module: 0, node: NODE_NONE });
                }
                return true;
            }
            let pn = self.ast_ref().peel(node, false);
            let pd = *self.ast_ref().at_const(pn);
            let mut se: TypeId = TYPE_NONE;
            let mut me: TypeId = TYPE_NONE;
            if pd.kind == NodeKind::NODE_INDEX && self.ast_ref().at_const(pd.as_data.index.index).kind == NodeKind::NODE_RANGE && self.slice_kind(
                actual,
                &mut se,
            ) == 1 && self.slice_kind(expected, &mut me) == 2 && se == me {
                if probe || self.is_assignable(pn) {
                    return true;
                }
                self.ast_mut().set_type(pn, actual);
            }
            if self.has_gen_syntax {
                if pd.kind == NodeKind::NODE_MEMBER && self.ast_ref().soa_col_proj_idx(pn) >= 0 && self.slice_kind(
                    actual,
                    &mut se,
                ) == 1 && self.slice_kind(expected, &mut me) == 2 && se == me {
                    if probe || self.is_assignable(pn) {
                        return true;
                    }
                    self.ast_mut().set_type(pn, actual);
                }
                let mut sw_unused = TYPE_NONE;
                if pd.kind == NodeKind::NODE_INDEX && self.ast_ref().at_const(pd.as_data.index.index).kind == NodeKind::NODE_RANGE && self.tc_soa_of(
                    actual,
                    &mut se,
                    &mut sw_unused,
                ) == loader::SOA_SLICE && self.tc_soa_of(expected, &mut me, &mut sw_unused) == loader::SOA_SLICE_MUT && se == me {
                    if probe || self.is_assignable(pn) {
                        return true;
                    }
                    self.ast_mut().set_type(pn, actual);
                }
            }
        }
        if ac.kind == TypeKind::TYPE_ARRAY {
            let mut selem: TypeId = TYPE_NONE;
            let sk = self.slice_kind(expected, &mut selem);
            if sk != 0 && selem == ac.as_data.arr.elem && (sk == 1 || self.is_assignable(node)) {
                if !probe && self.ast_ref().at_const(node).kind == NodeKind::NODE_CALL {
                    self.ast_mut().set_coerce(node, expected, DefId { module: 0, node: NODE_NONE });
                } else if !probe {
                    self.ast_mut().set_type(node, expected);
                }
                return true;
            }
        }
        if ex.kind == TypeKind::TYPE_REFERENCE && ac.kind == TypeKind::TYPE_REFERENCE && ex.as_data.elem != ac.as_data.elem && (ex.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 || ac.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8) {
            let mut dm = DefId { module: 0, node: NODE_NONE };
            let dt = self.tc_deref_step(ac.as_data.elem, &mut dm, ex.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8);
            if dt == ex.as_data.elem && dt != TYPE_NONE {
                if !probe {
                    self.tc_record_deref(node, ac.as_data.elem, dm, dt);
                    self.ast_mut().set_type(node, expected);
                }
                return true;
            }
        }
        if ex.kind == TypeKind::TYPE_DYN {
            let exsig = self.tc_dyn_fn_sig(&ex);
            let sp = self.ast_ref().at_const(node).span;
            if ac.kind == TypeKind::TYPE_DYN {
                let qual_ok = ex.qualifier == ac.qualifier || ex.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8 && ac.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
                if self.tc_dyn_same(&ex, &ac) {
                    return qual_ok;
                }
                if qual_ok && exsig == TYPE_NONE && self.mod_ast_ref(ac.module).at_const(
                    self.ast_ref().dyn_decl_of(&ac),
                ).kind == NodeKind::NODE_INTERFACE {
                    let adi = *self.ast_ref().instance(ac.as_data.inst);
                    let mut uclo = Tys8 {};
                    let nu = self.tc_dyn_supers(
                        DefId { module: ac.module, node: self.ast_ref().dyn_decl_of(&ac) },
                        adi.args[0..adi.n as usize],
                        TypeQualifier::TYPE_QUAL_NONE as u8,
                        &mut uclo,
                    );
                    let mut ui: i32 = 1;
                    while ui < nu {
                        let uy = *self.type_at(uclo[ui as usize]);
                        if self.tc_dyn_same(&ex, &uy) {
                            if !probe {
                                self.ast_mut().add_dyn_use(node, actual, expected);
                            }
                            return true;
                        }
                        ui = ui + 1;
                    }
                }
                return false;
            }
            if ex.qualifier != TypeQualifier::TYPE_QUAL_NONE as u8 && ac.kind == TypeKind::TYPE_REFERENCE {
                let rel = *self.type_at(ac.as_data.elem);
                if rel.kind == TypeKind::TYPE_DYN {
                    if rel.qualifier != TypeQualifier::TYPE_QUAL_NONE as u8 || !self.tc_dyn_same(&ex, &rel) {
                        return false;
                    }
                    if !probe {
                        self.ast_mut().add_dyn_use(node, TYPE_NONE, expected);
                    }
                    return true;
                }
                if exsig != TYPE_NONE {
                    if rel.fn_sig() {
                        if probe {
                            return false;
                        }
                        self.errors.emit_span(
                            dc::RUNTIME_FN_POINTER_CANNOT_ERASE_DYN,
                            sp,
                            format("a runtime 'fn(..)' pointer cannot erase to 'dyn fn'; wrap it in a closure"),
                        );
                        return true;
                    }
                    if rel.kind != TypeKind::TYPE_FUNCTION || !self.dynfn_sig_ok(exsig, ac.as_data.elem) {
                        return false;
                    }
                    if ex.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 && self.tc_closure_writes_env(ac.as_data.elem) {
                        if probe {
                            return false;
                        }
                        self.errors.emit_span(
                            dc::CLOSURE_WRITES_CAPTURED_VALUES_CANNOT_VIEWED,
                            sp,
                            format(
                                "a closure that writes its captured values cannot be viewed as '&dyn fn': a shared view cannot write them",
                            ),
                        );
                        return true;
                    }
                    if !probe {
                        self.ast_mut().add_dyn_use(node, ac.as_data.elem, expected);
                    }
                    return true;
                }
                if ex.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && ac.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                    return false;
                }
                return self.dyn_coerce_alloc(node, ac.as_data.elem, expected, TYPE_NONE, probe);
            }
            if ex.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8 && ac.kind == TypeKind::TYPE_INSTANCE {
                let mut inner: TypeId = TYPE_NONE;
                let mut galloc = false;
                if self.tc_box_of(&ac, &mut inner, &mut galloc) && (exsig == TYPE_NONE || self.type_at(inner).kind == TypeKind::TYPE_FUNCTION) {
                    let it2 = *self.ast_ref().instance(ac.as_data.inst);
                    let mut balloc = TYPE_NONE;
                    if !galloc && it2.n >= 2 {
                        balloc = it2.args[1];
                        let dh = self.pkg().prelude_lookup("Default", true);
                        let ddef = DefId { module: dh.mid, node: dh.node };
                        if !self.type_satisfies(balloc, ddef, 0) {
                            if probe {
                                return false;
                            }
                            self.errors.emit_span(
                                dc::BOX_ALLOCATOR_MUST_IMPLEMENT_DEFAULT_ERASED,
                                sp,
                                format(
                                    "the Box allocator must implement 'Default' to be erased to 'Box<dyn I>' (its state is not carried)",
                                ),
                            );
                            return true;
                        }
                    }
                    if exsig == TYPE_NONE {
                        return self.dyn_coerce_alloc(node, inner, expected, balloc, probe);
                    }
                    if self.type_at(inner).fn_sig() || !self.dynfn_sig_ok(exsig, inner) {
                        return false;
                    }
                    if !probe {
                        self.ast_mut().add_dyn_use_alloc(node, inner, expected, balloc);
                    }
                    return true;
                }
            }
            if exsig != TYPE_NONE && ac.kind == TypeKind::TYPE_FUNCTION {
                if ac.fn_sig() {
                    if probe {
                        return false;
                    }
                    self.errors.emit_span(
                        dc::RUNTIME_FN_POINTER_CANNOT_ERASE_DYN,
                        sp,
                        format("a runtime 'fn(..)' pointer cannot erase to 'dyn fn'; wrap it in a closure"),
                    );
                    return true;
                }
                if !self.dynfn_sig_ok(exsig, actual) {
                    return false;
                }
                if ex.qualifier != TypeQualifier::TYPE_QUAL_NONE as u8 && self.fn_is_capturing(actual) {
                    if probe {
                        return false;
                    }
                    self.errors.emit_span(
                        dc::CAPTURING_CLOSURE_MUST_BORROWED_VIEW_DYN,
                        sp,
                        format("a capturing closure must be borrowed to view it as '&dyn fn': write '&f'"),
                    );
                    return true;
                }
                if !probe {
                    self.ast_mut().add_dyn_use(node, actual, expected);
                }
                return true;
            }
            return false;
        }
        if ex.kind == TypeKind::TYPE_BUILTIN && ac.kind == TypeKind::TYPE_BUILTIN && !self.tc_lit_is_leaf(node) {
            let lk = self.tc_lit_kind(node);
            if lk == 1 && bt_is_int(ex.builtin()) {
                if probe {
                    return self.tc_lit_set_int(node, expected, false, true, false);
                }
                let _ = self.tc_lit_set_int(node, expected, true, false, false);
                return true;
            }
            if lk == 2 && bt_is_float(ex.builtin()) {
                if !probe {
                    self.tc_lit_set_flt(node, expected);
                    let _ = self.tc_lit_frange(node, expected, true);
                }
                return true;
            }
        }
        if ex.kind == TypeKind::TYPE_BUILTIN && ac.kind == TypeKind::TYPE_BUILTIN && bt_widens(
            ac.builtin(),
            ex.builtin(),
        ) && !self.tc_float_lit_unpinned(node) {
            return true;
        }
        let mut rdepth: u32 = 0;
        if (ex.kind == TypeKind::TYPE_REFERENCE || ex.kind == TypeKind::TYPE_POINTER) && ac.kind == TypeKind::TYPE_REFERENCE && (ex.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 || ac.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8) && self.tc_ref_lit(
            node,
            &mut rdepth,
        ) != NODE_NONE {
            let opnd = self.ast_ref().at_const(node).as_data.unary.operand;
            if !self.compatible_core(ex.as_data.elem, opnd, probe) {
                return false;
            }
            if !probe {
                let lk = self.tc_lit_kind(opnd);
                if lk != 0 && self.ast_ref().type_of(opnd) != ex.as_data.elem {
                    let _ = self.lit_adopt(opnd, lk, ex.as_data.elem);
                }
                let opnd_ty = self.ast_ref().type_of(opnd);
                let ref_ty = self.ast_mut().intern_type(
                    Ty { kind: TYPE_REFERENCE, qualifier: ac.qualifier, as_data: TyAs { elem: opnd_ty } },
                );
                self.ast_mut().set_type(node, ref_ty);
            }
            return true;
        }
        let mut vid = node;
        let v0 = self.ast_ref().at_const(node);
        if v0.kind == NodeKind::NODE_UNARY && v0.as_unary().op == TokenType::Minus {
            vid = v0.as_data.unary.operand;
        }
        let v = self.ast_ref().at_const(vid);
        if v.kind != NodeKind::NODE_LITERAL {
            return false;
        }
        let et = *self.type_at(expected);
        let tt = v.as_literal().token_type;
        if tt == TokenType::IntegerLiteral {
            if self.tc_literal_pinned(vid) {
                return false;
            }
            if et.kind != TypeKind::TYPE_BUILTIN || !(bt_is_int(et.builtin()) || bt_is_complex(et.builtin())) {
                return false;
            }
            if bt_is_int(et.builtin()) {
                let mut mag: u64 = 0;
                let neg = vid != node;
                if neg && bt_is_uint(et.builtin()) {
                    if probe {
                        return false;
                    }
                    self.err_neg_unsigned(node, expected);
                    return true;
                }
                let got = self.lit_mag(vid, &mut mag);
                if got && !tc_lit_in_range(et.builtin(), mag, neg, self.tc_ptr32()) {
                    if probe {
                        return false;
                    }
                    self.err_lit_range(node, expected);
                    return true;
                }
                if !neg && !probe {
                    self.ast_mut().set_type(node, expected);
                }
            }
            return true;
        }
        if tt == TokenType::CharacterLiteral {
            return et.kind == TypeKind::TYPE_BUILTIN && bt_is_int(et.builtin());
        }
        if tt == TokenType::FloatLiteral {
            if self.tc_literal_pinned(vid) {
                return false;
            }
            let okf = et.kind == TypeKind::TYPE_BUILTIN && (bt_is_float(et.builtin()) || bt_is_complex(et.builtin()));
            let mut fv: f64 = 0.0;
            if okf && (et.builtin() == BuiltinType::BT_F32 || et.builtin() == BuiltinType::BT_C32) && self.tc_flit_value(
                vid,
                &mut fv,
            ) && past_f32(fv) {
                if probe {
                    return false;
                }
                let tn = self.type_str(expected);
                let sp = self.ast_ref().at_const(node).span;
                self.errors.emit_span(
                    dc::FLOAT_LITERAL_OUT_RANGE,
                    sp,
                    format("float literal is out of range for '{}'", tn.as_str()),
                );
                return true;
            }
            if okf && !probe && !bt_is_complex(et.builtin()) {
                self.ast_mut().set_type(node, expected);
                self.ast_mut().set_type(vid, expected);
            }
            return okf;
        }
        if tt == TokenType::StringLiteral || tt == TokenType::MatchertextLiteral {
            if et.kind != TypeKind::TYPE_POINTER || et.qualifier != TypeQualifier::TYPE_QUAL_CONST as u8 {
                return false;
            }
            let pe = self.type_at(et.as_data.elem);
            if pe.kind != TypeKind::TYPE_BUILTIN || pe.builtin() != BuiltinType::BT_CHAR && pe.builtin() != BuiltinType::BT_U8 {
                return false;
            }
            if !probe {
                self.ast_mut().set_type(node, expected);
            }
            return true;
        }
        if tt == TokenType::Null {
            return et.kind == TypeKind::TYPE_POINTER;
        }
        return false;
    }

    pub(module) fn return_list_is_explicit_void(self: &mut Self, rets: NodeList) bool {
        if rets.len != 1 {
            return false;
        }
        let r0 = self.ast_ref().list(rets)[0];
        let tn = self.ast_ref().slot_type_node(r0);
        return self.is_void_type(self.resolve_type(tn));
    }

    pub(module) fn range_type(self: &mut Self, id: NodeId, start: TypeId, end: TypeId) TypeId {
        let n = self.ast_ref().at_const(id).as_pattern_range();
        let has_start = n.start != NODE_NONE;
        let has_end = n.end != NODE_NONE;
        if start == TYPE_ERROR || end == TYPE_ERROR {
            return TYPE_ERROR;
        }
        let start_ok = !has_start || start == TYPE_NONE || self.is_int(start);
        let end_ok = !has_end || end == TYPE_NONE || self.is_int(end);
        let sp = self.ast_ref().at_const(id).span;
        if !start_ok || !end_ok {
            self.errors.emit_span(dc::RANGE_BOUNDS_MUST_INTEGERS, sp, format("range bounds must be integers"));
            return TYPE_NONE;
        }
        if !has_start {
            return end;
        }
        if !has_end {
            return start;
        }
        if start == TYPE_NONE {
            return end;
        }
        if end == TYPE_NONE || start == end {
            return start;
        }
        if self.tc_peek_lit_class(n.start) == 1 && self.compatible(end, n.start) {
            return end;
        }
        if self.tc_peek_lit_class(n.end) == 1 && self.compatible(start, n.end) {
            return start;
        }
        self.err_mismatch(n.end, start);
        return TYPE_NONE;
    }

    pub(module) fn tc_static_mut_use(self: &mut Self, id: NodeId, d: DefId) {
        if d.node == NODE_NONE {
            return;
        }
        let dn = self.mod_ast_ref(d.module).at_const(d.node);
        if dn.kind != NodeKind::NODE_CONST || !dn.as_const_def().is_static_mut {
            return;
        }
        if self.tc_needs_unsafe() {
            self.err_unsafe(self.ast_ref().at_const(id).span, "accessing a 'static mut'");
        }
        if self.ct_item != NODE_NONE && self.ct_cd == self.icx.closure_depth && self.mod_ast_ref(d.module).attr_of(
            d.node,
            AttrKind::ATTR_THREAD_LOCAL,
        ) != null {
            self.errors.emit_span(
                dc::THREAD_LOCAL_HAS_ONE_OBJECT_PER,
                self.ast_ref().at_const(id).span,
                format("a thread-local has one object per thread: a constant or 'static mut' initializer cannot use it"),
            );
        }
    }
    pub(module) fn tc_fn_value_use(self: &mut Self, id: NodeId, d: DefId) {
        if d.node == NODE_NONE || self.tc_is_callee(id) {
            return;
        }
        let f = self.mod_ast_ref(d.module).at_const(d.node);
        if f.kind != NodeKind::NODE_FUNCTION {
            return;
        }
        if self.mod_ast_ref(d.module).ext(d.node).function.needs_features() {
            self.tc_feature_use(self.ast_ref().at_const(id).span, d);
        }
        let ext = self.mod_ast_ref(d.module).ext(d.node).function.is_extern() && !self.tc_unsafe_claim(
            d.module,
            d.node,
            UNSAFE_SAFE,
        );
        if (ext || self.mod_ast_ref(d.module).ext(d.node).function.is_unsafe()) && self.tc_needs_unsafe() {
            self.err_unsafe(
                self.ast_ref().at_const(id).span,
                if ext {
                    "naming an extern \"C\" function as a value"
                } else {
                    "naming an unsafe function as a value"
                },
            );
        }
    }
    pub(module) fn tc_feature_bound_args(self: &mut Self, fmod: ModuleId, args: NodeList, params: NodeList, skip: u32) {
        for i in 0..args.len {
            if i + skip >= params.len {
                return;
            }
            let ai = self.ast_ref().list(args)[i as usize];
            let at = self.ast_ref().type_of(ai);
            if at == TYPE_NONE {
                continue;
            }
            let y = *self.type_at(at);
            if y.kind != TypeKind::TYPE_FUNCTION || y.fn_sig() || self.mod_ast_ref(y.module).at_const(y.as_data.decl).kind != NodeKind::NODE_FUNCTION || !self.mod_ast_ref(
                y.module,
            ).ext(y.as_data.decl).function.needs_features() {
                continue;
            }
            let pt = self.decl_type_in(fmod, self.mod_ast_ref(fmod).list(params)[(i + skip) as usize]);
            if pt != TYPE_NONE && self.type_at(pt).kind == TypeKind::TYPE_GENERIC && self.generic_fn_bound(
                self.type_at(pt).module,
                self.type_at(pt).as_data.decl,
            ) != NODE_NONE {
                let sp = self.ast_ref().at_const(ai).span;
                self.errors.emit_span(
                    dc::NEEDS_CPU_FEATURES_NO_VALUE_CLOSURE,
                    sp,
                    format(
                        "`{}` needs CPU features: it is no value of a closure bound (`F: fn(..)`); pass a function pointer `fn(..)` instead",
                        diag::span_str(self.source, sp.start, sp.end),
                    ),
                );
            }
        }
    }

    pub(module) fn tc_feature_use(self: &mut Self, sp: tok::Span, callee: DefId) {
        let caller = pick(self.icx.closure_depth == 0, self.icx.current_fn, NODE_NONE);
        let mk = self.icx.unsafe_at;
        let iu = self.icx.unsafe_depth != 0;
        self.ast_mut().feature_calls.push(
            FeatureCall { span: sp, callee: callee, caller: caller, marker: mk, in_unsafe: iu },
        );
        self.icx.unsafe_feat += (self.icx.unsafe_at != 0) as u32;
    }

    // Determine whether expression `node_in` denotes a mutable assignable place (local `let mut`,
    // `static mut`, `*mut`/`&mut` deref, writable field, or `IndexMut`/SoA element place).
    // Respects `pub(read)` cross-module write restrictions and closure capture mutability.
    pub(module) fn is_assignable(self: &mut Self, node_in: NodeId) bool {
        let node = self.ast_ref().peel(node_in, false);
        let nk = self.ast_ref().at_const(node).kind;
        if nk == NodeKind::NODE_IDENTIFIER {
            let dd = self.ast_ref().resolution_def(node);
            if dd.node != NODE_NONE && dd.module != self.cur_module() {
                let fdn = self.mod_ast_ref(dd.module).at_const(dd.node);
                return fdn.kind == NodeKind::NODE_CONST && fdn.as_const_def().is_static_mut;
            }
            let d = self.ast_ref().resolution(node);
            if d == NODE_NONE {
                return false;
            }
            let dn = self.ast_ref().at_const(d);
            if dn.kind == NodeKind::NODE_CONST {
                return dn.as_const_def().is_static_mut;
            }
            if dn.kind == NodeKind::NODE_LET {
                if dn.as_let().is_mutable {
                    self.tc_mark_mut_used(d);
                    return true;
                }
                return dn.as_data.let_stmt.value == NODE_NONE;
            }
            if dn.kind == NodeKind::NODE_PARAMETER {
                if dn.as_parameter().is_mutable {
                    self.tc_mark_mut_used(d);
                    return true;
                }
                return false;
            }
            if dn.kind == NodeKind::NODE_PATTERN_NAME {
                if self.ast_ref().at_const(dn.as_data.pattern.name).as_name().is_mutable {
                    self.tc_mark_mut_used(d);
                    return true;
                }
                return false;
            }
            if dn.kind == NodeKind::NODE_IDENTIFIER {
                if dn.as_name().is_mutable {
                    self.tc_mark_mut_used(d);
                    return true;
                }
                let letn = self.ast_ref().resolution(d);
                if letn != NODE_NONE && self.ast_ref().at_const(letn).kind == NodeKind::NODE_LET && self.ast_ref().at_const(
                    letn,
                ).as_let().is_mutable {
                    self.tc_mark_mut_used(letn);
                    return true;
                }
                return false;
            }
            if dn.kind == NodeKind::NODE_FOR {
                if self.has_gen_syntax {
                    let fi = self.ast_ref().soa_for_idx(d);
                    if fi >= 0 {
                        return self.ast_ref().soa_fors[fi as usize].is_mut;
                    }
                }
                return false;
            }
            return false;
        }
        if nk == NodeKind::NODE_UNARY {
            if self.ast_ref().at_const(node).as_unary().op != TokenType::Star {
                return false;
            }
            let opnd = self.ast_ref().at_const(node).as_data.unary.operand;
            let ot = self.type_at(self.ast_ref().type_of(opnd));
            if ot.kind == TypeKind::TYPE_POINTER || ot.kind == TypeKind::TYPE_REFERENCE {
                return ot.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
            }
            return self.ast_mut().deref_use_mut(node) != null && self.tc_deref_hops_mut(node) == TYPE_NONE && self.is_assignable(
                opnd,
            );
        }
        if nk == NodeKind::NODE_INDEX || nk == NodeKind::NODE_MEMBER {
            if nk == NodeKind::NODE_MEMBER && self.ast_ref().at_const(node).as_member().path {
                return self.tc_path_static_mut(node);
            }
            if nk == NodeKind::NODE_MEMBER {
                let fdef = self.ast_ref().resolution_def(self.ast_ref().at_const(node).as_data.member.member);
                if fdef.node != NODE_NONE && fdef.module != self.cur_module() {
                    let fn2 = self.mod_ast_ref(fdef.module).at_const(fdef.node);
                    if fn2.kind == NodeKind::NODE_FIELD && fn2.as_data.field.vis == VIS_PUB_READ {
                        return false;
                    }
                }
            }
            if nk == NodeKind::NODE_MEMBER && self.tc_deref_hops_mut(
                self.ast_ref().at_const(node).as_data.member.member,
            ) != TYPE_NONE {
                return false;
            }
            let obj = pick(
                nk == NodeKind::NODE_INDEX,
                self.ast_ref().at_const(node).as_data.index.object,
                self.ast_ref().at_const(node).as_data.member.object,
            );
            let mut oty = self.ast_ref().type_of(obj);
            if nk == NodeKind::NODE_MEMBER && oty != TYPE_NONE && self.type_at(oty).kind == TypeKind::TYPE_FIELD_PROJECTION {
                if span_is(self.source, self.name_span(self.ast_ref().at_const(node).as_data.member.member), "other") {
                    return false;
                }
                return self.type_at(oty).qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
            }
            let mut via_ref = false;
            let mut ref_mut = false;
            if nk == NodeKind::NODE_MEMBER && self.has_gen_syntax {
                let ci = self.ast_ref().soa_col_proj_idx(node);
                if ci >= 0 {
                    let mut y = *self.type_at(oty);
                    while y.kind == TypeKind::TYPE_REFERENCE {
                        via_ref = true;
                        ref_mut = y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
                        oty = y.as_data.elem;
                        y = *self.type_at(oty);
                    }
                    let mut sk = self.ast_ref().soa_col_projs[ci as usize].kind;
                    if sk == loader::SOA_SLICE {
                        let obp = self.ast_ref().peel(obj, false);
                        if self.ast_ref().at_const(obp).kind == NodeKind::NODE_INDEX && self.ast_ref().at_const(
                            self.ast_ref().at_const(obp).as_data.index.index,
                        ).kind == NodeKind::NODE_RANGE && self.is_assignable(obp) {
                            self.ast_mut().soa_col_projs.index_mut(ci as usize).kind = loader::SOA_SLICE_MUT;
                            sk = loader::SOA_SLICE_MUT;
                        } else {
                            return false;
                        }
                    }
                    let ok = if sk == loader::SOA_SLICE_MUT {
                        true
                    } else if via_ref {
                        ref_mut
                    } else {
                        self.is_assignable(obj)
                    };
                    if ok {
                        let fty = self.ast_ref().soa_col_projs[ci as usize].field_ty;
                        self.ast_mut().soa_col_projs.index_mut(ci as usize).is_mut = true;
                        let mt = self.prelude_slice_type(fty, true);
                        self.ast_mut().set_type(node, mt);
                        return true;
                    }
                    return false;
                }
            }
            if nk == NodeKind::NODE_INDEX {
                let mut y = *self.type_at(oty);
                while y.kind == TypeKind::TYPE_REFERENCE {
                    via_ref = true;
                    ref_mut = y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
                    oty = y.as_data.elem;
                    y = *self.type_at(oty);
                }
                if self.has_gen_syntax {
                    let obp = self.ast_ref().peel(obj, false);
                    if self.ast_ref().soa_col_proj_idx(obp) >= 0 && self.slice_kind(oty, null) == 1 {
                        if !self.is_assignable(obp) {
                            return false;
                        }
                        oty = self.ast_ref().type_of(obp);
                    }
                    let ei = self.ast_ref().soa_elem_idx(node);
                    if ei >= 0 {
                        let mut sk = self.ast_ref().soa_elems[ei as usize].kind;
                        if sk == loader::SOA_SLICE {
                            if self.ast_ref().at_const(obp).kind == NodeKind::NODE_INDEX && self.ast_ref().at_const(
                                self.ast_ref().at_const(obp).as_data.index.index,
                            ).kind == NodeKind::NODE_RANGE && self.is_assignable(obp) {
                                self.ast_mut().soa_elems.index_mut(ei as usize).kind = loader::SOA_SLICE_MUT;
                                self.ast_mut().soa_elems.index_mut(ei as usize).recv_ty = self.ast_ref().type_of(obp);
                                sk = loader::SOA_SLICE_MUT;
                            } else {
                                return false;
                            }
                        }
                        let ok = if sk == loader::SOA_SLICE_MUT {
                            true
                        } else if via_ref {
                            ref_mut
                        } else {
                            self.is_assignable(obj)
                        };
                        if ok {
                            self.ast_mut().soa_elems.index_mut(ei as usize).is_mut = true;
                            return true;
                        }
                        return false;
                    }
                }
            }
            let mut soa_e_u = TYPE_NONE;
            let mut soa_w_u = TYPE_NONE;
            if nk == NodeKind::NODE_INDEX && (self.slice_kind(oty, null) == 2 || self.has_gen_syntax && self.tc_soa_of(
                oty,
                &mut soa_e_u,
                &mut soa_w_u,
            ) == loader::SOA_SLICE_MUT) {
                via_ref = true;
                ref_mut = true;
            }
            if nk == NodeKind::NODE_INDEX && self.type_at(oty).kind == TypeKind::TYPE_ARRAY && self.ast_ref().at_const(
                self.ast_ref().at_const(node).as_data.index.index,
            ).kind == NodeKind::NODE_RANGE {
                let vt = self.prelude_slice_type(self.type_at(oty).as_data.arr.elem, true);
                self.ast_mut().set_type(node, vt);
            }
            let ot = *self.type_at(oty);
            if nk == NodeKind::NODE_INDEX && ot.kind == TypeKind::TYPE_GENERIC {
                let mut r = TYPE_NONE;
                let ix = self.ast_ref().at_const(node).as_data.index.index;
                if !self.tc_param_bound_provides(ot.module, ot.as_data.decl, "index_mut") {
                    return false;
                }
                let prev = switch self.ast_ref().op_method.get(&node) {
                    Some(v) => *v,
                    None => 0u64,
                };
                let pm = (prev >> 32) as ModuleId;
                let pn = (prev & 0xFFFFFFFFu64) as NodeId;
                let done = prev != 0 && span_is(
                    self.mod_src(pm),
                    self.mod_ast_ref(pm).at_const(self.mod_ast_ref(pm).ext_name(pn)).as_data.name.text,
                    "index_mut",
                );
                if !done && !self.tc_bound_op(node, oty, "index_mut", ix, &mut r) {
                    return false;
                }
                if via_ref {
                    return ref_mut;
                }
                return self.is_assignable(obj);
            }
            if nk == NodeKind::NODE_INDEX && (ot.kind == TypeKind::TYPE_STRUCT || ot.kind == TypeKind::TYPE_INSTANCE) {
                let mut om: ModuleId = 0;
                let mut od = NODE_NONE;
                if !self.aggregate_decl(oty, &mut om, &mut od) {
                    return false;
                }
                let ix = self.ast_ref().at_const(node).as_data.index.index;
                if self.ast_ref().at_const(ix).kind == NodeKind::NODE_RANGE {
                    let rm = self.find_method_cstr(om, od, "index_range_mut");
                    if rm.node == NODE_NONE || !self.method_extend_bounds_hold(oty, rm) {
                        return false;
                    }
                    self.tc_record_index_method(node, oty, rm, ix);
                    let mret = self.tc_method_ret(oty, rm);
                    self.ast_mut().set_type(node, mret);
                    if via_ref {
                        return ref_mut;
                    }
                    return self.is_assignable(obj);
                }
                let im = self.find_method_cstr(om, od, "index_mut");
                if im.node == NODE_NONE {
                    return false;
                }
                let irs = self.mod_ast_ref(im.module).ext(im.node).function.returns;
                if irs.len != 1 {
                    return false;
                }
                let ir0 = self.mod_ast_ref(im.module).list(irs)[0];
                let itn = self.mod_ast_ref(im.module).slot_type_node(ir0);
                if itn == NODE_NONE || self.mod_ast_ref(im.module).at_const(itn).kind != NodeKind::NODE_REFERENCE_TYPE {
                    return false;
                }
                self.tc_record_index_method(node, oty, im, self.ast_ref().at_const(node).as_data.index.index);
                if via_ref {
                    return ref_mut;
                }
                return self.is_assignable(obj);
            }
            if ot.kind == TypeKind::TYPE_POINTER || ot.kind == TypeKind::TYPE_REFERENCE {
                return ot.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
            }
            if via_ref {
                return ref_mut;
            }
            return self.is_assignable(obj);
        }
        return false;
    }

    pub(module) fn receiver_mutable(self: &mut Self, recv: NodeId) bool {
        let rt = self.ast_ref().type_of(recv);
        if rt != TYPE_NONE {
            let rty = self.type_at(rt);
            if rty.kind == TypeKind::TYPE_POINTER || rty.kind == TypeKind::TYPE_REFERENCE {
                return rty.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
            }
        }
        if self.is_place(recv) {
            return self.is_assignable(recv);
        }
        return true;
    }
}

extend TypeChecker {
    pub(module) fn tc_wide_target(self: &Self, t: TypeId, bits: &mut i64) i32 {
        let mut arg = TYPE_NONE;
        let mut kind = 0;
        if self.prelude_instance_args_hit(t, self.ph_uint, &mut arg, 1) == 1 {
            kind = 1;
        } else if self.prelude_instance_args_hit(t, self.ph_int, &mut arg, 1) == 1 {
            kind = 2;
        }
        if kind == 0 || arg == TYPE_NONE {
            return 0;
        }
        let ay = *self.type_at(arg);
        if ay.kind != TypeKind::TYPE_CONST || ay.as_data.value < 1 || ay.as_data.value > 1024 {
            return 0;
        }
        *bits = ay.as_data.value;
        return kind;
    }

    pub(module) fn tc_lit_wide_suffix(self: &mut Self, lr: tok::Span, sfx: &mut u32) TypeId {
        let src = self.source;
        let mut bsf = lr.end;
        if ast_numeric_suffix(src, lr.start, lr.end, &mut bsf) != BuiltinType::BT_COUNT {
            return TYPE_NONE;
        }
        let mut i = lr.end;
        while i > lr.start && src[(i - 1) as usize] >= b'0' && src[(i - 1) as usize] <= b'9' {
            i = i - 1;
        }
        if i == lr.end || i <= lr.start + 1 {
            return TYPE_NONE;
        }
        let c = src[(i - 1) as usize];
        if c != b'i' && c != b'u' {
            return TYPE_NONE;
        }
        let mut w: i64 = 0;
        let mut j = i;
        while j < lr.end {
            w = w * 10 + (src[j as usize] - b'0') as i64;
            if w > 100000 {
                return TYPE_NONE;
            }
            j = j + 1;
        }
        if w < 1 || w > 1024 {
            return TYPE_NONE;
        }
        let hit = pick(c == b'i', self.ph_int, self.ph_uint);
        if hit.node == NODE_NONE {
            return TYPE_NONE;
        }
        *sfx = i - 1;
        let arg = [self.ast_mut().const_value(w, BuiltinType::BT_USIZE)];
        return self.ast_mut().intern_instance(hit.mid, hit.node, arg[0..1]);
    }

    pub(module) fn tc_unbounded(self: &Self, t: TypeId) bool {
        return t != TYPE_NONE && self.type_at(t).kind == TypeKind::TYPE_BUILTIN && bt_unbounded(self.bt_of(t));
    }

    pub(module) fn tc_wide_literal(self: &mut Self, lit: NodeId, outer: NodeId, neg: bool, expected: TypeId) bool {
        return self.tc_wide_literal_at(lit, outer, neg, expected, 0, false);
    }

    // Parse and range-check an arbitrary-width integer literal (`UInt<N>`/`Int<N>` up to 1024 bits)
    // at `lit` (with optional enclosing unary `-` `outer`), recording its 64-bit limbs in `Ast.wide_lits`.
    pub(module) fn tc_wide_literal_at(
        self: &mut Self,
        lit: NodeId,
        outer: NodeId,
        neg: bool,
        expected: TypeId,
        sfx_at: u32,
        forced: bool,
    ) bool {
        let mut bits: i64 = 0;
        let mut kind = self.tc_wide_target(expected, &mut bits);
        if kind == 0 && self.tc_unbounded(expected) {
            kind = pick(self.bt_of(expected) == BuiltinType::BT_NAT, 1, 2);
            bits = 1024;
        }
        if kind == 0 {
            return false;
        }
        if neg && kind == 1 {
            return false;
        }
        let lr = self.ast_ref().at_const(lit).as_data.literal.raw;
        let mut sfx = lr.end;
        if sfx_at != 0 {
            sfx = sfx_at;
        } else {
            let sb = ast_numeric_suffix(self.source, lr.start, lr.end, &mut sfx);
            if sb != BuiltinType::BT_COUNT {
                return false;
            }
            let mut ws: u32 = 0;
            if self.tc_lit_wide_suffix(lr, &mut ws) != TYPE_NONE {
                return false;
            }
        }
        let b0 = self.source.slice(lr.start as usize, sfx as usize);
        let (base, skip) = lit_base_prefix(b0);
        let b = b0.slice(skip, b0.len());
        let mut limbs: [u64; 16] = [0; 16];
        let mut nl: usize = 1;
        let mut i: usize = 0;
        let sp = self.ast_ref().at_const(outer).span;
        while i < b.len() {
            let ch = b[i];
            i = i + 1;
            if ch == b'_' {
                continue;
            }
            if !(ch >= b'0' && ch <= b'9' || ch >= b'a' && ch <= b'f' || ch >= b'A' && ch <= b'F') {
                return false;
            }
            let d = hex_digit(ch) as u64;
            if d >= base {
                return false;
            }
            let mut carry = d;
            for j in 0..nl {
                let v = limbs[j];
                let lo = (v & 0xFFFFFFFFu64) * base + carry;
                let hi = (v >> 32) * base + (lo >> 32);
                limbs[j] = lo & 0xFFFFFFFFu64 | hi << 32;
                carry = hi >> 32;
            }
            if carry != 0 {
                if nl == 16 {
                    self.errors.emit_span(
                        dc::INTEGER_LITERAL_TOO_LARGE_1024_BITS,
                        sp,
                        format("integer literal is too large: 1024 bits is the widest a literal reaches"),
                    );
                    return true;
                }
                limbs[nl] = carry;
                nl = nl + 1;
            }
        }
        let mut top: i64 = 0 - 1;
        let mut j = 16;
        while j > 0 {
            j = j - 1;
            let v = limbs[j];
            if v != 0 && top < 0 {
                let mut b2: i64 = 63;
                while b2 >= 0 {
                    if (v >> b2 as u64 & 1u64) != 0 {
                        top = j as i64 * 64 + b2;
                        b2 = 0 - 1;
                    } else {
                        b2 = b2 - 1;
                    }
                }
            }
        }
        if !forced {
            if kind == 1 && top < 64 {
                return false;
            }
            if kind == 2 && !neg && top < 63 {
                return false;
            }
            let l0 = limbs[0];
            if kind == 2 && neg && (top < 63 || top == 63 && l0 == 0x8000000000000000u64) {
                return false;
            }
        }
        let limit = if kind == 1 {
            bits
        } else if neg {
            bits
        } else {
            bits - 1
        };
        let in_range = if kind == 2 && neg {
            let mut ok = top < bits;
            if ok && top == bits - 1 {
                for j2 in 0..16 {
                    let v = limbs[j2];
                    let expect: u64 = if j2 as i64 == (bits - 1) / 64 {
                        1u64 << ((bits - 1) % 64) as u64
                    } else if j2 as i64 < (bits - 1) / 64 {
                        0u64
                    } else {
                        0u64
                    };
                    if j2 as i64 <= (bits - 1) / 64 && v != expect {
                        ok = false;
                    }
                }
            }
            ok
        } else {
            top < limit
        };
        if !in_range {
            self.errors.emit_span(
                dc::INTEGER_LITERAL_DOES_NOT_FIT_EXPECTED,
                sp,
                format("integer literal does not fit the expected type's {} bits", bits),
            );
            return true;
        }
        if neg {
            let mut carry: u64 = 1;
            for j2 in 0..16 {
                let v = ~limbs[j2];
                let sum = v.wrapping_add(carry);
                carry = pick(sum < v, 1u64, 0u64);
                limbs[j2] = sum;
            }
        }
        let nlimbs = ((bits + 63) / 64) as usize;
        for j2 in 0usize..16 {
            if j2 >= nlimbs {
                limbs[j2] = 0;
            } else if j2 + 1 == nlimbs && bits % 64 != 0 {
                limbs[j2] = limbs[j2] & (1u64 << (bits % 64) as u64) - 1;
            }
        }
        self.ast_mut().wide_lits.push(WideLit { node: outer, ty: expected, limbs: limbs });
        self.ast_mut().set_type(outer, expected);
        if outer != lit {
            self.ast_mut().set_type(lit, expected);
        }
        return true;
    }

    pub(module) fn check_literal(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        let tt = self.ast_ref().at_const(id).as_literal().token_type;
        let lr = self.ast_ref().at_const(id).as_data.literal.raw;
        if tt == TokenType::IntegerLiteral {
            let mut sfx = lr.end;
            let sb = ast_numeric_suffix(self.source, lr.start, lr.end, &mut sfx);
            let mut result = Ast::builtin(BuiltinType::BT_I32);
            if sb != BuiltinType::BT_COUNT {
                result = Ast::builtin(sb);
            }
            if sb == BuiltinType::BT_COUNT {
                let mut ws: u32 = 0;
                let wt = self.tc_lit_wide_suffix(lr, &mut ws);
                if wt != TYPE_NONE {
                    if self.tc_wide_literal_at(id, id, false, wt, ws, true) {
                        return self.ast_ref().type_of(id);
                    }
                    return wt;
                }
                let mut k = lr.end;
                let src2 = self.source;
                while k > lr.start && src2[(k - 1) as usize] >= b'0' && src2[(k - 1) as usize] <= b'9' {
                    k = k - 1;
                }
                if k > lr.start && k < lr.end && (src2[(k - 1) as usize] == b'i' || src2[(k - 1) as usize] == b'u') && k - 1 > lr.start {
                    let sp2 = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::NO_INTEGER_TYPE_LITERAL_S_SUFFIX,
                        sp2,
                        format("no integer type is this literal's suffix: widths run from 1 to 1024"),
                    );
                    return result;
                }
            }
            let b = self.source.slice(lr.start as usize, sfx as usize);
            let (base, skip) = lit_base_prefix(b);
            let mut acc: u64 = 0;
            let overflow = !lit_digits(b.slice(skip, b.len()), base, 0xFFFFFFFFFFFFFFFFu64, &mut acc);
            let sp = self.ast_ref().at_const(id).span;
            if overflow || sb == BuiltinType::BT_COUNT && acc > 0x7FFFFFFFFFFFFFFFu64 {
                if self.tc_wide_literal(id, id, false, expected) {
                    return self.ast_ref().type_of(id);
                }
                if overflow && expected == TYPE_NONE && sb == BuiltinType::BT_COUNT && self.ghost != 0 && self.tc_wide_literal(
                    id,
                    id,
                    false,
                    Ast::builtin(BuiltinType::BT_INT),
                ) {
                    return self.ast_ref().type_of(id);
                }
            }
            if overflow {
                self.errors.emit_span(
                    dc::INTEGER_LITERAL_TOO_LARGE_FIT_64,
                    sp,
                    format("integer literal is too large to fit in a 64-bit integer"),
                );
            } else if sb != BuiltinType::BT_COUNT && bt_int_max(sb, self.tc_ptr32()) != 0 && acc > bt_int_max(
                sb,
                self.tc_ptr32(),
            ) {
                self.errors.emit_span(
                    dc::INTEGER_LITERAL_DOES_NOT_FIT_SUFFIXED,
                    sp,
                    format("integer literal does not fit in its suffixed type"),
                );
            } else if sb == BuiltinType::BT_COUNT && acc > 0x7FFFFFFFu64 {
                result = Ast::builtin(pick(acc > 0x7FFFFFFFFFFFFFFFu64, BuiltinType::BT_U64, BuiltinType::BT_I64));
            }
            return result;
        }
        if tt == TokenType::FloatLiteral {
            let mut sfx: u32 = 0;
            let sb = ast_numeric_suffix(self.source, lr.start, lr.end, &mut sfx);
            let mut v: f64 = 0.0;
            let known = self.tc_flit_value(id, &mut v);
            let big = known && past_f32(v);
            let inf = known && v - v != 0.0;
            let sp = self.ast_ref().at_const(id).span;
            if sb != BuiltinType::BT_COUNT && (inf || big && sb == BuiltinType::BT_F32) {
                self.errors.emit_span(
                    dc::FLOAT_LITERAL_DOES_NOT_FIT_SUFFIXED,
                    sp,
                    format("float literal does not fit in its suffixed type"),
                );
            } else if sb == BuiltinType::BT_COUNT && inf {
                self.errors.emit_span(
                    dc::FLOAT_LITERAL_OUT_RANGE_F64,
                    sp,
                    format("float literal is out of range for 'f64'"),
                );
            }
            if sb == BuiltinType::BT_F64 || sb == BuiltinType::BT_COUNT && big {
                return Ast::builtin(BuiltinType::BT_F64);
            }
            return Ast::builtin(BuiltinType::BT_F32);
        }
        if tt == TokenType::CharacterLiteral {
            if tok::char_literal_value(self.source, lr).unwrap_or(0) > 0xFF {
                let sp = self.ast_ref().at_const(id).span;
                self.errors.emit_span(
                    dc::CHARACTER_LITERAL_DOES_NOT_FIT_CHAR,
                    sp,
                    format("character literal does not fit in 'char' (one byte); use a string or an integer"),
                );
            }
            return Ast::builtin(BuiltinType::BT_CHAR);
        }
        if tt == TokenType::ByteCharacterLiteral {
            return Ast::builtin(BuiltinType::BT_U8);
        }
        if tt == TokenType::True || tt == TokenType::False {
            return Ast::builtin(BuiltinType::BT_BOOL);
        }
        if tt == TokenType::StringLiteral || tt == TokenType::RawStringLiteral || tt == TokenType::MatchertextLiteral {
            return self.prelude_str_type();
        }
        if tt == TokenType::ByteStringLiteral {
            return self.prelude_slice_type(Ast::builtin(BuiltinType::BT_U8), false);
        }
        return TYPE_NONE;
    }
}
