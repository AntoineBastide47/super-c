// Statement checking (`check_stmt*`, control flow, loops, returns), match exhaustiveness,
// pattern/view/seq-index resolution, and contract/ghost/calc block checking.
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
import typechecker::typechecker::exprs as *;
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

extend<'a> TypeChecker<'a> {
    pub(module) fn lint_const_cond(self: &mut Self, id: NodeId, cond: NodeId, is_while: bool, is_stmt: bool) {
        if !self.lint || cond == NODE_NONE {
            return;
        }
        if is_while && self.ast_ref().at_const(id).as_while().is_do {
            return;
        }
        let mut val = false;
        if !self.tc_fold_bool(cond, &mut val) {
            return;
        }
        let csp = self.ast_ref().at_const(cond).span;
        let nsp = self.ast_ref().at_const(id).span;
        if val {
            self.errors.warn_span(dc::CONDITION_ALWAYS_TRUE, csp, format("condition is always true"));
        } else {
            self.errors.warn_span(dc::CONDITION_ALWAYS_FALSE, csp, format("condition is always false"));
        }
        if is_while {
            let w = self.ast_ref().at_const(id).as_while();
            if w.label.end <= w.label.start {
                if val {
                    self.errors.fix_replace(nsp.start, csp.end, String::from_str("loop"));
                } else {
                    self.errors.fix(nsp.start, nsp.end, 0);
                }
            }
            if !val {
                let bsp = self.ast_ref().at_const(w.body).span;
                self.errors.warn_span(dc::UNREACHABLE_LOOP_BODY, bsp, format("unreachable loop body"));
            }
            return;
        }
        let ifd = self.ast_ref().at_const(id).as_data.if_stmt;
        let dead = pick(val, ifd.else_branch, ifd.then_branch);
        let live = pick(val, ifd.then_branch, ifd.else_branch);
        if is_stmt {
            if live == NODE_NONE {
                self.errors.fix(nsp.start, nsp.end, 0);
            } else {
                let lsp = self.ast_ref().at_const(live).span;
                self.errors.fix_replace(
                    nsp.start,
                    nsp.end,
                    String::from_str(self.source.slice(lsp.start as usize, lsp.end as usize)),
                );
            }
        }
        if dead != NODE_NONE {
            let dsp = self.ast_ref().at_const(dead).span;
            self.errors.warn_span(dc::UNREACHABLE_BRANCH, dsp, format("unreachable branch"));
        }
    }

    pub(module) fn stmt_diverges(self: &Self, id: NodeId, depth: u32) bool {
        if id == NODE_NONE || depth > 64 {
            return false;
        }
        let a = self.ast_ref();
        let n = a.at_const(id);
        if n.kind == NodeKind::NODE_RETURN || n.kind == NodeKind::NODE_BREAK || n.kind == NodeKind::NODE_CONTINUE {
            return true;
        }
        if n.kind == NodeKind::NODE_EXPRESSION_STATEMENT {
            return self.stmt_diverges(n.as_data.single.value, depth + 1);
        }
        if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == TokenType::Unsafe {
            return self.stmt_diverges(n.as_data.unary.operand, depth + 1);
        }
        if n.kind == NodeKind::NODE_MATCH {
            let arms = n.as_data.match_expr.arms;
            for i in 0..arms.len {
                let arm = a.at_const(a.list(arms)[i as usize]);
                if arm.kind != NodeKind::NODE_MATCH_ARM || !self.stmt_diverges(arm.as_data.match_arm.body, depth + 1) {
                    return false;
                }
            }
            return arms.len != 0;
        }
        if n.kind == NodeKind::NODE_BLOCK {
            let stmts = n.as_data.block.statements;
            for i in 0..stmts.len {
                if self.stmt_diverges(a.list(stmts)[i as usize], depth + 1) {
                    return true;
                }
            }
            return false;
        }
        if n.kind == NodeKind::NODE_IF {
            let ifd = n.as_data.if_stmt;
            return ifd.else_branch != NODE_NONE && self.stmt_diverges(ifd.then_branch, depth + 1) && self.stmt_diverges(
                ifd.else_branch,
                depth + 1,
            );
        }
        let vt = a.type_of(id);
        return vt != TYPE_NONE && self.type_at(vt).kind == TypeKind::TYPE_NEVER;
    }

    pub(module) fn tc_body_tail(self: &mut Self, body: NodeId, what: str, typed: bool) bool {
        let bn = self.ast_ref().at_const(body);
        if bn.kind != NodeKind::NODE_BLOCK || bn.as_data.block.statements.len == 0 {
            return false;
        }
        let ss = bn.as_data.block.statements;
        let ln = self.ast_ref().at_const(self.ast_ref().list(ss)[(ss.len - 1) as usize]);
        if ln.kind != NodeKind::NODE_EXPRESSION_STATEMENT || ln.as_single().semi {
            return false;
        }
        let v = ln.as_data.single.value;
        if self.ast_ref().at_const(v).kind == NodeKind::NODE_MATCH {
            return false;
        }
        let vt = self.ast_ref().type_of(v);
        if typed && (untyped(vt) || self.is_void_type(vt) || self.type_at(vt).kind == TypeKind::TYPE_NEVER) {
            return false;
        }
        self.errors.emit_span(
            dc::BODY_VALUE_NEEDS_RETURN,
            ln.span,
            format(
                "a {} body gives its result with 'return': write 'return {};'",
                pick(what.len() == 0, "closure", what),
                diag::span_str(self.source, ln.span.start, ln.span.end),
            ),
        );
        return true;
    }

    pub(module) fn tc_end_returns(self: &mut Self, rets: NodeList, body: NodeId, sp: tok::Span, what: str) {
        if rets.len == 0 || body == NODE_NONE {
            return;
        }
        if rets.len == 1 {
            let t = self.resolve_type(self.ast_ref().slot_type_node(self.ast_ref().list(rets)[0]));
            let y = *self.type_at(t);
            if t == TYPE_NONE || t == TYPE_ERROR || y.kind == TypeKind::TYPE_NEVER || y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_VOID {
                return;
            }
        }
        if self.stmt_diverges(body, 0) {
            return;
        }
        if self.tc_body_tail(body, what, false) {
            return;
        }
        if what.len() == 0 {
            self.errors.emit_span(
                dc::CLOSURE_CAN_REACH_END_BODY_WITHOUT,
                sp,
                format("this closure can reach the end of its body without returning a value"),
            );
        } else {
            self.errors.emit_span(
                dc::CAN_REACH_END_BODY_WITHOUT_RETURNING,
                sp,
                format(
                    "{} '{}' can reach the end of its body without returning a value",
                    what,
                    diag::span_str(self.source, sp.start, sp.end),
                ),
            );
        }
        self.errors.note(
            format("return a value on every path, or end the path in a call of a function that returns '!'"),
        );
    }

    pub(module) fn check_cond(self: &mut Self, cond: NodeId, what: str) bool {
        let c = self.check_expr(cond);
        if untyped(c) || self.is_bool(c) {
            return true;
        }
        let ty = self.type_str(c);
        let sp = self.ast_ref().at_const(cond).span;
        if self.type_at(self.strip(c)).is_vec() {
            self.errors.emit_span(
                dc::MASK_NOT_BOOL_USE_ANY_ALL,
                sp,
                format("a mask is not a `bool`; use `.any()` or `.all()`"),
            );
            return false;
        }
        self.errors.emit_span(
            dc::CONDITION_MUST_BOOL_FOUND,
            sp,
            format("{} condition must be 'bool', found '{}'", what, ty.as_str()),
        );
        return false;
    }
}

extend TypeChecker {
    fn iter_elem_type(self: &mut Self, forid: NodeId, it: TypeId) TypeId {
        let mut im: ModuleId = 0;
        let mut idl = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(it, &mut im, &mut idl, &mut gp, &mut ga, &mut gn) {
            return TYPE_NONE;
        }
        let nx = self.find_method_cstr(im, idl, "next");
        if nx.node == NODE_NONE {
            return TYPE_NONE;
        }
        let rets = self.mod_ast_ref(nx.module).ext(nx.node).function.returns;
        if rets.len != 1 {
            return TYPE_NONE;
        }
        let r0 = self.mod_ast_ref(nx.module).list(rets)[0];
        let mut ret = self.node_type_in(nx.module, r0);
        let extnode = self.enclosing(nx.module, nx.node, NodeKind::NODE_EXTEND);
        if extnode != NODE_NONE && gn > 0 {
            let mut ip = Defs8 {};
            let mut ia = Tys8 {};
            let mut in2: i32 = 0;
            self.frame_ext(nx.module, extnode, &ga, gn, &mut ip, &mut ia, &mut in2);
            ret = self.subst_type(ret, &ip[0], &ia[0], in2);
        }
        let rt = self.type_at(ret);
        if rt.kind == TypeKind::TYPE_INSTANCE {
            let oi = *self.ast_ref().instance(rt.as_data.inst);
            if oi.n >= 1 {
                self.ast_mut().set_call_info(forid, nx.module as u64 << 40 | nx.node as u64 << 8);
                let tt = [ret];
                self.ast_mut().set_type_args(forid, tt[0..1]);
                return oi.args[0];
            }
        }
        return TYPE_NONE;
    }

    pub(module) fn tc_in_ghost_fn(self: &Self) bool {
        let f = self.icx.current_fn;
        return f != NODE_NONE && self.ast_ref().at_const(f).kind == NodeKind::NODE_FUNCTION && self.ast_ref().ext(f).function.is_ghost();
    }

    fn tc_ghost_decl(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE || d.module != self.cur_module() {
            return false;
        }
        let a = self.ast_ref();
        let mut l = d.node;
        if a.at_const(l).kind != NodeKind::NODE_LET {
            l = a.resolution(l);
            if l == NODE_NONE || a.at_const(l).kind != NodeKind::NODE_LET {
                return false;
            }
        }
        let (cs, ce) = a.contracts_of(l);
        return ce > cs;
    }

    pub(module) fn tc_spec_name(self: &mut Self, id: NodeId, d: DefId) {
        let sp = self.ast_ref().at_const(id).span;
        if self.run_clause != 0 && self.tc_ghost_decl(d) {
            self.tc_not_checkable(sp, "reads a ghost variable");
        }
        if self.in_old == 0 || d.node == NODE_NONE || d.module != self.cur_module() {
            return;
        }
        let dn = self.ast_ref().at_const(d.node);
        let k = dn.kind;
        let local = k == NodeKind::NODE_LET || k == NodeKind::NODE_IDENTIFIER || k == NodeKind::NODE_PATTERN_NAME || k == NodeKind::NODE_FOR || k == NodeKind::NODE_PARAMETER || k == NodeKind::NODE_MATCH_ARM;
        if !local || dn.span.start >= self.old_sp.start && dn.span.end <= self.old_sp.end {
            return;
        }
        if k == NodeKind::NODE_PARAMETER {
            let f = self.icx.current_fn;
            if f != NODE_NONE {
                let ps = self.ast_ref().ext(f).function.params;
                for i in 0..ps.len {
                    if self.ast_ref().list(ps)[i as usize] == d.node {
                        return;
                    }
                }
            }
        }
        self.errors.emit_span(
            dc::OLD_OUTSIDE_STATE,
            sp,
            format(
                "'old' reads the state at the function's entry: '{}' is not one of its parameters",
                diag::span_str(self.source, sp.start, sp.end),
            ),
        );
    }

    pub(module) fn tc_quantifier(self: &mut Self, id: NodeId) TypeId {
        let fr = self.ast_ref().ext_for(id);
        let sp = self.ast_ref().at_const(id).span;
        let word = pick(self.ast_ref().at_const(id).kind == NodeKind::NODE_FORALL, "forall", "exists");
        if self.ghost == 0 {
            self.errors.emit_span(dc::SPEC_SYNTAX_OUTSIDE_GHOST, sp, format("'{}' is valid only in ghost code", word));
            self.errors.note(format("ghost code: a 'spec fn', a 'lemma', a contract clause, an 'assert .. by' block"));
        }
        let rn = *self.ast_ref().at_const(fr.iterable);
        let mut elem = TYPE_ERROR;
        if rn.kind != NodeKind::NODE_RANGE || rn.as_data.pattern_range.start == NODE_NONE || rn.as_data.pattern_range.end == NODE_NONE {
            let _ = self.check_expr(fr.iterable);
            self.errors.emit_span(
                dc::QUANTIFIER_RANGE,
                rn.span,
                format("'{}' ranges over 'a..b' or 'a..=b', a range with both ends", word),
            );
        } else {
            let pr = rn.as_pattern_range();
            let s = self.check_expr(pr.start);
            let e = self.check_expr(pr.end);
            let t = self.range_type(fr.iterable, s, e);
            if t != TYPE_NONE && !untyped(t) && !self.is_int(self.strip(t)) {
                let ty = self.type_str(t);
                self.errors.emit_span(
                    dc::QUANTIFIER_RANGE,
                    rn.span,
                    format("'{}' ranges over integers, found '{}'", word, ty.as_str()),
                );
            } else if t != TYPE_NONE && !untyped(t) {
                elem = self.strip(t);
                let rty = self.prelude_range_type(elem);
                self.ast_mut().set_type(fr.iterable, rty);
                let bt = self.bt_of(elem);
                if self.run_clause != 0 && (bt == BuiltinType::BT_INT || bt == BuiltinType::BT_NAT) {
                    self.tc_not_checkable(rn.span, "ranges over a specification type");
                }
            }
        }
        self.ast_mut().set_type(fr.binding, elem);
        let _ = self.check_cond(fr.body, word);
        return Ast::builtin(BuiltinType::BT_BOOL);
    }

    pub(module) fn tc_old(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        let sp = self.ast_ref().at_const(id).span;
        if self.ghost == 0 {
            self.errors.emit_span(dc::SPEC_SYNTAX_OUTSIDE_GHOST, sp, format("'old' is valid only in ghost code"));
        } else if self.old_ok == 0 || self.in_old != 0 {
            self.errors.emit_span(
                dc::OLD_OUTSIDE_STATE,
                sp,
                format(
                    "{}",
                    pick(
                        self.in_old != 0,
                        "an 'old' inside 'old' means the same value",
                        "'old' is valid only in a function's 'ensures', its loops' 'invariant's and its ghost code",
                    ),
                ),
            );
        }
        if self.run_clause != 0 && self.icx.current_fn != NODE_NONE {
            let (cs, ce) = self.ast_ref().contracts_of(self.icx.current_fn);
            for i in cs..ce {
                if self.ast_ref().contracts.at(i as usize).expr == id && self.ast_ref().contracts.at(i as usize).kind == CT_OLD {
                    self.ast_mut().contracts.index_mut(i as usize).kind = CT_OLD_RUN;
                }
            }
        }
        let osp = self.old_sp;
        self.in_old += 1;
        self.old_sp = sp;
        let t = self.check_expr_w(self.ast_ref().at_const(id).as_data.single.value, expected);
        self.in_old -= 1;
        self.old_sp = osp;
        if self.run_clause != 0 && !untyped(t) && !self.tc_copy_marker(t, 0) {
            let ty = self.type_str(t);
            self.errors.emit_span(
                dc::GHOST_VALUE_DROPS,
                sp,
                format("'old' in a clause '-fcontract-checks' runs copies its value: '{}' is not 'Copy'", ty.as_str()),
            );
        }
        return t;
    }

    pub(module) fn tc_drop_ghost_errors(self: &mut Self, ew: usize, sp: tok::Span) {
        let mut j = ew;
        for _ in ew..self.errors.errors.len() {
            let e = self.errors.errors.at(j);
            let ghostly = e.code == dc::GHOST_VAR_OUTSIDE_GHOST || e.code == dc::SPEC_CALL_OUTSIDE_GHOST || e.code == dc::SPEC_TYPE_OUTSIDE_GHOST;
            if ghostly && sp.start <= e.start && e.start + e.len <= sp.end {
                let _ = self.errors.errors.remove(j);
            } else {
                j += 1;
            }
        }
    }

    pub(module) fn tc_lemma_callee(self: &mut Self, id: NodeId) bool {
        let d = self.tc_call_callee(id);
        return d.node != NODE_NONE && !Ast::in_body(d.node) && self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_FUNCTION && self.mod_ast_ref(
            d.module,
        ).ext(d.node).function.is_lemma();
    }

    pub(module) fn tc_ghost_call(self: &mut Self, id: NodeId) {
        if self.ghost == 0 && self.ast_ref().ghost_refs.len() + self.ast_ref().ghost_types.len() != 0 {
            let mut j = ghost_call_start(&self.ast_ref().ghost_refs, id);
            let mut k = ghost_call_start(&self.ast_ref().ghost_types, id);
            let has_r = j < self.ast_ref().ghost_refs.len() && (self.ast_ref().ghost_refs[j] >> 32) as NodeId == id;
            let has_t = k < self.ast_ref().ghost_types.len() && (self.ast_ref().ghost_types[k] >> 32) as NodeId == id;
            if (has_r || has_t) && !self.tc_lemma_callee(id) {
                while j < self.ast_ref().ghost_refs.len() {
                    let e = self.ast_ref().ghost_refs[j];
                    if (e >> 32) as NodeId != id {
                        break;
                    }
                    let sp = self.ast_ref().at_const((e & 0xFFFFFFFFu64) as NodeId).span;
                    self.errors.emit_span(
                        dc::GHOST_VAR_OUTSIDE_GHOST,
                        sp,
                        format(
                            "'{}' is a ghost variable: only ghost code can read or write it",
                            diag::span_str(self.source, sp.start, sp.end),
                        ),
                    );
                    j += 1;
                }
                while k < self.ast_ref().ghost_types.len() {
                    let e = self.ast_ref().ghost_types[k];
                    if (e >> 32) as NodeId != id {
                        break;
                    }
                    let sp = self.ast_ref().at_const((e & 0xFFFFFFFFu64) as NodeId).span;
                    self.errors.emit_span(
                        dc::SPEC_TYPE_OUTSIDE_GHOST,
                        sp,
                        format(
                            "'{}' is a specification type: only ghost code can name it",
                            diag::span_str(self.source, sp.start, sp.end),
                        ),
                    );
                    self.errors.note(
                        format("ghost code: a 'spec fn', a 'lemma', a contract clause, an 'assert .. by' block"),
                    );
                    k += 1;
                }
            }
        }
        if self.ast_ref().at_const(id).kind != NodeKind::NODE_CALL {
            return;
        }
        let d = self.tc_call_callee(id);
        if d.node == NODE_NONE || Ast::in_body(d.node) {
            return;
        }
        if self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return;
        }
        let f = self.mod_ast_ref(d.module).ext(d.node).function;
        let sp = self.ast_ref().at_const(id).span;
        if f.is_spec() && self.run_clause != 0 {
            self.tc_not_checkable(sp, "calls a spec function");
        } else if f.is_spec() && self.ghost == 0 {
            self.errors.emit_span(
                dc::SPEC_CALL_OUTSIDE_GHOST,
                sp,
                format("a spec function can only be called from ghost code"),
            );
            self.errors.note(format("ghost code: a 'spec fn', a 'lemma', a contract clause, an 'assert .. by' block"));
        } else if f.is_lemma() && self.stmt_call != id {
            self.errors.emit_span(
                dc::LEMMA_CALL_NOT_STATEMENT,
                sp,
                format("a lemma call is a statement of its own: it has no value"),
            );
        }
    }

    fn check_if_stmt(self: &mut Self, id: NodeId) {
        let ifd = self.ast_ref().at_const(id).as_data.if_stmt;
        self.check_cond(ifd.condition, "if");
        self.lint_const_cond(id, ifd.condition, false, true);
        let dead = self.tc_dead_branch(ifd.condition);
        let g0 = self.guard_top;
        self.ct_dead += (dead == 1) as u32;
        self.tc_push_guard(ifd.condition, true, g0);
        self.check_stmt(ifd.then_branch);
        self.ct_dead -= (dead == 1) as u32;
        self.ct_dead += (dead == 2) as u32;
        self.tc_push_guard(ifd.condition, false, g0);
        self.check_stmt(ifd.else_branch);
        self.ct_dead -= (dead == 2) as u32;
        self.guard_top = g0;
    }

    fn tc_push_guard(self: &mut Self, cond: NodeId, taken: bool, parent: u32) {
        if self.fields_depth == 0 {
            return;
        }
        let gs = &mut self.ast_mut().ob_guards;
        gs.push(GuardEnt { cond: cond, taken: taken, parent: parent });
        self.guard_top = gs.len() as u32;
    }

    pub(module) fn tc_dead_branch(self: &mut Self, cond: NodeId) u8 {
        let mut v = false;
        if !self.tc_fold_bool(cond, &mut v) {
            return 0;
        }
        return pick(v, 2u8, 1u8);
    }

    fn pat_catchall(self: &Self, pid: NodeId) bool {
        if pid == NODE_NONE {
            return false;
        }
        let a = self.ast_ref();
        let p = a.at_const(pid);
        if p.kind == NodeKind::NODE_PATTERN_WILDCARD || p.kind == NodeKind::NODE_IDENTIFIER {
            return true;
        }
        if p.kind == NodeKind::NODE_PATTERN_NAME && p.as_data.pattern.children.len == 0 {
            let d = a.resolution_def(p.as_data.pattern.name);
            return d.node == NODE_NONE || self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_VARIANT;
        }
        if p.kind == NodeKind::NODE_PATTERN_OR {
            let ch = p.as_data.pattern.children;
            for i in 0..ch.len {
                if self.pat_catchall(a.list(ch)[i as usize]) {
                    return true;
                }
            }
        }
        return false;
    }

    fn check_match_exhaustive(self: &mut Self, id: NodeId, scrut: TypeId) {
        if untyped(scrut) {
            return;
        }
        let base = self.strip(scrut);
        let mut emod2: ModuleId = 0;
        let mut edecl2 = NODE_NONE;
        let agok2 = self.aggregate_decl(base, &mut emod2, &mut edecl2);
        let is_enum2 = agok2 && self.mod_ast_ref(emod2).at_const(edecl2).kind == NodeKind::NODE_ENUM;
        let arms2 = self.ast_ref().at_const(id).as_data.match_expr.arms;
        for i in 0..arms2.len {
            let arm = self.ast_ref().at_const(self.ast_ref().list(arms2)[i as usize]);
            if arm.as_data.match_arm.guard == NODE_NONE && self.pat_catchall(arm.as_data.match_arm.pattern) {
                return;
            }
        }
        let mut cx = pat::PatCx::new(self.pkg(), self.ast_ref(), self.source);
        for i in 0..arms2.len {
            let arm = self.ast_ref().at_const(self.ast_ref().list(arms2)[i as usize]);
            if arm.as_data.match_arm.guard == NODE_NONE {
                cx.add_arm(arm.as_data.match_arm.pattern, i);
            }
        }
        if !cx.overflow {
            let sp2 = self.ast_ref().at_const(self.ast_ref().at_const(id).as_data.match_expr.value).span;
            if is_enum2 {
                let variants2 = self.mod_ast_ref(emod2).ext(edecl2).aggregate.members;
                if variants2.len <= MATCH_MAX_VARIANTS {
                    let mut nmiss: u32 = 0;
                    for k in 0..variants2.len {
                        let vd = DefId { module: emod2, node: self.mod_ast_ref(emod2).list(variants2)[k as usize] };
                        if cx.variant_missing(vd, k) {
                            nmiss = nmiss + 1;
                        }
                    }
                    if !cx.overflow {
                        if nmiss == 0 {
                            return;
                        }
                        let s2 = plural(nmiss);
                        self.errors.emit_span(
                            dc::SWITCH_NOT_EXHAUSTIVE_MISSING_VARIANT,
                            sp2,
                            format("switch is not exhaustive: missing {} variant{}", nmiss, s2),
                        );
                        self.errors.note(format("match every variant or add a '_' arm"));
                        return;
                    }
                }
            }
            if !cx.overflow {
                let missing = cx.wildcard_useful();
                if !cx.overflow {
                    if !missing {
                        return;
                    }
                    self.errors.emit_span(dc::SWITCH_NOT_EXHAUSTIVE, sp2, format("switch is not exhaustive"));
                    self.errors.note(format("add a '_' arm to cover the remaining values"));
                    return;
                }
            }
        }
        let sp3 = self.ast_ref().at_const(self.ast_ref().at_const(id).as_data.match_expr.value).span;
        self.errors.emit_span(
            dc::SWITCH_EXHAUSTIVENESS_CANNOT_CHECKED_PATTERNS_EXCEED,
            sp3,
            format("switch exhaustiveness cannot be checked: its patterns exceed the analysis budget"),
        );
        self.errors.note(format("add a '_' arm to cover the remaining values"));
    }

    fn lint_unreachable_arms(self: &mut Self, id: NodeId) {
        let mut cx = pat::PatCx::new(self.pkg(), self.ast_ref(), self.source);
        let arms = self.ast_ref().at_const(id).as_data.match_expr.arms;
        for i in 0..arms.len {
            let arm = self.ast_ref().at_const(self.ast_ref().list(arms)[i as usize]).as_data.match_arm;
            if i != 0 && !cx.arm_reachable(arm.pattern, i) {
                let psp = self.ast_ref().at_const(arm.pattern).span;
                if psp.end == psp.start {
                    continue;
                }
                self.errors.warn_span(
                    dc::UNREACHABLE_ARM_PREVIOUS_ARM_MATCHES_EVERY,
                    psp,
                    format("unreachable arm: a previous arm matches every value"),
                );
                return;
            }
            if arm.guard == NODE_NONE {
                cx.add_arm(arm.pattern, i);
            }
        }
    }

    fn tc_bare_variant(self: &mut Self, id: NodeId, expected: TypeId, em: &mut ModuleId, ed: &mut NodeId) NodeId {
        let sp = self.name_span(id);
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if expected != TYPE_NONE && self.aggregate_of(self.strip(expected), em, ed, &mut gp, &mut ga, &mut gn) && self.mod_ast_ref(
            *em,
        ).at_const(*ed).kind == NodeKind::NODE_ENUM {
            let v = self.find_member(*em, *ed, sp);
            if v != NODE_NONE {
                return v;
            }
        }
        let name = self.source.slice(sp.start as usize, sp.end as usize);
        let h = if name == "Some" || name == "None" {
            self.ph_option
        } else if name == "Ok" || name == "Err" {
            self.ph_result
        } else {
            return NODE_NONE;
        };
        *em = h.mid;
        *ed = h.node;
        return pick(h.node != NODE_NONE, self.find_member(h.mid, h.node, sp), NODE_NONE);
    }

    pub(module) fn tc_bare_name(self: &mut Self, id: NodeId, expected: TypeId) bool {
        let d = self.ast_ref().resolution_def(id);
        let sp = self.name_span(id);
        let name = self.source.slice(sp.start as usize, sp.end as usize);
        let mut em: ModuleId = 0;
        let mut ed = NODE_NONE;
        if d.node != NODE_NONE && !self.tc_unit_variant_pat(d) {
            let dk = self.mod_ast_ref(d.module).at_const(d.node).kind;
            if dk == NodeKind::NODE_VARIANT || dk == NodeKind::NODE_STRUCT || dk == NodeKind::NODE_ENUM || expected == TYPE_NONE && name != "Some" && name != "None" && name != "Ok" && name != "Err" {
                return false;
            }
            let v = self.tc_bare_variant(id, expected, &mut em, &mut ed);
            if v != NODE_NONE {
                let what = if dk == NodeKind::NODE_LET || dk == NodeKind::NODE_PARAMETER || dk == NodeKind::NODE_IDENTIFIER || dk == NodeKind::NODE_PATTERN_NAME {
                    "a local"
                } else {
                    "an item"
                };
                let en = self.mod_ast_ref(em).at_const(self.mod_ast_ref(em).ext(ed).aggregate.name).as_data.name.text;
                let ens = diag::span_str(self.mod_src(em), en.start, en.end);
                self.errors.emit_span(
                    dc::NAME_IS_ALSO_A_VARIANT,
                    sp,
                    format("'{}' names both {} and the variant '{}::{}': rename one", name, what, ens, name),
                );
                return true;
            }
            return false;
        }
        if intrinsic_value_name(name) {
            return false;
        }
        let v = self.tc_bare_variant(id, expected, &mut em, &mut ed);
        if v == NODE_NONE {
            self.errors.emit_span(dc::CANNOT_FIND, sp, format("cannot find value '{}'", name));
            self.errors.note(format("check spelling, imports, and whether the item is declared before this use"));
            return true;
        }
        if d.node != NODE_NONE {
            self.ast_mut().set_resolution(id, NODE_NONE);
        }
        let obj = self.tc_ident(sp);
        self.ast_mut().seed_resolution(obj, DefId { module: em, node: ed });
        let mem = self.tc_ident(sp);
        let n = self.ast_mut().at(id);
        n.kind = NODE_MEMBER;
        n.as_data = NodeAs {
            member: MemberData { object: obj, member: mem, path: true, targs: NodeList { start: 0, len: 0 } },
        };
        return false;
    }

    fn tc_unit_variant_pat(self: &Self, d: DefId) bool {
        let da = self.mod_ast_ref(d.module);
        let n = da.at_const(d.node);
        if n.kind != NodeKind::NODE_PATTERN_NAME {
            return false;
        }
        let vd = da.resolution_def(n.as_data.pattern.name);
        return vd.node != NODE_NONE && self.mod_ast_ref(vd.module).at_const(vd.node).kind == NodeKind::NODE_VARIANT;
    }

    pub(module) fn check_match_expr(self: &mut Self, id: NodeId, expected: TypeId, stmt: bool) TypeId {
        let sv = self.ast_ref().at_const(id).as_data.match_expr.value;
        let scrut = self.tc_unpat(sv, self.check_expr(sv));
        let arms = self.ast_ref().at_const(id).as_data.match_expr.arms;
        let mut match_ty = scrut;
        let scrut_base = self.strip(scrut);
        let mut mv = MatchViewUse {};
        if !untyped(scrut_base) && self.tc_resolve_match_view(scrut_base, &mut mv) && mv.view_ty != scrut_base {
            let mut need_view = false;
            for i in 0..arms.len {
                let aid = self.ast_ref().list(arms)[i as usize];
                let arm = self.ast_ref().at_const(aid).as_data.match_arm;
                if self.tc_pat_needs_view(arm.pattern, scrut_base, mv.view_ty) > 0 {
                    need_view = true;
                    break;
                }
            }
            if need_view {
                mv.node = id;
                self.ast_mut().set_match_view(mv);
                match_ty = mv.view_ty;
            }
        }
        let mut first = true;
        let mut result = TYPE_NONE;
        let mut lits = false;
        for i in 0..arms.len {
            let aid = self.ast_ref().list(arms)[i as usize];
            let arm = self.ast_ref().at_const(aid).as_data.match_arm;
            self.check_pattern(arm.pattern, match_ty, 0);
            self.tc_profile_check(self.ast_ref().at_const(id).as_data.match_expr.value, arm.pattern);
            let g = self.check_expr(arm.guard);
            if arm.guard != NODE_NONE && !untyped(g) && !self.is_bool(g) {
                let sp = self.ast_ref().at_const(arm.guard).span;
                self.errors.emit_span(dc::MATCH_GUARD_MUST_BOOL, sp, format("match guard must be 'bool'"));
            }
            if stmt {
                if self.ast_ref().at_const(arm.body).kind == NodeKind::NODE_BLOCK {
                    self.check_stmt(arm.body);
                } else {
                    let _ = self.check_expr(arm.body);
                }
                continue;
            }
            let mut body = self.check_expr_w(arm.body, expected);
            let mut adapted = false;
            if expected != TYPE_NONE {
                adapted = self.tc_tail_adapt(expected, arm.body);
                body = self.tc_effective_ty(arm.body);
            }
            let body_never = body != TYPE_NONE && self.type_at(body).kind == TypeKind::TYPE_NEVER;
            if expected != TYPE_NONE {
                if body != TYPE_NONE && !body_never && !adapted && !self.compatible(expected, arm.body) {
                    self.err_mismatch(arm.body, expected);
                }
                if !body_never && body != TYPE_NONE && body != TYPE_ERROR {
                    result = expected;
                    first = false;
                } else if first {
                    result = body;
                    first = false;
                }
            } else {
                let blit = self.tc_branch_lit(arm.body);
                if first || result != TYPE_NONE && self.type_at(result).kind == TypeKind::TYPE_NEVER {
                    result = body;
                    first = false;
                    lits = self.tc_lits_adopt(arm.body, TYPE_NONE, true);
                } else if result == TYPE_NONE && !untyped(body) && !body_never && self.tc_arms_take(arms, i, body) {
                    result = body;
                } else if !body_never && result != body && !untyped(body) && !untyped(result) {
                    if blit != NODE_NONE && self.tc_branch_adopt(arm.body, blit, result, false) {} else if blit == NODE_NONE && self.tc_value_adopt(
                        arm.body,
                        result,
                    ) {} else if self.tc_tuple_adopt(arm.body, result, false) {} else if self.tc_tuple_arms(
                        arms,
                        i,
                        body,
                    ) {
                        result = body;
                    } else if lits && self.tc_arms_adopt(arms, i, body) {
                        result = body;
                    } else {
                        let mut semi = self.tc_semi_void(arm.body);
                        for k in 0..i {
                            if semi {
                                break;
                            }
                            semi = self.tc_semi_void(
                                self.ast_ref().at_const(self.ast_ref().list(arms)[k as usize]).as_data.match_arm.body,
                            );
                        }
                        if !semi {
                            self.err_mismatch(arm.body, result);
                        }
                        result = TYPE_NONE;
                    }
                }
                if !body_never && !self.tc_lits_adopt(arm.body, TYPE_NONE, true) {
                    lits = false;
                }
            }
        }
        self.check_match_exhaustive(id, match_ty);
        if self.lint && !untyped(match_ty) {
            self.lint_unreachable_arms(id);
        }
        if stmt {
            if self.stmt_diverges(id, 0) {
                return self.ast_mut().intern_type(Ty { kind: TYPE_NEVER });
            }
            return Ast::builtin(BuiltinType::BT_VOID);
        }
        return result;
    }

    const fn tc_branch_tail(self: &Self, br: NodeId) NodeId {
        let a = self.ast_ref();
        if a.at_const(br).kind != NodeKind::NODE_BLOCK {
            return br;
        }
        let stmts = a.at_const(br).as_data.block.statements;
        if stmts.len == 0 {
            return NODE_NONE;
        }
        let lid = a.list(stmts)[(stmts.len - 1) as usize];
        return tail_value(a.at_const(lid), lid);
    }

    pub(module) fn tc_branch_lit(self: &Self, br: NodeId) NodeId {
        let v = self.tc_branch_tail(br);
        return pick(v != NODE_NONE && self.tc_peek_lit_class(v) != 0, v, NODE_NONE);
    }

    pub(module) fn tc_branch_takes(self: &mut Self, br: NodeId, ty: TypeId) bool {
        let v = self.tc_branch_tail(br);
        return v != NODE_NONE && self.ast_ref().type_of(v) == TYPE_NONE && self.compatible(ty, v);
    }

    pub(module) fn tc_branch_adopt(self: &mut Self, br: NodeId, lit: NodeId, ty: TypeId, probe: bool) bool {
        if !self.is_numeric(ty) || !self.compatible_in(ty, lit, probe) {
            return false;
        }
        if !probe {
            self.ast_mut().set_type(br, ty);
        }
        return true;
    }

    pub(module) fn tc_tuple_adopt(self: &mut Self, br: NodeId, ty: TypeId, probe: bool) bool {
        let v = self.tc_branch_tail(br);
        if v == NODE_NONE || self.ast_ref().at_const(v).kind != NodeKind::NODE_TUPLE {
            return false;
        }
        let mut want = Tys8 {};
        let n = self.tuple_args_of(self.strip(ty), &mut want[0], TUPLE_MAX as i32);
        let elems = self.ast_ref().at_const(v).as_data.array_literal.elements;
        if n < 0 || n as u32 != elems.len {
            return false;
        }
        for pass in 0..2 {
            for i in 0..elems.len {
                let e = self.ast_ref().list(elems)[i as usize];
                if self.ast_ref().type_of(e) == want[i as usize] {
                    continue;
                }
                let lit = self.tc_branch_lit(e);
                if lit == NODE_NONE || !self.tc_branch_adopt(e, lit, want[i as usize], pass == 0) {
                    return false;
                }
            }
            if probe {
                return true;
            }
        }
        self.ast_mut().set_type(v, ty);
        if br != v {
            self.ast_mut().set_type(br, ty);
        }
        return true;
    }

    fn tc_arms_take(self: &mut Self, arms: NodeList, n: u32, ty: TypeId) bool {
        for j in 0..n {
            let body = self.ast_ref().at_const(self.ast_ref().list(arms)[j as usize]).as_data.match_arm.body;
            let bt = self.ast_ref().type_of(body);
            if (bt == TYPE_NONE || self.type_at(bt).kind != TypeKind::TYPE_NEVER) && !self.tc_branch_takes(body, ty) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn tc_value_adopt(self: &mut Self, n: NodeId, ty: TypeId) bool {
        let k = self.ast_ref().at_const(n).kind;
        if k != NodeKind::NODE_IF && k != NodeKind::NODE_MATCH && k != NodeKind::NODE_BLOCK || !self.tc_lits_adopt(
            n,
            ty,
            true,
        ) {
            return false;
        }
        return self.tc_lits_adopt(n, ty, false);
    }

    pub(module) fn tc_lits_adopt(self: &mut Self, br: NodeId, ty: TypeId, probe: bool) bool {
        let lit = self.tc_branch_lit(br);
        if lit != NODE_NONE {
            return ty == TYPE_NONE || self.tc_branch_adopt(br, lit, ty, probe);
        }
        let v = self.tc_branch_tail(br);
        if v == NODE_NONE {
            return false;
        }
        let nd = *self.ast_ref().at_const(v);
        let mut ok = false;
        if nd.kind == NodeKind::NODE_IF {
            let e = nd.as_data.if_stmt.else_branch;
            ok = e != NODE_NONE && self.tc_lits_adopt(nd.as_data.if_stmt.then_branch, ty, probe) && self.tc_lits_adopt(
                e,
                ty,
                probe,
            );
        } else if nd.kind == NodeKind::NODE_MATCH {
            let arms = nd.as_data.match_expr.arms;
            for j in 0..arms.len {
                let body = self.ast_ref().at_const(self.ast_ref().list(arms)[j as usize]).as_data.match_arm.body;
                let bt = self.ast_ref().type_of(body);
                if bt != TYPE_NONE && self.type_at(bt).kind == TypeKind::TYPE_NEVER {
                    continue;
                }
                if !self.tc_lits_adopt(body, ty, probe) {
                    return false;
                }
                ok = true;
            }
        } else if nd.kind == NodeKind::NODE_BLOCK && v != br {
            ok = self.tc_lits_adopt(v, ty, probe);
        }
        if ok && !probe && ty != TYPE_NONE {
            self.ast_mut().set_type(v, ty);
            self.ast_mut().set_type(br, ty);
        }
        return ok;
    }

    fn tc_tuple_arms(self: &mut Self, arms: NodeList, n: u32, ty: TypeId) bool {
        for pass in 0..2 {
            for j in 0..n {
                let body = self.ast_ref().at_const(self.ast_ref().list(arms)[j as usize]).as_data.match_arm.body;
                let bt = self.ast_ref().type_of(body);
                if bt == ty || bt != TYPE_NONE && self.type_at(bt).kind == TypeKind::TYPE_NEVER {
                    continue;
                }
                if !self.tc_tuple_adopt(body, ty, pass == 0) {
                    return false;
                }
            }
        }
        return true;
    }

    fn tc_arms_adopt(self: &mut Self, arms: NodeList, n: u32, ty: TypeId) bool {
        for pass in 0..2 {
            for j in 0..n {
                let body = self.ast_ref().at_const(self.ast_ref().list(arms)[j as usize]).as_data.match_arm.body;
                if self.tc_lits_adopt(body, TYPE_NONE, true) && !self.tc_lits_adopt(body, ty, pass == 0) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(module) fn tc_feature_row(self: &mut Self, e0: NodeId, e1: NodeId, ft: TypeId, t1: TypeId) {
        if ft == TYPE_NONE || t1 == TYPE_NONE {
            return;
        }
        let fd = switch self.ast_ref().gt_ref() {
            Some(g) => g.cpu_feature,
            None => {
                return;
            },
        };
        let y0 = *self.type_at(ft);
        let y1 = *self.type_at(t1);
        if y0.kind != TypeKind::TYPE_ENUM || y0.module != fd.module || y0.as_data.decl != fd.node || y1.kind != TypeKind::TYPE_FUNCTION || y1.fn_sig() {
            return;
        }
        let fnode = self.mod_ast_ref(y1.module).at_const(y1.as_data.decl);
        if fnode.kind != NodeKind::NODE_FUNCTION || !self.mod_ast_ref(y1.module).ext(y1.as_data.decl).function.needs_features() || self.cir() == null {
            return;
        }
        self.eng_hold(true);
        self.ev_err = false;
        let v = self.ev(self.cur_module(), e0);
        self.eng_hold(false);
        if v.kind == iri::IV_INT {
            let e1_sp = self.ast_ref().at_const(e1).span;
            self.ast_mut().feature_rows.push(
                FeatureRow {
                    span: e1_sp,
                    feature: v.i as u32,
                    callee: DefId { module: y1.module, node: y1.as_data.decl },
                },
            );
        }
    }

    fn check_tuple_let(self: &mut Self, id: NodeId) {
        let value = self.ast_ref().at_const(id).as_data.let_stmt.value;
        let nm = self.ast_ref().at_const(id).as_data.let_stmt.name;
        let names = self.ast_ref().at_const(nm).as_data.pattern.children;
        let tyn = self.ast_ref().at_const(id).as_data.let_stmt.ty;
        let declared = pick(tyn != NODE_NONE, self.resolve_type(tyn), TYPE_NONE);
        self.icx.mret_call = NODE_NONE;
        let core = self.unsafe_core(value);
        let mok = replace(&mut self.icx.mret_ok, core);
        let vt = self.check_expr_w(value, declared);
        self.icx.mret_ok = mok;
        let stashed = core != NODE_NONE && self.icx.mret_call == core;
        if vt == TYPE_ERROR && !stashed {
            for i in 0..names.len {
                let nid = self.ast_ref().list(names)[i as usize];
                self.ast_mut().set_type(nid, TYPE_ERROR);
            }
            return;
        }
        if declared != TYPE_NONE && stashed {
            let mut dargs = Tys8 {};
            let dn = self.tuple_args_of(self.strip(declared), &mut dargs[0], TUPLE_MAX as i32);
            let mut same = dn == self.icx.mret_total as i32 && dn <= self.icx.mret_n as i32;
            for i in 0..pick(same, dn as usize, 0) {
                same = same && dargs[i] == self.icx.mret_types[i];
            }
            if !same {
                let sp = self.ast_ref().at_const(tyn).span;
                self.errors.emit_span(
                    dc::ANNOTATION_MULTI_VALUE_CALL_S_BINDINGS,
                    sp,
                    format("the annotation of a multi-value call's bindings must name its result types"),
                );
                return;
            }
        } else if declared != TYPE_NONE && !self.compatible(declared, value) {
            self.err_mismatch_ann(value, declared, self.cur_module(), tyn);
            return;
        }
        let mut targs = Tys8 {};
        let mut tn: i32 = -1;
        if !stashed && value != NODE_NONE {
            tn = self.tuple_args_of(
                self.strip(pick(declared != TYPE_NONE, declared, self.ast_ref().type_of(value))),
                &mut targs[0],
                TUPLE_MAX as i32,
            );
        }
        let mut returns = NodeList { start: 0, len: 0 };
        let mut rm = self.cur_module();
        let mut ok = false;
        if core != NODE_NONE && self.ast_ref().at_const(core).kind == NodeKind::NODE_CALL {
            let callee_id = self.ast_ref().at_const(core).as_data.call.callee;
            let callee = self.ast_ref().type_of(callee_id);
            if callee != TYPE_NONE {
                let ct = *self.type_at(callee);
                if ct.kind == TypeKind::TYPE_FUNCTION {
                    let fnn = self.mod_ast_ref(ct.module).at_const(ct.as_data.decl);
                    if fnn.kind == NodeKind::NODE_FUNCTION {
                        returns = self.mod_ast_ref(ct.module).ext(ct.as_data.decl).function.returns;
                        rm = ct.module;
                    }
                    ok = true;
                }
            } else {
                let cn = self.ast_ref().at_const(callee_id);
                if cn.kind == NodeKind::NODE_MEMBER {
                    let md = self.ast_ref().resolution_def(cn.as_data.member.member);
                    if md.node != NODE_NONE && md.module == self.cur_module() && self.mod_ast_ref(md.module).at_const(
                        md.node,
                    ).kind == NodeKind::NODE_FUNCTION {
                        returns = self.mod_ast_ref(md.module).ext(md.node).function.returns;
                        ok = true;
                    }
                }
            }
        }
        if !ok && !stashed && tn < 0 {
            let sp = self.ast_ref().at_const(id).span;
            self.errors.emit_span(
                dc::TUPLE_BINDING_REQUIRES_MULTI_VALUE_FUNCTION,
                sp,
                format("a tuple binding requires a multi-value function call or a tuple value"),
            );
            return;
        }
        let nret = pick(stashed, self.icx.mret_total, pick(tn >= 0, tn as u32, returns.len));
        if names.len != nret {
            let sp = self.ast_ref().at_const(id).span;
            let s1 = plural(names.len);
            let s2 = plural(nret);
            self.errors.emit_span(
                dc::EXPECTED_BINDING_CALL_RETURNS_VALUE,
                sp,
                format("expected {} binding{}, the call returns {} value{}", names.len, s1, nret, s2),
            );
        }
        for i in 0..names.len {
            let mut et = TYPE_NONE;
            if stashed && i < self.icx.mret_n as u32 {
                et = self.icx.mret_types[i as usize];
            } else if tn >= 0 {
                et = pick(i < tn as u32, targs[i as usize], TYPE_NONE);
            } else if i < returns.len {
                let r0 = self.mod_ast_ref(rm).list(returns)[i as usize];
                et = if rm == self.cur_module() {
                    self.resolve_type(self.mod_ast_ref(rm).slot_type_node(r0))
                } else {
                    self.node_type_in(rm, self.mod_ast_ref(rm).slot_type_node(r0))
                };
            }
            let nid = self.ast_ref().list(names)[i as usize];
            self.ast_mut().set_type(nid, et);
        }
    }

    fn unsafe_core(self: &Self, e: NodeId) NodeId {
        let a = self.ast_ref();
        let mut core = e;
        while core != NODE_NONE && a.at_const(core).kind == NodeKind::NODE_UNARY && a.at_const(core).as_unary().op == TokenType::Unsafe {
            core = a.at_const(core).as_data.unary.operand;
        }
        return core;
    }

    fn check_return(self: &mut Self, id: NodeId) {
        if self.ghost_blk != 0 {
            self.errors.emit_span(
                dc::GHOST_BLOCK_LEAVES,
                self.ast_ref().at_const(id).span,
                format("an 'assert .. by' block cannot return: ghost code never runs"),
            );
        }
        let values = self.ast_ref().at_const(id).as_data.return_stmt.values;
        let rets = self.icx.current_returns;
        if self.clos_ret_on && rets.len == 0 && (values.len != 0 || self.clos_ret != TYPE_NONE) {
            self.tc_closure_return(id, values);
            return;
        }
        let returns_void = self.return_list_is_explicit_void(rets);
        let mut rvwant = TYPE_NONE;
        if values.len == 1 && !returns_void && rets.len == 1 {
            let r0 = self.ast_ref().list(rets)[0];
            rvwant = self.resolve_type(self.ast_ref().slot_type_node(r0));
        }
        self.icx.mret_call = NODE_NONE;
        let fm = self.lt_env.len();
        if !returns_void && values.len == rets.len {
            for i in 0..values.len {
                let r0 = self.ast_ref().list(rets)[i as usize];
                self.tc_frame_push(
                    self.ast_ref().list(values)[i as usize],
                    self.cur_module(),
                    self.ast_ref().slot_type_node(r0),
                    NODE_NONE,
                    NODE_NONE,
                    -1,
                );
            }
        }
        let expected = pick(returns_void, 0, rets.len);
        let mok = replace(
            &mut self.icx.mret_ok,
            if values.len == 1 && expected > 1 {
                self.ast_ref().list(values)[0]
            } else {
                NODE_NONE
            },
        );
        for i in 0..values.len {
            let vid = self.ast_ref().list(values)[i as usize];
            self.check_expr_w(vid, rvwant);
        }
        self.icx.mret_ok = mok;
        if values.len == 1 && expected > 1 && self.icx.mret_call == self.ast_ref().list(values)[0] && self.icx.mret_total == expected {
            for i in 0..pick(expected < 8, expected, 8) {
                let r0 = self.ast_ref().list(rets)[i as usize];
                let rt = self.resolve_type(self.ast_ref().slot_type_node(r0));
                let ct = self.icx.mret_types[i as usize];
                if rt != ct && !untyped(rt) && !untyped(ct) {
                    let sp = self.ast_ref().at_const(self.ast_ref().list(values)[0]).span;
                    let rb = self.type_str(rt);
                    let cb = self.type_str(ct);
                    self.errors.emit_span(
                        dc::RESULT_FORWARDED_CALL_FUNCTION_RETURNS_THERE,
                        sp,
                        format(
                            "result {} of the forwarded call is '{}', the function returns '{}' there",
                            i + 1,
                            cb.as_str(),
                            rb.as_str(),
                        ),
                    );
                    self.lt_env.truncate(fm);
                    return;
                }
            }
            self.lt_env.truncate(fm);
            return;
        }
        if values.len != expected {
            let sp = self.ast_ref().at_const(id).span;
            let s2 = plural(expected);
            self.errors.emit_span(
                dc::EXPECTED_RETURN_VALUE_FOUND,
                sp,
                format("expected {} return value{}, found {}", expected, s2, values.len),
            );
            self.lt_env.truncate(fm);
            return;
        }
        if returns_void {
            self.lt_env.truncate(fm);
            return;
        }
        for i in 0..values.len {
            let vid = self.ast_ref().list(values)[i as usize];
            let r0 = self.ast_ref().list(rets)[i as usize];
            let rt = self.resolve_type(self.ast_ref().slot_type_node(r0));
            if !self.compatible(rt, vid) {
                self.err_mismatch_ann(vid, rt, self.cur_module(), self.ast_ref().slot_type_node(r0));
            }
        }
        self.lt_env.truncate(fm);
    }

    fn tc_closure_return(self: &mut Self, id: NodeId, values: NodeList) {
        if values.len != 1 {
            let sp = self.ast_ref().at_const(id).span;
            self.errors.emit_span(
                dc::EXPECTED_1_RETURN_VALUE_FOUND,
                sp,
                format("expected 1 return value, found {}", values.len),
            );
            for i in 0..values.len {
                let _ = self.check_expr(self.ast_ref().list(values)[i as usize]);
            }
            return;
        }
        let vid = self.ast_ref().list(values)[0];
        let vt = self.check_expr_w(vid, self.clos_ret);
        if self.clos_ret == TYPE_NONE {
            self.clos_ret = pick(untyped(vt), TYPE_NONE, vt);
            return;
        }
        if !self.compatible(self.clos_ret, vid) {
            self.err_mismatch(vid, self.clos_ret);
        }
    }

    pub(module) fn tc_generic_body(self: &Self) bool {
        let f = self.icx.current_fn;
        if f == NODE_NONE {
            return false;
        }
        let a = self.ast_ref();
        if a.ext(f).function.generics.len != 0 {
            return true;
        }
        let c = a.container_of(f);
        if c == NODE_NONE {
            return false;
        }
        let cn = a.at_const(c);
        return cn.kind == NodeKind::NODE_INTERFACE || cn.kind == NodeKind::NODE_EXTEND && a.ext(c).extend_def.generics.len != 0;
    }

    pub(module) fn tc_result_type(self: &mut Self, id: NodeId) TypeId {
        let rets = self.ast_ref().ext(id).function.returns;
        if rets.len == 0 || rets.len > TUPLE_MAX {
            return TYPE_NONE;
        }
        let mut targs = Tys8 {};
        for i in 0..rets.len {
            let r = self.ast_ref().list(rets)[i as usize];
            targs[i as usize] = self.resolve_type(self.ast_ref().slot_type_node(r));
        }
        return if rets.len == 1 {
            targs[0]
        } else {
            self.prelude_tuple_type(targs.as_slice()[0..rets.len as usize])
        };
    }

    pub(module) fn tc_contracts(self: &mut Self, owner: NodeId, result: TypeId) {
        let (cs, ce) = self.ast_ref().contracts_of(owner);
        let bodyless = self.ast_ref().at_const(owner).kind == NodeKind::NODE_FUNCTION && self.ast_ref().ext(owner).function.body == NODE_NONE;
        self.ghost += 1;
        for i in cs..ce {
            let c = *self.ast_ref().contracts.at(i as usize);
            if c.kind == CT_OLD || c.kind == CT_OLD_RUN {
                continue;
            }
            if c.kind == CT_PANICS && self.tc_in_ghost_fn() {
                self.errors.emit_span(
                    dc::GHOST_PANICS,
                    tok::Span { start: c.at, end: c.at + 6 },
                    format("ghost code never panics: a spec function or a lemma has no 'panics if'"),
                );
            }
            if c.binder != NODE_NONE {
                if result == TYPE_NONE {
                    let sp = self.ast_ref().at_const(c.binder).span;
                    self.errors.emit_span(
                        dc::ENSURES_BINDER_NEEDS_RESULT,
                        sp,
                        format("an 'ensures' binder names the result, and this function has no result"),
                    );
                    continue;
                }
                self.ast_mut().set_type(c.binder, result);
            }
            if c.kind != CT_DECREASES {
                let run = (c.kind != CT_ASSERT && c.kind != CT_PANICS && self.ghost == 1 && self.pkg().contract_checks_run(
                    self.cur_module(),
                )) as u32;
                let ok = (c.kind != CT_REQUIRES && c.kind != CT_PANICS && !self.tc_in_ghost_fn()) as u32;
                self.run_clause += run;
                self.old_ok += ok;
                let _ = self.check_cond(c.expr, contract_word(c.kind));
                self.old_ok -= ok;
                self.run_clause -= run;
                continue;
            }
            if bodyless {
                self.errors.emit_span(
                    dc::DECREASES_NEEDS_BODY,
                    tok::Span { start: c.at, end: c.at },
                    format("a 'decreases' measure needs a body: this method has none"),
                );
                continue;
            }
            let t = self.check_expr(c.expr);
            if !untyped(t) && !self.is_int(self.strip(t)) {
                let ty = self.type_str(t);
                let sp = self.ast_ref().at_const(c.expr).span;
                self.errors.emit_span(
                    dc::DECREASES_MUST_INTEGER,
                    sp,
                    format("a 'decreases' measure must be an integer, found '{}'", ty.as_str()),
                );
            }
        }
        self.ghost -= 1;
    }

    @noinline
    fn tc_check_while(self: &mut Self, id: NodeId) {
        self.loop_depth = self.loop_depth + 1;
        let le = self.tc_loop_push(self.ast_ref().at_const(id).as_data.while_stmt.label, id, false);
        self.check_cond(self.ast_ref().at_const(id).as_data.while_stmt.condition, "while");
        self.lint_const_cond(id, self.ast_ref().at_const(id).as_data.while_stmt.condition, true, true);
        self.tc_contracts(id, TYPE_NONE);
        let body = self.ast_ref().at_const(id).as_data.while_stmt.body;
        self.check_stmt(body);
        if le >= 0 {
            let e = self.loop_stack[le as usize];
            if self.ast_ref().at_const(id).as_data.while_stmt.condition == NODE_NONE && !e.saw_bare && !e.saw_value {
                let never = self.ast_mut().intern_type(Ty { kind: TYPE_NEVER });
                self.ast_mut().set_type(id, never);
            }
            self.tc_loop_pop(le, self.ast_ref().at_const(id).span);
        }
        self.loop_depth = self.loop_depth - 1;
    }
    pub(module) fn tc_binder_nsubj(self: &Self, blid: NodeId) u32 {
        let a = self.ast_ref();
        if blid == NODE_NONE || a.at_const(blid).kind != NodeKind::NODE_INLINE_FOR {
            return 1;
        }
        let it = a.ext(blid).for_stmt.iterable;
        if a.at_const(it).kind != NodeKind::NODE_CALL {
            return 1;
        }
        let mut cl = a.at_const(it).as_data.call.callee;
        if a.at_const(cl).kind == NodeKind::NODE_MEMBER {
            cl = a.at_const(cl).as_data.member.member;
        }
        let args = a.at_const(it).as_data.call.args;
        if a.at_const(cl).kind == NodeKind::NODE_IDENTIFIER && span_is(
            self.source,
            a.at_const(cl).as_data.name.text,
            "payloads",
        ) && args.len == 1 {
            return self.tc_binder_nsubj(a.resolution(a.list(args)[0]));
        }
        return args.len;
    }

    fn tc_for_pattern(self: &mut Self, id: NodeId, elem: TypeId) {
        let pat = self.ast_ref().ext(id).for_stmt.binding;
        if self.ast_ref().at_const(pat).kind == NodeKind::NODE_IDENTIFIER || elem == TYPE_NONE {
            return;
        }
        self.check_pattern(pat, elem, 0);
        if elem == TYPE_ERROR {
            return;
        }
        if self.pat_catchall(pat) {
            return;
        }
        let mut cx = pat::PatCx::new(self.pkg(), self.ast_ref(), self.source);
        cx.add_arm(pat, 0);
        let refutable = cx.overflow || cx.wildcard_useful();
        if refutable || cx.overflow {
            let sp = self.ast_ref().at_const(pat).span;
            self.errors.emit_span(
                dc::PATTERN_MUST_MATCH_EVERY_ELEMENT,
                sp,
                format("a 'for' pattern must match every element"),
            );
            self.errors.note(format("bind the element and use 'switch' or 'if let' in the body"));
        }
    }

    // Typecheck a `for`, `inline for`, or `parallel for` loop `id`.
    // Handles compile-time reflection iteration (`fields`/`variants`/`payloads`), range loops,
    // array/slice/SoA iteration (recording `SoaForLoop`), and `IntoIterator`/`Iterator` protocol calls.
    @noinline
    fn tc_check_for(self: &mut Self, id: NodeId) {
        self.loop_depth = self.loop_depth + 1;
        let le = self.tc_loop_push(self.ast_ref().ext(id).for_stmt.label, id, false);
        let iter = self.ast_ref().ext(id).for_stmt.iterable;
        if self.ast_ref().at_const(id).kind == NodeKind::NODE_INLINE_FOR && self.ast_ref().at_const(iter).kind == NodeKind::NODE_CALL {
            let fcallee = self.ast_ref().at_const(iter).as_data.call.callee;
            let mut rbare = false;
            let rkind = self.tc_reflect_callee(self.ast, fcallee, &mut rbare);
            if rkind == 6 {
                let fsp = self.ast_ref().at_const(iter).span;
                self.errors.emit_span(
                    dc::FIELDS_V_VARIANTS_E_ONLY_VALID,
                    fsp,
                    format(
                        "Reflect::fields_of::<T>() is only valid in a struct body or struct literal; use 'Reflect::fields(&v)' in a statement",
                    ),
                );
                if le >= 0 {
                    self.tc_loop_pop(le, self.ast_ref().at_const(id).span);
                }
                self.loop_depth = self.loop_depth - 1;
                return;
            }
            if rkind >= 3 {
                let fsp = self.ast_ref().at_const(iter).span;
                if rbare {
                    let rn = if rkind == 3 {
                        "fields"
                    } else if rkind == 4 {
                        "variants"
                    } else {
                        "payloads"
                    };
                    if !self.tc_check_reflect_bare(rn, fsp) {
                        if le >= 0 {
                            self.tc_loop_pop(le, self.ast_ref().at_const(id).span);
                        }
                        self.loop_depth = self.loop_depth - 1;
                        return;
                    }
                }
                let is_vars = rkind == 4;
                let is_pay = rkind == 5;
                let fargs = self.ast_ref().at_const(iter).as_data.call.args;
                let mut owner = TYPE_NONE;
                let mut pq = TypeQualifier::TYPE_QUAL_NONE as u8;
                if is_pay {
                    let mut pok = false;
                    if fargs.len == 1 {
                        let pav = self.ast_ref().list(fargs)[0];
                        if self.ast_ref().at_const(pav).kind == NodeKind::NODE_IDENTIFIER {
                            let plid = self.ast_ref().resolution(pav);
                            self.icx.proj_obj_ok = true;
                            let pty = self.check_expr(pav);
                            self.icx.proj_obj_ok = false;
                            if plid != NODE_NONE && self.ast_ref().at_const(plid).kind == NodeKind::NODE_INLINE_FOR && pty != TYPE_NONE && self.type_at(
                                pty,
                            ).kind == TypeKind::TYPE_FIELD_PROJECTION {
                                owner = self.type_at(pty).as_data.proj.owner;
                                pq = self.type_at(pty).qualifier;
                                pok = true;
                            }
                        }
                    }
                    if !pok {
                        self.errors.emit_span(
                            dc::PAYLOADS_TAKES_VARIANTS_BINDER_ITSELF_INLINE,
                            fsp,
                            format("payloads takes the variants binder itself: 'inline for p in payloads(v)'"),
                        );
                        owner = TYPE_NONE;
                    }
                } else if fargs.len != 1 && fargs.len != 2 {
                    self.errors.emit_span(
                        dc::FIELDS_TAKES_ONE_TWO_REFERENCE_ARGUMENTS,
                        fsp,
                        format("fields takes one or two reference arguments"),
                    );
                } else {
                    let av = self.check_expr(self.ast_ref().list(fargs)[0]);
                    let ay = *self.type_at(av);
                    if ay.kind == TypeKind::TYPE_REFERENCE {
                        owner = ay.as_data.elem;
                        pq = ay.qualifier;
                    } else if !untyped(av) {
                        self.errors.emit_span(
                            dc::FIELDS_BORROWS_SUBJECT_WRITE_FIELDS_V,
                            fsp,
                            format("fields borrows its subject: write fields(&v)"),
                        );
                    }
                    if fargs.len == 2 && owner != TYPE_NONE {
                        let bv = self.check_expr(self.ast_ref().list(fargs)[1]);
                        let by = *self.type_at(bv);
                        if bv != TYPE_ERROR && (by.kind != TypeKind::TYPE_REFERENCE || by.as_data.elem != owner) {
                            self.errors.emit_span(
                                dc::SECOND_SUBJECT_MUST_REFERENCE_SAME_TYPE,
                                fsp,
                                format("the second subject must be a reference to the same type as the first"),
                            );
                            owner = TYPE_NONE;
                        }
                    }
                }
                if owner != TYPE_NONE && !is_pay {
                    let ok2 = *self.type_at(owner);
                    if is_vars {
                        if ok2.kind != TypeKind::TYPE_ENUM && ok2.kind != TypeKind::TYPE_INSTANCE && ok2.kind != TypeKind::TYPE_GENERIC {
                            self.errors.emit_span(
                                dc::VARIANTS_ITERATES_ENUM_PAYLOAD_VARIANTS_TYPE,
                                fsp,
                                format(
                                    "variants iterates an enum with payload variants (or a type parameter standing for one)",
                                ),
                            );
                            owner = TYPE_NONE;
                        }
                    } else if ok2.kind != TypeKind::TYPE_STRUCT && ok2.kind != TypeKind::TYPE_INSTANCE && ok2.kind != TypeKind::TYPE_GENERIC {
                        self.errors.emit_span(
                            dc::FIELDS_ITERATES_STRUCT_TUPLE_UNION_TYPE,
                            fsp,
                            format("fields iterates a struct, tuple, or union (or a type parameter standing for one)"),
                        );
                        owner = TYPE_NONE;
                    }
                }
                if owner != TYPE_NONE {
                    let cm9 = self.cur_module();
                    let pt = self.ast_mut().intern_type(
                        Ty {
                            kind: TYPE_FIELD_PROJECTION,
                            qualifier: pq,
                            module: cm9,
                            as_data: TyAs { proj: TyProj { owner: owner, binder: id } },
                        },
                    );
                    self.ast_mut().set_type(iter, pt);
                    self.ast_mut().set_type(id, pt);
                }
                self.proj_cbase.insert(id, self.icx.closure_depth);
                self.fields_depth = self.fields_depth + 1;
                self.check_stmt(self.ast_ref().ext(id).for_stmt.body);
                self.fields_depth = self.fields_depth - 1;
                if le >= 0 {
                    self.tc_loop_pop(le, self.ast_ref().at_const(id).span);
                }
                self.loop_depth = self.loop_depth - 1;
                return;
            }
        }
        if self.ast_ref().at_const(id).kind == NodeKind::NODE_INLINE_FOR && (self.ast_ref().at_const(iter).kind != NodeKind::NODE_RANGE || self.ast_ref().at_const(
            iter,
        ).as_data.pattern_range.start == NODE_NONE || self.ast_ref().at_const(iter).as_data.pattern_range.end == NODE_NONE) {
            let sp = self.ast_ref().at_const(iter).span;
            self.errors.emit_span(
                dc::INLINE_ITERATES_CLOSED_CONSTANT_RANGE_B,
                sp,
                format("'inline for' iterates a closed constant range ('a..b' or 'a..=b')"),
            );
        }
        let mut elem = TYPE_NONE;
        if self.ast_ref().at_const(iter).kind == NodeKind::NODE_RANGE {
            let s = self.check_expr(self.ast_ref().at_const(iter).as_data.pattern_range.start);
            let e = self.check_expr(self.ast_ref().at_const(iter).as_data.pattern_range.end);
            elem = self.range_type(iter, s, e);
            self.ast_mut().set_type(iter, elem);
        } else {
            let it = self.check_expr(iter);
            let ity = *self.type_at(it);
            let mut selem: TypeId = TYPE_NONE;
            if ity.kind == TypeKind::TYPE_ARRAY {
                elem = ity.as_data.elem;
                let mut inner = elem;
                for _d in 0..64 {
                    if self.type_at(inner).kind != TypeKind::TYPE_ARRAY {
                        break;
                    }
                    inner = self.type_at(inner).as_data.elem;
                }
                let ik = self.type_at(inner).kind;
                let owns = ik != TypeKind::TYPE_REFERENCE && ik != TypeKind::TYPE_POINTER && self.tc_type_is_free(elem);
                self.ast_mut().ext_mut(id).for_stmt.consumes = owns;
            } else if self.slice_kind(it, &mut selem) != 0 {
                elem = selem;
            } else {
                let mut soa_handled = false;
                if self.has_gen_syntax && it != TYPE_NONE && it != TYPE_ERROR {
                    let by_ref = ity.kind == TypeKind::TYPE_REFERENCE;
                    let ref_mut = by_ref && ity.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
                    let rty = self.strip(it);
                    let mut soa_elem: TypeId = TYPE_NONE;
                    let mut soa_w: TypeId = TYPE_NONE;
                    let sk = self.tc_soa_of(rty, &mut soa_elem, &mut soa_w);
                    if sk != loader::SOA_NONE && soa_elem != TYPE_NONE {
                        let is_mut = if sk == loader::SOA_SLICE {
                            false
                        } else if sk == loader::SOA_SLICE_MUT {
                            !by_ref || ref_mut
                        } else {
                            ref_mut
                        };
                        self.tc_soa_record_for(
                            SoaForLoop {
                                node: id,
                                kind: sk,
                                is_mut: is_mut,
                                by_ref: by_ref,
                                elem_ty: soa_elem,
                                w_ty: soa_w,
                                recv_ty: rty,
                            },
                        );
                        elem = soa_elem;
                        soa_handled = true;
                        let pat = self.ast_ref().ext(id).for_stmt.binding;
                        if self.ast_ref().at_const(pat).kind != NodeKind::NODE_IDENTIFIER && !self.tc_copy_marker(
                            soa_elem,
                            0,
                        ) {
                            let ty = self.type_str(soa_elem);
                            self.errors.emit_span(
                                dc::SOA_NON_COPY_ELEMENT_READ,
                                self.ast_ref().at_const(pat).span,
                                format(
                                    "cannot destructure non-Copy element '{}' by value in SoA loop; bind 'for p in ...' and access fields",
                                    ty.as_str(),
                                ),
                            );
                        }
                    }
                }
                if !soa_handled {
                    elem = self.range_instance_elem(it);
                }
            }
            if it == TYPE_ERROR {
                elem = TYPE_ERROR;
            }
            if elem == TYPE_NONE && it != TYPE_NONE {
                elem = self.iter_elem_type(id, it);
            }
            if elem == TYPE_NONE && it != TYPE_NONE {
                let sp = self.ast_ref().at_const(iter).span;
                self.errors.emit_span(
                    dc::CANNOT_ITERATE_OVER_VALUE_NEED_ARRAY,
                    sp,
                    format("cannot iterate over this value (need an array, slice, range, or an Iterator)"),
                );
            }
        }
        self.ast_mut().set_type(id, elem);
        self.tc_for_pattern(id, elem);
        let (ics, ice) = self.ast_ref().contracts_of(id);
        if ice != ics && self.ast_ref().at_const(iter).kind != NodeKind::NODE_RANGE {
            let sp = self.ast_ref().at_const(iter).span;
            self.errors.emit_span(
                dc::INVARIANT_LOOP_NOT_SUPPORTED,
                sp,
                format(
                    "a loop's 'invariant' or 'decreases' needs a 'while', a 'loop' or a 'for' over a range written in place",
                ),
            );
        }
        self.tc_contracts(id, TYPE_NONE);
        self.check_stmt(self.ast_ref().ext(id).for_stmt.body);
        if le >= 0 {
            self.tc_loop_pop(le, self.ast_ref().at_const(id).span);
        }
        self.loop_depth = self.loop_depth - 1;
    }
    pub(module) fn check_stmt(self: &mut Self, id: NodeId) {
        if id == NODE_NONE {
            return;
        }
        let nk = self.ast_ref().at_const(id).kind;
        let (gs, ge) = if nk == NodeKind::NODE_LET || nk == NodeKind::NODE_EXPRESSION_STATEMENT {
            self.ast_ref().contracts_of(id)
        } else {
            (0u32, 0u32)
        };
        if ge == gs {
            self.check_stmt_i(id);
            return;
        }
        let ok = (!self.tc_in_ghost_fn()) as u32;
        self.ghost += 1;
        self.old_ok += ok;
        self.check_stmt_i(id);
        self.old_ok -= ok;
        self.ghost -= 1;
        if nk == NodeKind::NODE_LET {
            let nm = self.ast_ref().at_const(id).as_data.let_stmt.name;
            let mut t = self.ast_ref().type_of(id);
            if self.ast_ref().at_const(nm).kind == NodeKind::NODE_PATTERN_TUPLE {
                t = self.ast_ref().type_of(nm);
            }
            if t != TYPE_NONE && !untyped(t) && !self.tc_copy_marker(t, 0) {
                let ty = self.type_str(t);
                self.errors.emit_span(
                    dc::GHOST_VALUE_DROPS,
                    self.ast_ref().at_const(id).span,
                    format("a ghost variable's type must be 'Copy': '{}' is not", ty.as_str()),
                );
            }
            return;
        }
        let asg = self.ast_ref().at_const(id).as_data.single.value;
        let mut root = self.ast_ref().at_const(asg).as_data.binary.left;
        if self.ast_ref().at_const(root).kind == NodeKind::NODE_UNARY && self.ast_ref().at_const(root).as_unary().op == tok::TokenType::Unsafe {
            root = self.ast_ref().at_const(root).as_data.unary.operand;
        }
        for _k in 0..64 {
            let rk = self.ast_ref().at_const(root).kind;
            if rk == NodeKind::NODE_MEMBER && !self.ast_ref().at_const(root).as_member().path {
                let d = self.ast_ref().resolution_def(self.ast_ref().at_const(root).as_data.member.member);
                if d.node != NODE_NONE && self.mod_ast_ref(d.module).is_ghost_field(d.node) {
                    return;
                }
                root = self.ast_ref().at_const(root).as_data.member.object;
            } else if rk == NodeKind::NODE_INDEX {
                root = self.ast_ref().at_const(root).as_data.index.object;
            } else {
                break;
            }
        }
        if self.ast_ref().at_const(root).kind != NodeKind::NODE_IDENTIFIER || !self.tc_ghost_decl(
            self.ast_ref().resolution_def(root),
        ) {
            self.errors.emit_span(
                dc::GHOST_WRITE_TARGET,
                self.ast_ref().at_const(asg).span,
                format("a 'ghost' assignment writes only a ghost variable ('ghost let')"),
            );
        }
    }

    fn resolve_calc_unfold(self: &mut Self, target: NodeId) DefId {
        let n = self.ast_ref().at_const(target);
        if n.kind == NodeKind::NODE_IDENTIFIER {
            let d = self.ast_ref().resolution_def(target);
            if d.node != NODE_NONE {
                return d;
            }
        } else if n.kind == NodeKind::NODE_MEMBER && n.as_member().path {
            let mem = n.as_data.member.member;
            let d = self.ast_ref().resolution_def(mem);
            if d.node != NODE_NONE {
                return d;
            }
            let d2 = self.ast_ref().resolution_def(target);
            if d2.node != NODE_NONE {
                return d2;
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    fn check_calc_block(self: &mut Self, id: NodeId, cs: u32) {
        let stmts = self.ast_ref().at_const(id).as_data.block.statements;
        let ok = (!self.tc_in_ghost_fn()) as u32;
        self.ghost += 1;
        self.ghost_blk += 1;
        self.old_ok += ok;
        let saved_lf = self.loop_floor;
        self.loop_floor = self.nloops;
        let e0 = self.ast_ref().contracts.at(cs as usize).expr;
        let mut prev_expr = e0;
        let mut prev_ty = self.tc_unpat(e0, self.check_expr(e0));
        let mut dir: i32 = 0;
        for i in 0..stmts.len {
            let sid = self.ast_ref().list(stmts)[i as usize];
            let (scs, sce) = self.ast_ref().contracts_of(sid);
            if sce <= scs {
                continue;
            }
            let sc = *self.ast_ref().contracts.at(scs as usize);
            let op = calc_step_op(sc.kind);
            let hint = calc_step_hint(sc.kind);
            let step_sp = tok::Span { start: sc.at, end: self.ast_ref().at_const(sc.expr).span.end };
            if (op == CALC_OP_LE || op == CALC_OP_LT) && dir < 0 || (op == CALC_OP_GE || op == CALC_OP_GT) && dir > 0 {
                self.errors.emit_span(
                    dc::MISMATCHED_TYPES_EXPECTED_FOUND,
                    step_sp,
                    format("cannot mix '<'/'<=' and '>'/'>=' in the same 'calc' block"),
                );
            } else if op == CALC_OP_LE || op == CALC_OP_LT {
                dir = 1;
            } else if op == CALC_OP_GE || op == CALC_OP_GT {
                dir = -1;
            }
            let jstmts = self.ast_ref().at_const(sid).as_data.block.statements;
            for j in 0..jstmts.len {
                let js = self.ast_ref().list(jstmts)[j as usize];
                self.check_stmt(js);
            }
            if hint == CALC_HINT_UNFOLD && sc.binder != NODE_NONE {
                let ud = self.resolve_calc_unfold(sc.binder);
                let mut is_spec = false;
                if ud.node != NODE_NONE && (ud.node & NODE_BODY) == 0 {
                    if self.mod_ast_ref(ud.module).valid(ud.node) && self.mod_ast_ref(ud.module).at_const(ud.node).kind == NodeKind::NODE_FUNCTION {
                        is_spec = self.mod_ast_ref(ud.module).ext(ud.node).function.is_spec();
                    }
                }
                if !is_spec {
                    self.errors.emit_span(
                        dc::MISMATCHED_TYPES_EXPECTED_FOUND,
                        self.ast_ref().at_const(sc.binder).span,
                        format("'unfold' in a 'calc' step requires a 'spec fn'"),
                    );
                } else {
                    self.ast_mut().set_resolution_def(sc.binder, ud);
                }
            }
            let ei = sc.expr;
            let rwant = if prev_ty != TYPE_NONE && !untyped(prev_ty) && (self.is_int(prev_ty) || bt_is_float(
                self.bt_of(prev_ty),
            )) {
                prev_ty
            } else {
                TYPE_NONE
            };
            let cur_ty = self.tc_unpat(ei, self.check_expr_w(ei, rwant));
            let ls = self.tc_strip_refs(prev_ty);
            let rs = self.tc_strip_refs(cur_ty);
            if ls != TYPE_NONE && rs != TYPE_NONE && !untyped(ls) && !untyped(rs) {
                let ord = op != CALC_OP_EQ;
                let li = self.is_int(ls);
                let ri = self.is_int(rs);
                let lf = bt_is_float(self.bt_of(ls));
                let rf = bt_is_float(self.bt_of(rs));
                if li && ri {
                    let lbt = self.bt_of(ls);
                    let rbt = self.bt_of(rs);
                    let both_spec = (lbt == BuiltinType::BT_INT || lbt == BuiltinType::BT_NAT) && (rbt == BuiltinType::BT_INT || rbt == BuiltinType::BT_NAT);
                    if ls != rs && !both_spec && !self.compatible(ls, ei) && !self.compatible(rs, prev_expr) {
                        self.err_mismatch(ei, prev_ty);
                    }
                } else if lf && rf {
                    if ls != rs {
                        self.err_mismatch(ei, prev_ty);
                    }
                } else if ord {
                    self.errors.emit_span(
                        dc::MISMATCHED_TYPES_EXPECTED_FOUND,
                        step_sp,
                        format("ordering operator in 'calc' requires numeric operands"),
                    );
                } else if ls != rs && !self.compatible(ls, ei) && !self.compatible(rs, prev_expr) {
                    self.err_mismatch(ei, prev_ty);
                }
            }
            prev_expr = ei;
            prev_ty = cur_ty;
        }
        self.loop_floor = saved_lf;
        self.old_ok -= ok;
        self.ghost_blk -= 1;
        self.ghost -= 1;
    }

    // Core statement typechecking dispatcher for `id`.
    // Yields on `wl_yield` for cooperative cross-module writes, maintains ghost/loop/defer/return
    // contexts, checks `let` bindings (including tuple patterns and `SIMP_LET` lint candidates),
    // `calc` proof blocks, `launch`/`select`, inline `asm`, and control-flow statements.
    fn check_stmt_i(self: &mut Self, id: NodeId) {
        self.ast_mut().wl_yield();
        let nk = self.ast_ref().at_const(id).kind;
        switch nk {
            NODE_STATIC_ASSERT => {
                self.check_static_assert(id);
            },
            NODE_BLOCK => {
                let stmts = self.ast_ref().at_const(id).as_data.block.statements;
                let (cs, ce) = self.ast_ref().contracts_of(id);
                if ce > cs && self.ast_ref().contracts.at(cs as usize).kind == CT_CALC {
                    self.check_calc_block(id, cs);
                    return;
                }
                let g = (ce > cs) as u32;
                let ok = g & (!self.tc_in_ghost_fn()) as u32;
                self.ghost += g;
                self.ghost_blk += g;
                self.old_ok += ok;
                let saved_lf = self.loop_floor;
                if g != 0 {
                    self.loop_floor = self.nloops;
                }
                let mut diverged = false;
                for i in 0..stmts.len {
                    let sid = self.ast_ref().list(stmts)[i as usize];
                    let sk = self.ast_ref().at_const(sid).kind;
                    if diverged && sk != NodeKind::NODE_STATIC_ASSERT {
                        let ssp = self.ast_ref().at_const(sid).span;
                        self.errors.warn_span(dc::UNREACHABLE_STATEMENT, ssp, format("unreachable statement"));
                        diverged = false;
                    }
                    self.check_stmt(sid);
                    if self.lint && !diverged && !self.ast_ref().bc_cut_at(sid, self.ast_ref().at_const(sid).span) {
                        diverged = self.stmt_diverges(sid, 0);
                    }
                }
                self.loop_floor = saved_lf;
                self.old_ok -= ok;
                self.ghost_blk -= g;
                self.ghost -= g;
                if g != 0 {
                    self.tc_contracts(id, TYPE_NONE);
                }
            },
            NODE_LET => {
                let nm = self.ast_ref().at_const(id).as_data.let_stmt.name;
                if self.ast_ref().at_const(nm).kind == NodeKind::NODE_PATTERN_TUPLE {
                    self.check_tuple_let(id);
                    return;
                }
                let tyn = self.ast_ref().at_const(id).as_data.let_stmt.ty;
                let value = self.ast_ref().at_const(id).as_data.let_stmt.value;
                let mut annotated = tyn != NODE_NONE;
                let valued = value != NODE_NONE;
                let mut solved = false;
                let mut declared = TYPE_NONE;
                if self.dfr_again {
                    if let Some(t) = self.dfr_ann.get(&id) {
                        declared = *t;
                        annotated = true;
                        solved = true;
                    }
                }
                if annotated && !solved {
                    let odw = replace(&mut self.dfr_wild, id);
                    declared = self.resolve_type(tyn);
                    self.dfr_wild = odw;
                }
                let ne = self.errors.errors.len();
                let fm = self.lt_env.len();
                if annotated {
                    self.tc_frame_push(value, self.cur_module(), tyn, NODE_NONE, NODE_NONE, -1);
                } else if valued && self.ast_ref().at_const(self.ast_ref().peel(value, true)).kind == NodeKind::NODE_STRUCT_INITIALIZER {
                    self.lt_pend.push(LtPend { decl: id, owner: NODE_NONE, m: 0 });
                    self.tc_frame_pend(value, (self.lt_pend.len() - 1) as i32);
                }
                if valued {
                    let odl = replace(&mut self.dfr_let, pick(annotated, NODE_NONE, id));
                    self.check_expr_w(value, declared);
                    self.dfr_let = odl;
                }
                let mut binding = TYPE_NONE;
                if annotated {
                    if valued && !self.compatible(declared, value) {
                        if solved {
                            self.err_mismatch(value, declared);
                        } else {
                            self.err_mismatch_ann(value, declared, self.cur_module(), tyn);
                        }
                    }
                    binding = declared;
                } else if valued {
                    binding = self.ast_ref().type_of(value);
                    let semi = pick(!untyped(binding) && self.is_void_type(binding), self.tc_semi_tail(value), 0);
                    if semi != 0 {
                        self.err_semi_tail(semi);
                        binding = TYPE_ERROR;
                    }
                    if !untyped(binding) && !self.type_at(binding).fn_sig() && self.tc_generic_fn_named(value).node != NODE_NONE {
                        let sp = self.ast_ref().at_const(value).span;
                        self.errors.emit_span(
                            dc::CANNOT_INFER_TYPE_GENERIC_FUNCTION_USED,
                            sp,
                            format(
                                "cannot infer the type of a generic function used as a value; annotate the binding with its signature, e.g. 'let f: fn(i32) i32 = ..'",
                            ),
                        );
                        binding = TYPE_NONE;
                    }
                } else {
                    let sp = self.name_span(nm);
                    self.errors.emit_span(
                        dc::CANNOT_INFER_TYPE,
                        sp,
                        format("cannot infer type of '{}'", diag::span_str(self.source, sp.start, sp.end)),
                    );
                }
                self.lt_env.truncate(fm);
                self.ast_mut().set_type(id, binding);
                if !annotated && self.errors.errors.len() == ne {
                    self.tc_no_held_reg(nm, binding);
                }
                if annotated && !valued {
                    let bk = self.type_at(binding).kind;
                    if bk != TypeKind::TYPE_POINTER && bk != TypeKind::TYPE_REFERENCE && self.tc_type_is_free(binding) {
                        let sp = self.name_span(nm);
                        self.errors.emit_span(
                            dc::FREE_TYPED_BINDING_MUST_INITIALIZED_WHEN,
                            sp,
                            format("a Free-typed binding must be initialized when declared (it is freed at scope exit)"),
                        );
                    }
                }
            },
            NODE_CONST => {
                let declared = self.resolve_type(self.ast_ref().at_const(id).as_data.const_def.ty);
                self.check_const_decl(id, declared);
                self.ast_mut().set_type(id, declared);
            },
            NODE_RETURN => {
                self.check_return(id);
            },
            NODE_DEFER | NODE_EXPRESSION_STATEMENT => {
                if nk == NodeKind::NODE_DEFER && self.ast_ref().at_const(id).as_data.single.mode != DEFER_ALWAYS {
                    let mut fnret: TypeId = TYPE_NONE;
                    if self.icx.current_returns.len == 1 {
                        let r0 = self.ast_ref().list(self.icx.current_returns)[0];
                        fnret = self.resolve_type(self.ast_ref().slot_type_node(r0));
                    }
                    let frs = pick(fnret != TYPE_NONE, self.strip(fnret), TYPE_NONE);
                    let mut fa = Tys8 {};
                    let is_opt = frs != TYPE_NONE && self.prelude_instance_args_hit(frs, self.ph_option, &mut fa[0], 2) >= 0;
                    let is_res = !is_opt && frs != TYPE_NONE && self.prelude_instance_args_hit(
                        frs,
                        self.ph_result,
                        &mut fa[0],
                        2,
                    ) >= 0;
                    if !is_opt && !is_res {
                        self.errors.emit_span(
                            dc::RESULT_REQUIRES_FUNCTION_RETURN_RESULT,
                            self.ast_ref().at_const(id).span,
                            format("'defer(ok)' and 'defer(err)' require a function returning 'Result' or 'Option'"),
                        );
                    }
                }
                let v = self.ast_ref().at_const(id).as_data.single.value;
                let mok = replace(&mut self.icx.mret_ok, self.unsafe_core(v));
                let osm = replace(&mut self.icx.stmt_match, v);
                let osc = replace(&mut self.stmt_call, pick(nk == NodeKind::NODE_EXPRESSION_STATEMENT, v, NODE_NONE));
                let is_stmt_no_semi = nk == NodeKind::NODE_EXPRESSION_STATEMENT && !self.ast_ref().at_const(id).as_single().semi;
                let osub = replace(&mut self.stmt_unsafe_blk, pick(is_stmt_no_semi, v, NODE_NONE));
                let _es = self.check_expr(v);
                self.stmt_unsafe_blk = osub;
                self.stmt_call = osc;
                self.icx.stmt_match = osm;
                self.icx.mret_ok = mok;
            },
            NODE_ASM => {
                self.tc_check_asm(id);
            },
            NODE_IF => {
                self.check_if_stmt(id);
            },
            NODE_WHILE => {
                self.tc_check_while(id);
            },
            NODE_FOR | NODE_INLINE_FOR => {
                self.tc_check_for(id);
            },
            NODE_BREAK | NODE_CONTINUE => {
                let lb = self.ast_ref().at_const(id).as_data.flow.label;
                let le = self.tc_find_loop(lb);
                if le < 0 {
                    let sp = self.ast_ref().at_const(id).span;
                    if lb.end > lb.start {
                        self.errors.emit_span(
                            dc::NO_ENCLOSING_LOOP_LABELED,
                            sp,
                            format("no enclosing loop is labeled {}", diag::span_str(self.source, lb.start, lb.end)),
                        );
                    } else {
                        let w = pick(nk == NodeKind::NODE_BREAK, "break", "continue");
                        self.errors.emit_span(dc::OUTSIDE_LOOP, sp, format("'{}' outside of a loop", w));
                    }
                    let fv = self.ast_ref().at_const(id).as_data.flow.value;
                    if fv != NODE_NONE {
                        self.check_expr(fv);
                    }
                    return;
                }
                let lnode = self.loop_stack[le as usize].node;
                self.ast_mut().set_resolution(id, lnode);
                self.tc_note_resolution(id, lnode);
                if self.ast_ref().at_const(self.loop_stack[le as usize].node).kind == NodeKind::NODE_INLINE_FOR {
                    let sp2 = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::BREAK_CONTINUE_CANNOT_TARGET_INLINE_BODY,
                        sp2,
                        format("'break' and 'continue' cannot target an 'inline for' (its body is unrolled)"),
                    );
                }
                if nk != NodeKind::NODE_BREAK {
                    return;
                }
                let fv = self.ast_ref().at_const(id).as_data.flow.value;
                if fv == NODE_NONE {
                    self.loop_stack[le as usize].saw_bare = true;
                    return;
                }
                let vt = self.check_expr_w(fv, self.loop_stack[le as usize].break_ty);
                let sp = self.ast_ref().at_const(id).span;
                if !self.loop_stack[le as usize].value_loop {
                    self.errors.emit_span(
                        dc::BREAK_CAN_ONLY_CARRY_VALUE_INSIDE,
                        sp,
                        format("'break' can only carry a value inside a 'loop' expression"),
                    );
                } else if self.loop_stack[le as usize].break_ty == TYPE_NONE {
                    self.loop_stack[le as usize].break_ty = vt;
                } else if !self.compatible(self.loop_stack[le as usize].break_ty, fv) {
                    self.err_mismatch(fv, self.loop_stack[le as usize].break_ty);
                }
                self.loop_stack[le as usize].saw_value = true;
            },
            _ => {},
        }
    }

    fn check_pattern(self: &mut Self, id: NodeId, expected: TypeId, mode: i32) {
        if id == NODE_NONE {
            return;
        }
        self.check_pattern_inner(id, expected, mode);
        let k = self.ast_ref().at_const(id).kind;
        if mode == 0 && (k == NodeKind::NODE_PATTERN_STRUCT || k == NodeKind::NODE_PATTERN_TUPLE) && expected != TYPE_NONE && self.type_at(
            expected,
        ).kind != TypeKind::TYPE_REFERENCE {
            let mut om: ModuleId = 0;
            let mut od = NODE_NONE;
            let fe = if self.aggregate_decl(expected, &mut om, &mut od) {
                self.tc_free_extend(om, od)
            } else {
                DefId { module: 0, node: NODE_NONE }
            };
            if fe.node != NODE_NONE && !self.pkg().modules[fe.module as usize].prelude && self.tc_pattern_moves(id, 0) {
                self.errors.emit_span(
                    dc::CANNOT_MOVE_PART_OUT_VALUE_WHOSE,
                    self.ast_ref().at_const(id).span,
                    format(
                        "cannot move a part out of a value whose type implements Free: its 'free' would not run; bind by reference or move the whole value",
                    ),
                );
            }
        }
    }

    fn tc_pattern_moves(self: &mut Self, id: NodeId, depth: i32) bool {
        if id == NODE_NONE || depth > 16 {
            return false;
        }
        let n = *self.ast_ref().at_const(id);
        if n.kind == NodeKind::NODE_IDENTIFIER {
            let d = self.ast_ref().resolution_def(id);
            if d.node != NODE_NONE {
                let dk = self.mod_ast_ref(d.module).at_const(d.node).kind;
                if dk == NodeKind::NODE_VARIANT || dk == NodeKind::NODE_CONST {
                    return false;
                }
            }
            return self.tc_type_is_free(self.ast_ref().type_of(id));
        }
        if n.kind != NodeKind::NODE_PATTERN_STRUCT && n.kind != NodeKind::NODE_PATTERN_TUPLE && n.kind != NodeKind::NODE_PATTERN_SLICE && n.kind != NodeKind::NODE_PATTERN_FIELD && n.kind != NodeKind::NODE_PATTERN_NAME {
            return false;
        }
        if n.kind == NodeKind::NODE_PATTERN_NAME && self.tc_type_is_free(self.ast_ref().type_of(id)) {
            return true;
        }
        let cs = n.as_data.pattern.children;
        if n.kind == NodeKind::NODE_PATTERN_FIELD && cs.len == 0 {
            let fd = self.ast_ref().resolution_def(n.as_data.pattern.name);
            return fd.node != NODE_NONE && self.tc_type_is_free(self.decl_type_in(fd.module, fd.node));
        }
        for i in 0..cs.len {
            if self.tc_pattern_moves(self.ast_ref().list(cs)[i as usize], depth + 1) {
                return true;
            }
        }
        return false;
    }

    fn tc_find_concrete_conf(
        self: &mut Self,
        base: TypeId,
        iface: DefId,
        imod: &mut ModuleId,
        ea: &mut Tys8,
        en: &mut i32,
    ) NodeId {
        if base == TYPE_NONE || base == TYPE_ERROR || iface.node == NODE_NONE {
            return NODE_NONE;
        }
        let y = *self.type_at(base);
        let mut tmod: ModuleId = 0;
        let mut tdecl = NODE_NONE;
        let mut iargs = Tys8 {};
        let mut in2: i32 = 0;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            tmod = y.module;
            tdecl = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE || y.is_vec() {
            let mut inst = TyInstance {};
            let _ = self.ast_ref().targs_of(base, &mut inst);
            tmod = inst.module;
            tdecl = inst.decl;
            while in2 < inst.n as i32 && in2 < 8 {
                iargs[in2 as usize] = inst.args[in2 as usize];
                in2 += 1;
            }
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            tmod = self.pkg().core_module;
            tdecl = self.pkg().builtin_decl(y.builtin());
        } else {
            return NODE_NONE;
        }
        if tdecl == NODE_NONE {
            return NODE_NONE;
        }
        let mut k: i32 = 0;
        while k < TC_MAX_CANDIDATES as i32 {
            let mut m2: ModuleId = 0;
            let mut ea2 = Tys8 {};
            let mut en2: i32 = 0;
            let nx = self.tc_conform_ext_args(
                tmod,
                tdecl,
                iface,
                &iargs,
                in2,
                base,
                EMPTY_TYS.as_slice()[0..0],
                k,
                &mut m2,
                &mut ea2,
                &mut en2,
            );
            if nx == NODE_NONE {
                break;
            }
            if self.ext_bounds_hold(m2, nx, &ea2, en2, 1) {
                *imod = m2;
                *ea = ea2;
                *en = en2;
                return nx;
            }
            k += 1;
        }
        return NODE_NONE;
    }

    fn tc_resolve_seq_index(self: &mut Self, base: TypeId, out: &mut SeqPatUse) bool {
        if untyped(base) {
            return false;
        }
        let h_idx = self.pkg().prelude_lookup("Index", true);
        let h_len = self.pkg().prelude_lookup("Len", true);
        if h_idx.node == NODE_NONE || h_len.node == NODE_NONE {
            return false;
        }
        let idx_iface = DefId { module: h_idx.mid, node: h_idx.node };
        let len_iface = DefId { module: h_len.mid, node: h_len.node };
        let range_ty = self.prelude_range_type(Ast::builtin(BuiltinType::BT_USIZE));
        let by = *self.type_at(base);
        if by.kind == TypeKind::TYPE_GENERIC {
            let mut bs = BoundArr8 {};
            let nb = self.collect_param_bounds_full(by.module, by.as_data.decl, &mut bs);
            let mut len_md = DefId { module: 0, node: NODE_NONE };
            let mut index_md = DefId { module: 0, node: NODE_NONE };
            let mut range_md = DefId { module: 0, node: NODE_NONE };
            let mut ga = Tys8 {};
            let mut gn: i32 = -1;
            for b in 0..nb {
                let bi = bs[b as usize].iface;
                if len_md.node == NODE_NONE {
                    let lm = self.find_interface_method(bi.module, bi.node, "len", 0);
                    if lm.node != NODE_NONE {
                        let li = DefId {
                            module: lm.module,
                            node: self.enclosing(lm.module, lm.node, NodeKind::NODE_INTERFACE),
                        };
                        if li.module == len_iface.module && li.node == len_iface.node {
                            len_md = lm;
                        }
                    }
                }
                if index_md.node == NODE_NONE {
                    let im = self.find_interface_method(bi.module, bi.node, "index", 0);
                    let rm = self.find_interface_method(bi.module, bi.node, "index_range", 0);
                    if im.node != NODE_NONE && rm.node != NODE_NONE {
                        let ii = DefId {
                            module: im.module,
                            node: self.enclosing(im.module, im.node, NodeKind::NODE_INTERFACE),
                        };
                        if ii.module == idx_iface.module && ii.node == idx_iface.node {
                            let n2 = self.tc_super_args(
                                bi,
                                bs[b as usize].args.as_slice()[0..bs[b as usize].n as usize],
                                base,
                                idx_iface,
                                &mut ga,
                                0,
                            );
                            if n2 == 2 {
                                index_md = im;
                                range_md = rm;
                                gn = n2;
                            }
                        }
                    }
                }
            }
            if len_md.node == NODE_NONE || index_md.node == NODE_NONE || range_md.node == NODE_NONE || gn != 2 {
                return false;
            }
            let bc = self.ast_mut().intern_dyn(
                idx_iface.module,
                idx_iface.node,
                ga.as_slice()[0..2],
                TypeQualifier::TYPE_QUAL_NONE as u8,
            );
            *out = SeqPatUse {
                node: NODE_NONE,
                recv_ty: base,
                elem_ty: ga[0],
                rest_ty: ga[1],
                range_ty: range_ty,
                index_bc: bc,
                len_md: len_md,
                index_md: index_md,
                range_md: range_md,
            };
            return true;
        }
        let mut lmod: ModuleId = 0;
        let mut lea = Tys8 {};
        let mut len_n: i32 = 0;
        let lext = self.tc_find_concrete_conf(base, len_iface, &mut lmod, &mut lea, &mut len_n);
        let len_md = if lext != NODE_NONE {
            self.tc_ext_method(DefId { module: lmod, node: lext }, "len")
        } else {
            self.tc_blanket_iface_method(base, len_iface, "len")
        };
        if len_md.node == NODE_NONE {
            return false;
        }
        let mut imod: ModuleId = 0;
        let mut iea = Tys8 {};
        let mut ien: i32 = 0;
        let iext = self.tc_find_concrete_conf(base, idx_iface, &mut imod, &mut iea, &mut ien);
        if iext == NODE_NONE {
            return false;
        }
        let index_md = self.tc_ext_method(DefId { module: imod, node: iext }, "index");
        let range_md = self.tc_ext_method(DefId { module: imod, node: iext }, "index_range");
        if index_md.node == NODE_NONE || range_md.node == NODE_NONE {
            return false;
        }
        let itn = self.mod_ast_ref(imod).ext(iext).extend_def.interface_type;
        let mut ca = Tys8 {};
        let cn = self.tc_path_args(imod, itn, idx_iface, &mut ca) as i32;
        if cn != 2 {
            return false;
        }
        let gens = self.mod_ast_ref(imod).ext(iext).extend_def.generics;
        let mut ps = Defs8 {};
        let mut pa = Tys8 {};
        let mut np: i32 = 0;
        while np < ien && np as u32 < gens.len && np < 7 {
            ps[np as usize] = DefId { module: imod, node: self.mod_ast_ref(imod).list(gens)[np as usize] };
            pa[np as usize] = iea[np as usize];
            np += 1;
        }
        ps[np as usize] = idx_iface;
        pa[np as usize] = base;
        np += 1;
        let elem_ty = self.subst_nested(ca[0], &ps[0], &pa[0], np);
        let rest_ty = self.subst_nested(ca[1], &ps[0], &pa[0], np);
        if untyped(elem_ty) || untyped(rest_ty) {
            return false;
        }
        self.tc_mark_method_used(len_md);
        self.tc_mark_method_used(index_md);
        self.tc_mark_method_used(range_md);
        *out = SeqPatUse {
            node: NODE_NONE,
            recv_ty: base,
            elem_ty: elem_ty,
            rest_ty: rest_ty,
            range_ty: range_ty,
            index_bc: TYPE_NONE,
            len_md: len_md,
            index_md: index_md,
            range_md: range_md,
        };
        return true;
    }

    fn tc_resolve_match_view(self: &mut Self, base: TypeId, out: &mut MatchViewUse) bool {
        if untyped(base) {
            return false;
        }
        let h_mv = self.pkg().prelude_lookup("MatchView", true);
        if h_mv.node == NODE_NONE {
            return false;
        }
        let mv_iface = DefId { module: h_mv.mid, node: h_mv.node };
        let ad = self.tc_find_assoc_decl(mv_iface, "View", 0);
        let vm = self.find_interface_method(mv_iface.module, mv_iface.node, "view", 0);
        if ad.node == NODE_NONE || vm.node == NODE_NONE {
            return false;
        }
        let by = *self.type_at(base);
        if by.kind == TypeKind::TYPE_GENERIC {
            if !self.tc_param_entails(by.module, by.as_data.decl, mv_iface, EMPTY_TYS.as_slice()[0..0]) {
                return false;
            }
            let mut ba = Tys8 {};
            ba[0] = base;
            let view_ty = self.tc_assoc_make(ad.module, ad.node, ba.as_slice()[0..1]);
            if untyped(view_ty) {
                return false;
            }
            *out = MatchViewUse { node: NODE_NONE, recv_ty: base, view_ty: view_ty, view_md: vm };
            return true;
        }
        let mut mmod: ModuleId = 0;
        let mut mea = Tys8 {};
        let mut men: i32 = 0;
        let mext = self.tc_find_concrete_conf(base, mv_iface, &mut mmod, &mut mea, &mut men);
        if mext == NODE_NONE {
            return false;
        }
        let view_md = self.tc_ext_method(DefId { module: mmod, node: mext }, "view");
        let mut ba2 = Tys8 {};
        ba2[0] = base;
        let view_ty = self.tc_assoc_norm(ad.module, ad.node, ba2.as_slice()[0..1]);
        if view_md.node == NODE_NONE || untyped(view_ty) {
            return false;
        }
        self.tc_mark_method_used(view_md);
        *out = MatchViewUse { node: NODE_NONE, recv_ty: base, view_ty: view_ty, view_md: view_md };
        return true;
    }

    fn tc_pat_needs_view(self: &mut Self, pid: NodeId, base: TypeId, view_ty: TypeId) i32 {
        if pid == NODE_NONE {
            return 0;
        }
        let n = *self.ast_ref().at_const(pid);
        if n.kind == NodeKind::NODE_PATTERN_WILDCARD || n.kind == NodeKind::NODE_IDENTIFIER {
            return 0;
        }
        if n.kind == NodeKind::NODE_PATTERN_OR {
            let cs = n.as_data.pattern.children;
            let mut saw_direct = false;
            for i in 0..cs.len {
                let r = self.tc_pat_needs_view(self.ast_ref().list(cs)[i as usize], base, view_ty);
                if r > 0 {
                    return 1;
                }
                if r < 0 {
                    saw_direct = true;
                }
            }
            return pick(saw_direct, -1, 0);
        }
        let mut bmod: ModuleId = 0;
        let mut bdecl = NODE_NONE;
        let bagg = self.aggregate_decl(base, &mut bmod, &mut bdecl);
        let base_is_enum = bagg && self.mod_ast_ref(bmod).at_const(bdecl).kind == NodeKind::NODE_ENUM;
        let base_is_struct = bagg && self.mod_ast_ref(bmod).at_const(bdecl).kind == NodeKind::NODE_STRUCT;
        if n.kind == NodeKind::NODE_PATTERN_NAME {
            if n.as_data.pattern.children.len != 0 {
                return self.tc_pat_needs_view(self.ast_ref().list(n.as_data.pattern.children)[0], base, view_ty);
            }
            let name_id = n.as_data.pattern.name;
            if base_is_enum {
                let v = self.find_member(bmod, bdecl, self.name_span(name_id));
                if v != NODE_NONE && self.mod_ast_ref(bmod).at_const(v).kind == NodeKind::NODE_VARIANT && self.mod_ast_ref(
                    bmod,
                ).at_const(v).as_data.variant.payload.len == 0 {
                    return -1;
                }
            }
            let mut vmod: ModuleId = 0;
            let mut vdecl = NODE_NONE;
            if self.aggregate_decl(self.strip(view_ty), &mut vmod, &mut vdecl) && self.mod_ast_ref(vmod).at_const(vdecl).kind == NodeKind::NODE_ENUM {
                let v = self.find_member(vmod, vdecl, self.name_span(name_id));
                if v != NODE_NONE && self.mod_ast_ref(vmod).at_const(v).kind == NodeKind::NODE_VARIANT && self.mod_ast_ref(
                    vmod,
                ).at_const(v).as_data.variant.payload.len == 0 {
                    return 1;
                }
            }
            return 0;
        }
        if n.kind == NodeKind::NODE_PATTERN_STRUCT {
            let name_id = n.as_data.pattern.name;
            if base_is_enum && name_id != NODE_NONE {
                let v = self.find_member(bmod, bdecl, self.name_span(name_id));
                if v != NODE_NONE && self.mod_ast_ref(bmod).at_const(v).kind == NodeKind::NODE_VARIANT {
                    return -1;
                }
            }
            if base_is_struct {
                if name_id == NODE_NONE {
                    return -1;
                }
                let bn = self.mod_ast_ref(bmod).at_const(self.mod_ast_ref(bmod).ext_name(bdecl)).as_data.name.text;
                if spans_eq2(self.source, self.name_span(name_id), self.mod_src(bmod), bn) {
                    return -1;
                }
            }
            return 1;
        }
        if n.kind == NodeKind::NODE_PATTERN_TUPLE {
            let pd = n.as_data.pattern;
            if pd.name == NODE_NONE && pd.children.len == 1 {
                return self.tc_pat_needs_view(self.ast_ref().list(pd.children)[0], base, view_ty);
            }
            if pd.name != NODE_NONE {
                if base_is_enum {
                    let v = self.find_member(bmod, bdecl, self.name_span(pd.name));
                    if v != NODE_NONE && self.mod_ast_ref(bmod).at_const(v).kind == NodeKind::NODE_VARIANT {
                        return -1;
                    }
                }
                return 1;
            }
            let mut ta = Tys8 {};
            if self.tuple_args_of(base, &mut ta[0], 8) > 0 {
                return -1;
            }
            return 1;
        }
        if n.kind == NodeKind::NODE_PATTERN_SLICE {
            if self.type_at(base).kind == TypeKind::TYPE_ARRAY {
                return -1;
            }
            let mut spu = SeqPatUse {};
            if self.tc_resolve_seq_index(base, &mut spu) {
                return -1;
            }
            return 1;
        }
        if n.kind == NodeKind::NODE_PATTERN_LITERAL {
            let e = n.as_data.single.value;
            let en = *self.ast_ref().at_const(e);
            if en.kind == NodeKind::NODE_MEMBER {
                let mut hd = DefId { module: 0, node: NODE_NONE };
                let vp = self.tc_value_path(self.cur_module(), e, &mut hd);
                if vp.node != NODE_NONE && self.mod_ast_ref(vp.module).at_const(vp.node).kind == NodeKind::NODE_VARIANT {
                    if base_is_enum && vp.module == bmod && self.enclosing(vp.module, vp.node, NodeKind::NODE_ENUM) == bdecl {
                        return -1;
                    }
                    return 1;
                }
            }
            let bk = self.type_at(base).kind;
            if bk == TypeKind::TYPE_BUILTIN || bagg && bmod == self.ph_str.mid && bdecl == self.ph_str.node {
                return -1;
            }
            return 1;
        }
        if n.kind == NodeKind::NODE_PATTERN_RANGE {
            if self.type_at(base).kind == TypeKind::TYPE_BUILTIN {
                return -1;
            }
            return 1;
        }
        return 0;
    }

    // Recursively typecheck pattern `id` against scrutinee type `expected` (`mode` tracks by-ref
    // vs by-value binding). Applies `MatchView` projections automatically, validates struct/enum/tuple/
    // slice (`SeqPattern`)/or/literal/range patterns, and binds pattern variable types into `Ast.types`.
    fn check_pattern_inner(self: &mut Self, id: NodeId, expected: TypeId, mode: i32) {
        let nk = self.ast_ref().at_const(id).kind;
        let exp_base = self.strip(expected);
        // Apply `MatchView::view` when the scrutinee type defines a custom pattern-matching view.
        if !untyped(exp_base) && self.ast_ref().match_view_of(id) == null {
            let mut mv = MatchViewUse {};
            if self.tc_resolve_match_view(exp_base, &mut mv) && mv.view_ty != exp_base && self.tc_pat_needs_view(
                id,
                exp_base,
                mv.view_ty,
            ) > 0 {
                mv.node = id;
                self.ast_mut().set_match_view(mv);
                self.check_pattern_inner(id, mv.view_ty, 0);
                return;
            }
        }
        let mut bind_ref = mode;
        let paren = nk == NodeKind::NODE_PATTERN_TUPLE && self.ast_ref().at_const(id).as_data.pattern.name == NODE_NONE && self.ast_ref().at_const(
            id,
        ).as_data.pattern.children.len == 1;
        if nk == NodeKind::NODE_PATTERN_STRUCT || nk == NodeKind::NODE_PATTERN_SLICE || nk == NodeKind::NODE_PATTERN_TUPLE && !paren {
            let mut y = *self.type_at(expected);
            while y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
                if bind_ref != 1 {
                    bind_ref = if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                        2
                    } else {
                        1
                    };
                }
                y = *self.type_at(y.as_data.elem);
            }
        }
        // Dispatch by pattern syntax: bindings, structs/variants, tuples, slices, or-patterns, literals/ranges.
        if nk == NodeKind::NODE_IDENTIFIER {
            let bty = pick(bind_ref != 0, self.tc_ref(expected, bind_ref == 2), expected);
            self.ast_mut().set_type(id, bty);
        } else if nk == NodeKind::NODE_PATTERN_NAME {
            let name_id = self.ast_ref().at_const(id).as_data.pattern.name;
            let mut bmod: ModuleId = 0;
            let mut decl = NODE_NONE;
            let mut gp = Defs8 {};
            let mut ga = Tys8 {};
            let mut gn: i32 = 0;
            let agok = self.aggregate_of(self.strip(expected), &mut bmod, &mut decl, &mut gp, &mut ga, &mut gn);
            if agok && self.mod_ast_ref(bmod).at_const(decl).kind == NodeKind::NODE_ENUM {
                let v = self.find_member(bmod, decl, self.name_span(name_id));
                if v != NODE_NONE && self.mod_ast_ref(bmod).at_const(v).kind == NodeKind::NODE_VARIANT && self.mod_ast_ref(
                    bmod,
                ).at_const(v).as_data.variant.payload.len == 0 {
                    self.ast_mut().set_resolution_def(name_id, DefId { module: bmod, node: v });
                    return;
                }
            }
            let dup = self.ast_ref().resolution_def(name_id);
            if dup.node != NODE_NONE && dup.module == self.cur_module() && dup.node != id && self.ast_ref().at_const(
                dup.node,
            ).kind == NodeKind::NODE_PATTERN_NAME {
                let nsp = self.name_span(name_id);
                self.errors.emit_span(
                    dc::DUPLICATE_DEFINITION,
                    nsp,
                    format("duplicate definition of '{}'", diag::span_str(self.source, nsp.start, nsp.end)),
                );
            }
            let bty = pick(bind_ref != 0, self.tc_ref(expected, bind_ref == 2), expected);
            self.ast_mut().set_type(id, bty);
            let subs = self.ast_ref().at_const(id).as_data.pattern.children;
            for i in 0..subs.len {
                self.check_pattern(self.ast_ref().list(subs)[i as usize], expected, bind_ref);
            }
        } else if nk == NodeKind::NODE_PATTERN_STRUCT {
            let base = self.strip(expected);
            let name_id = self.ast_ref().at_const(id).as_data.pattern.name;
            let mut bmod: ModuleId = 0;
            let mut decl = NODE_NONE;
            let mut gp = Defs8 {};
            let mut ga = Tys8 {};
            let mut gn: i32 = 0;
            let agg = self.aggregate_of(base, &mut bmod, &mut decl, &mut gp, &mut ga, &mut gn);
            let mut variant = NODE_NONE;
            if agg && name_id != NODE_NONE && self.mod_ast_ref(bmod).at_const(decl).kind == NodeKind::NODE_ENUM {
                let v = self.find_member(bmod, decl, self.name_span(name_id));
                if v != NODE_NONE && self.mod_ast_ref(bmod).at_const(v).kind == NodeKind::NODE_VARIANT {
                    variant = v;
                    self.ast_mut().set_resolution_def(name_id, DefId { module: bmod, node: variant });
                    self.tc_pat_qual(self.ast_ref().at_const(id).as_data.pattern.qual, bmod, variant, base);
                }
            }
            let children = self.ast_ref().at_const(id).as_data.pattern.children;
            if variant != NODE_NONE {
                let vpl = self.mod_ast_ref(bmod).at_const(variant).as_data.variant.payload;
                for i in 0..children.len {
                    let fid = self.ast_ref().list(children)[i as usize];
                    let fld_name = self.ast_ref().at_const(fid).as_data.pattern.name;
                    let fn2 = self.name_span(fld_name);
                    let mut ft = TYPE_NONE;
                    let mut match_id = NODE_NONE;
                    for j in 0..vpl.len {
                        let pfid = self.mod_ast_ref(bmod).list(vpl)[j as usize];
                        let pf = self.mod_ast_ref(bmod).at_const(pfid);
                        if pf.kind == NodeKind::NODE_FIELD && spans_eq2(
                            self.source,
                            fn2,
                            self.mod_src(bmod),
                            self.mod_ast_ref(bmod).at_const(pf.as_data.field.name).as_data.name.text,
                        ) {
                            match_id = pfid;
                            ft = self.subst_type(self.decl_type_in(bmod, pfid), &gp[0], &ga[0], gn);
                            break;
                        }
                    }
                    if match_id != NODE_NONE {
                        self.ast_mut().set_resolution_def(fld_name, DefId { module: bmod, node: match_id });
                    } else {
                        self.err_no_field(fn2, base);
                    }
                    let fc = self.ast_ref().at_const(fid).as_data.pattern.children;
                    for k in 0..fc.len {
                        self.check_pattern(self.ast_ref().list(fc)[k as usize], ft, bind_ref);
                    }
                }
            } else {
                if agg && name_id != NODE_NONE {
                    self.ast_mut().set_resolution_def(name_id, DefId { module: bmod, node: decl });
                }
                for i in 0..children.len {
                    self.check_pattern(self.ast_ref().list(children)[i as usize], base, bind_ref);
                }
            }
        } else if nk == NodeKind::NODE_PATTERN_FIELD {
            let base = self.strip(expected);
            let name_id = self.ast_ref().at_const(id).as_data.pattern.name;
            let mut bmod: ModuleId = 0;
            let mut decl = NODE_NONE;
            let mut gp = Defs8 {};
            let mut ga = Tys8 {};
            let mut gn: i32 = 0;
            let agg = self.aggregate_of(base, &mut bmod, &mut decl, &mut gp, &mut ga, &mut gn);
            let mut field_type = pick(base == TYPE_ERROR, TYPE_ERROR, TYPE_NONE);
            if agg && name_id != NODE_NONE {
                let fname = self.name_span(name_id);
                if self.tc_is_gen_struct(bmod, decl) {
                    let gi = self.tc_gen_expand(base, fname, true);
                    let mut ghit: i32 = -1;
                    let ms = self.source.slice(fname.start as usize, fname.end as usize);
                    if gi >= 0 {
                        let nf = self.gen_infos[gi as usize].fields.len();
                        for k in 0..nf {
                            if self.gen_infos[gi as usize].fields.at(k).name.as_str() == ms {
                                ghit = k as i32;
                                break;
                            }
                        }
                    }
                    if ghit >= 0 {
                        let gf = self.gen_infos[gi as usize].fields.at(ghit as usize);
                        let tmod = gf.tmpl_mod;
                        let tvis = gf.tmpl_vis;
                        let smod = gf.src_mod;
                        let svis = gf.src_vis;
                        let evis = gf.vis;
                        field_type = gf.ty;
                        let fidx = gf.index;
                        if !self.vis_seen(tmod, tvis) || !self.vis_seen(smod, svis) {
                            self.errors.emit_span(
                                dc::INACCESSIBLE_FIELD,
                                fname,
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
                        self.ast_mut().gen_field_refs.push(GenFieldRef { node: name_id, inst_ty: ib, field_idx: fidx });
                    } else {
                        self.err_no_field(fname, base);
                    }
                } else {
                    let field = self.find_member(bmod, decl, fname);
                    if field != NODE_NONE {
                        self.ast_mut().set_resolution_def(name_id, DefId { module: bmod, node: field });
                        self.check_field_visibility(bmod, field, fname);
                        field_type = self.subst_type(self.decl_type_in(bmod, field), &gp[0], &ga[0], gn);
                    } else {
                        self.err_no_field(fname, base);
                    }
                }
            }
            let children = self.ast_ref().at_const(id).as_data.pattern.children;
            for i in 0..children.len {
                self.check_pattern(self.ast_ref().list(children)[i as usize], field_type, bind_ref);
            }
        } else if paren {
            self.check_pattern(
                self.ast_ref().list(self.ast_ref().at_const(id).as_data.pattern.children)[0],
                expected,
                mode,
            );
        } else if nk == NodeKind::NODE_PATTERN_TUPLE && self.ast_ref().at_const(id).as_data.pattern.name == NODE_NONE {
            self.check_tuple_pattern(id, expected, bind_ref);
        } else if nk == NodeKind::NODE_PATTERN_TUPLE {
            let base = self.strip(expected);
            let name_id = self.ast_ref().at_const(id).as_data.pattern.name;
            let mut bmod: ModuleId = self.cur_module();
            let mut decl0 = NODE_NONE;
            let mut gp = Defs8 {};
            let mut ga = Tys8 {};
            let mut gn: i32 = 0;
            let agok = self.aggregate_of(base, &mut bmod, &mut decl0, &mut gp, &mut ga, &mut gn);
            let agg = agok && self.mod_ast_ref(bmod).at_const(decl0).kind == NodeKind::NODE_ENUM;
            let decl = pick(agg, decl0, NODE_NONE);
            let mut variant = NODE_NONE;
            if name_id != NODE_NONE && base != TYPE_ERROR {
                let vname = self.name_span(name_id);
                if decl == NODE_NONE {
                    let ty = self.type_str(base);
                    self.errors.emit_span(
                        dc::PATTERN_EXPECTS_ENUM_BUT_VALUE_HAS,
                        vname,
                        format(
                            "pattern '{}(..)' expects an enum, but the value has type '{}'",
                            diag::span_str(self.source, vname.start, vname.end),
                            ty.as_str(),
                        ),
                    );
                } else {
                    variant = self.find_member(bmod, decl, vname);
                    if variant != NODE_NONE {
                        self.ast_mut().set_resolution_def(name_id, DefId { module: bmod, node: variant });
                        self.tc_pat_qual(self.ast_ref().at_const(id).as_data.pattern.qual, bmod, variant, base);
                    } else {
                        let ty = self.type_str(base);
                        self.errors.emit_span(
                            dc::NO_VARIANT,
                            vname,
                            format(
                                "no variant '{}' on '{}'",
                                diag::span_str(self.source, vname.start, vname.end),
                                ty.as_str(),
                            ),
                        );
                    }
                }
            }
            let children = self.ast_ref().at_const(id).as_data.pattern.children;
            let mut payload = NodeList { start: 0, len: 0 };
            if variant != NODE_NONE {
                payload = self.mod_ast_ref(bmod).at_const(variant).as_data.variant.payload;
            }
            for i in 0..children.len {
                let mut pt = pick(base == TYPE_ERROR, TYPE_ERROR, TYPE_NONE);
                if i < payload.len {
                    let plid = self.mod_ast_ref(bmod).list(payload)[i as usize];
                    let pe = self.mod_ast_ref(bmod).at_const(plid);
                    pt = self.subst_type(
                        self.lower_type_in(bmod, pick(pe.kind == NodeKind::NODE_FIELD, pe.as_data.field.ty, plid)),
                        &gp[0],
                        &ga[0],
                        gn,
                    );
                }
                self.check_pattern(self.ast_ref().list(children)[i as usize], pt, bind_ref);
            }
        } else if nk == NodeKind::NODE_PATTERN_SLICE {
            self.ast_mut().set_type(id, expected);
            let base = self.strip(expected);
            let mut elem = TYPE_NONE;
            let mut fixed_len: i64 = -1;
            let mut rest_ty = TYPE_NONE;
            let mut elem_bind = bind_ref;
            if base != TYPE_NONE && base != TYPE_ERROR {
                let by = *self.type_at(base);
                if by.kind == TypeKind::TYPE_ARRAY {
                    elem = by.as_data.arr.elem;
                    fixed_len = by.as_data.arr.len;
                    rest_ty = self.prelude_slice_type(elem, bind_ref == 2);
                } else {
                    let mut spu = SeqPatUse {};
                    if self.tc_resolve_seq_index(base, &mut spu) {
                        spu.node = id;
                        self.ast_mut().set_seq_pat(spu);
                        elem = spu.elem_ty;
                        rest_ty = spu.rest_ty;
                        let ey = *self.type_at(elem);
                        let elem_owns = elem != TYPE_NONE && elem != TYPE_ERROR && ey.kind != TypeKind::TYPE_REFERENCE && ey.kind != TypeKind::TYPE_POINTER && self.tc_type_is_free(
                            elem,
                        );
                        elem_bind = if bind_ref != 0 || elem_owns {
                            1
                        } else {
                            0
                        };
                    } else {
                        let ty_s = self.type_str(base);
                        self.errors.emit_span(
                            dc::MISMATCHED_TYPES_EXPECTED_FOUND,
                            self.ast_ref().at_const(id).span,
                            format(
                                "slice pattern expects an array or a type implementing 'SeqIndex<T, S>', found '{}'",
                                ty_s.as_str(),
                            ),
                        );
                        elem = TYPE_ERROR;
                        rest_ty = TYPE_ERROR;
                    }
                }
            } else {
                elem = base;
                rest_ty = base;
            }
            let children = self.ast_ref().at_const(id).as_data.pattern.children;
            let mut n_elems: i64 = 0;
            let mut has_rest = false;
            for i in 0..children.len {
                let cid = self.ast_ref().list(children)[i as usize];
                if self.ast_ref().at_const(cid).kind == NodeKind::NODE_PATTERN_REST {
                    has_rest = true;
                } else {
                    n_elems += 1;
                }
            }
            if fixed_len >= 0 {
                if !has_rest && n_elems != fixed_len {
                    self.errors.emit_span(
                        dc::MISMATCHED_TYPES_EXPECTED_FOUND,
                        self.ast_ref().at_const(id).span,
                        format("array pattern has {} elements, expected {}", n_elems, fixed_len),
                    );
                } else if has_rest && n_elems > fixed_len {
                    self.errors.emit_span(
                        dc::MISMATCHED_TYPES_EXPECTED_FOUND,
                        self.ast_ref().at_const(id).span,
                        format(
                            "array pattern requires at least {} elements, but array has length {}",
                            n_elems,
                            fixed_len,
                        ),
                    );
                }
            }
            for i in 0..children.len {
                let cid = self.ast_ref().list(children)[i as usize];
                if self.ast_ref().at_const(cid).kind == NodeKind::NODE_PATTERN_REST {
                    self.ast_mut().set_type(cid, rest_ty);
                    let rpat = self.ast_ref().at_const(cid).as_data.pattern.name;
                    if rpat != NODE_NONE {
                        self.check_pattern(rpat, rest_ty, 0);
                    }
                } else {
                    self.check_pattern(cid, elem, elem_bind);
                }
            }
        } else if nk == NodeKind::NODE_PATTERN_OR {
            let children = self.ast_ref().at_const(id).as_data.pattern.children;
            for i in 0..children.len {
                self.check_pattern(self.ast_ref().list(children)[i as usize], expected, bind_ref);
            }
        } else if nk == NodeKind::NODE_PATTERN_LITERAL {
            self.tc_pat_value(id, expected);
        } else if nk == NodeKind::NODE_PATTERN_RANGE {
            let r = self.ast_ref().at_const(id).as_pattern_range();
            self.tc_pat_value(r.start, expected);
            self.tc_pat_value(r.end, expected);
        }
    }

    pub(module) const fn tc_int_lit(self: &Self, n: NodeId) bool {
        let nd = self.ast_ref().at_const(n);
        return nd.kind == NodeKind::NODE_LITERAL && nd.as_literal().token_type == TokenType::IntegerLiteral;
    }

    fn tc_pat_qual(self: &mut Self, q: NodeId, bmod: ModuleId, variant: NodeId, base: TypeId) {
        if q == NODE_NONE {
            return;
        }
        let mut hd = DefId { module: 0, node: NODE_NONE };
        let vp = self.tc_value_path(self.cur_module(), q, &mut hd);
        if vp.node == variant && vp.module == bmod {
            return;
        }
        let sp = self.ast_ref().at_const(q).span;
        let ty = self.type_str(base);
        self.errors.emit_span(
            dc::QUALIFIED_PATTERN_OTHER_ENUM,
            sp,
            format(
                "pattern '{}' does not name a variant of the matched type '{}'",
                diag::span_str(self.source, sp.start, sp.end),
                ty.as_str(),
            ),
        );
    }

    fn tc_pat_value(self: &mut Self, v: NodeId, expected: TypeId) {
        if v == NODE_NONE {
            return;
        }
        let e = pick(
            self.ast_ref().at_const(v).kind == NodeKind::NODE_PATTERN_LITERAL,
            self.ast_ref().at_const(v).as_data.single.value,
            v,
        );
        let want = self.tc_strip_refs(expected);
        let en = *self.ast_ref().at_const(e);
        let named = en.kind == NodeKind::NODE_IDENTIFIER || en.kind == NodeKind::NODE_MEMBER;
        if en.kind == NodeKind::NODE_MEMBER {
            let mut hd = DefId { module: 0, node: NODE_NONE };
            let vp = self.tc_value_path(self.cur_module(), e, &mut hd);
            if vp.node != NODE_NONE && self.mod_ast_ref(vp.module).at_const(vp.node).kind == NodeKind::NODE_VARIANT && v != e {
                let n = self.ast_mut().at(v);
                n.kind = NODE_PATTERN_NAME;
                n.as_data = NodeAs {
                    pattern: PatternData {
                        name: en.as_data.member.member,
                        children: NodeList { start: 0, len: 0 },
                        qual: e,
                    },
                };
                self.check_pattern(v, expected, 0);
                let vd = self.ast_ref().resolution_def(en.as_data.member.member);
                if vd.node == NODE_NONE || self.mod_ast_ref(vd.module).at_const(vd.node).kind != NodeKind::NODE_VARIANT {
                    self.tc_pat_qual(e, vp.module, NODE_NONE, want);
                } else {
                    self.tc_pat_qual(e, vd.module, vd.node, want);
                }
                return;
            }
        }
        let got = if self.tc_lim(e) == 1 && bt_is_int(self.bt_of(want)) {
            self.tc_lit_arith(e, 1, want)
        } else {
            self.check_expr_w(e, want)
        };
        if got == TYPE_NONE {
            return;
        }
        if want != TYPE_NONE && got != want && !self.compatible(want, e) {
            self.err_mismatch(e, want);
            return;
        }
        if named {
            let d = self.ast_ref().resolution_def(pick(en.kind == NodeKind::NODE_MEMBER, en.as_data.member.member, e));
            let dn = self.mod_ast_ref(d.module).at_const(d.node);
            if d.node == NODE_NONE || dn.kind != NodeKind::NODE_CONST || dn.as_const_def().is_static_mut || dn.as_const_def().is_extern {
                self.errors.emit_span(
                    dc::PATTERN_VALUE_MUST_CONSTANT_NOT_ONE,
                    en.span,
                    format(
                        "a pattern value must be a constant: '{}' is not one",
                        diag::span_str(self.source, en.span.start, en.span.end),
                    ),
                );
                return;
            }
        }
        let wb = self.bt_of(want);
        let mut bits: u64 = 0;
        if (bt_is_int(wb) || wb == BuiltinType::BT_CHAR) && self.tc_pat_bits(e, &mut bits) {
            self.ast_mut().pat_vals.insert(e, bits);
            if v != e {
                self.ast_mut().set_type(v, want);
            }
        }
    }

    fn tc_pat_bits(self: &mut Self, e: NodeId, out: &mut u64) bool {
        let n = *self.ast_ref().at_const(e);
        let neg = n.kind == NodeKind::NODE_UNARY && n.as_unary().op == TokenType::Minus;
        let leaf = pick(neg, n.as_data.unary.operand, e);
        let ln = *self.ast_ref().at_const(leaf);
        let mut mag: u64 = 0;
        if ln.kind == NodeKind::NODE_LITERAL && (ln.as_literal().token_type == TokenType::CharacterLiteral || ln.as_literal().token_type == TokenType::ByteCharacterLiteral) {
            switch tok::char_literal_value(self.source, ln.as_data.literal.raw) {
                Some(c) => {
                    mag = c as u64;
                },
                None => {
                    return false;
                },
            }
        } else if ln.kind == NodeKind::NODE_LITERAL {
            if ln.as_literal().token_type != TokenType::IntegerLiteral || !self.lit_mag(leaf, &mut mag) {
                return false;
            }
        } else if neg {
            return false;
        } else if self.tc_lim(e) == 1 {
            let mut lneg = false;
            self.tc_lim_int(e, &mut mag, &mut lneg);
            *out = pick(lneg, mag.wrapping_neg(), mag);
            return true;
        } else {
            if self.cir() == null {
                return false;
            }
            let cv = self.ev(self.cur_module(), e);
            if cv.kind != iri::IV_INT {
                return false;
            }
            *out = cv.i as u64;
            return true;
        }
        *out = pick(neg, mag.wrapping_neg(), mag);
        return true;
    }

    fn check_tuple_pattern(self: &mut Self, id: NodeId, expected: TypeId, bind_ref: i32) {
        let children = self.ast_ref().at_const(id).as_data.pattern.children;
        let base = self.strip(expected);
        let mut targs = Tys8 {};
        let tn = self.tuple_args_of(base, &mut targs[0], TUPLE_MAX as i32);
        if !untyped(base) && tn != children.len as i32 {
            let ty = self.type_str(base);
            self.errors.emit_span(
                dc::TUPLE_PATTERN_ELEMENTS_CANNOT_MATCH_VALUE,
                self.ast_ref().at_const(id).span,
                format("a tuple pattern with {} elements cannot match a value of type '{}'", children.len, ty.as_str()),
            );
        }
        for i in 0..children.len {
            let mut et = pick(base == TYPE_ERROR, TYPE_ERROR, TYPE_NONE);
            if tn > 0 && i < tn as u32 {
                et = targs[i as usize];
            }
            self.check_pattern(self.ast_ref().list(children)[i as usize], et, bind_ref);
        }
    }

    @always_inline
    fn tc_holds_by_value_field(
        self: &mut Self,
        mut ft: TypeId,
        tm: ModuleId,
        td: NodeId,
        depth: i32,
        seen: &mut Vector<TypeId>,
        stack: &mut Vector<TypeId>,
    ) i32 {
        if ft == TYPE_NONE || ft == TYPE_ERROR {
            return 0;
        }
        let mut y = *self.type_at(ft);
        while y.kind == TypeKind::TYPE_ARRAY {
            ft = y.as_data.elem;
            y = *self.type_at(ft);
        }
        let mut cm: ModuleId = 0;
        let mut cd = NODE_NONE;
        let mut cgp = Defs8 {};
        let mut cga = Tys8 {};
        let mut cgn: i32 = 0;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            cm = y.module;
            cd = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_ref().instance(y.as_data.inst);
            cm = it.module;
            cd = it.decl;
            let gens = self.mod_ast_ref(cm).ext(cd).aggregate.generics;
            while cgn as u32 < gens.len && cgn < it.n as i32 && cgn as usize < cgp.len() {
                cgp[cgn as usize] = DefId { module: cm, node: self.mod_ast_ref(cm).list(gens)[cgn as usize] };
                cga[cgn as usize] = it.args[cgn as usize];
                cgn += 1;
            }
        } else {
            return 0;
        }
        if cm == tm && cd == td {
            return 1;
        }
        for k in 0..stack.len() {
            if stack[k] == ft {
                return 1;
            }
        }
        let mut walked = false;
        for k in 0..seen.len() {
            walked = walked || seen[k] == ft;
        }
        if walked {
            return 0;
        }
        if depth == BYVAL_MAX_DEPTH {
            return -1;
        }
        seen.push(ft);
        stack.push(ft);
        let r = self.tc_holds_by_value(cm, cd, &cgp, &cga, cgn, tm, td, depth + 1, seen, stack);
        let _ = stack.pop();
        return r;
    }

    pub(module) fn tc_holds_by_value(
        self: &mut Self,
        m: ModuleId,
        d: NodeId,
        gp: &Defs8,
        ga: &Tys8,
        gn: i32,
        tm: ModuleId,
        td: NodeId,
        depth: i32,
        seen: &mut Vector<TypeId>,
        stack: &mut Vector<TypeId>,
    ) i32 {
        if self.has_gen_syntax && self.mod_ast_ref(m).at_const(d).kind == NodeKind::NODE_STRUCT && self.mod_ast_ref(m).ext_agg(
            d,
        ).is_generative {
            let ng = self.mod_ast_ref(m).ext(d).aggregate.generics.len;
            let mut gty = TYPE_NONE;
            if ng == 0 {
                gty = self.ast_mut().intern_type(
                    Ty { kind: TYPE_STRUCT, qualifier: 0, concrete: true, module: m, as_data: TyAs { decl: d } },
                );
            } else if gn >= ng as i32 {
                let mut concrete = true;
                for k in 0..ng {
                    let arg = ga[k as usize];
                    if arg == TYPE_NONE || !self.type_at(arg).concrete {
                        concrete = false;
                        break;
                    }
                }
                if concrete {
                    gty = self.ast_mut().intern_instance(m, d, ga.as_slice()[0..ng as usize]);
                }
            }
            if gty == TYPE_NONE {
                return 0;
            }
            self.gen_cycle = false;
            let gi = self.tc_gen_expand(gty, tok::Span::empty(), false);
            if gi == -2 || self.gen_cycle {
                return 1;
            }
            if gi < 0 || !self.gen_infos[gi as usize].ok {
                return 0;
            }
            let mut ftys = Vector::<TypeId>::with_capacity(self.gen_infos[gi as usize].fields.len());
            for fi in 0..self.gen_infos[gi as usize].fields.len() {
                ftys.push(self.gen_infos[gi as usize].fields.at(fi).ty);
            }
            for fi in 0..ftys.len() {
                let r = self.tc_holds_by_value_field(ftys[fi], tm, td, depth, seen, stack);
                if r != 0 {
                    return r;
                }
            }
            return 0;
        }
        let members = self.mod_ast_ref(m).ext(d).aggregate.members;
        for i in 0..members.len {
            let mid = self.mod_ast_ref(m).list(members)[i as usize];
            let mn = *self.mod_ast_ref(m).at_const(mid);
            let mut n: u32 = 1;
            if !self.mod_ast_ref(m).ext_agg(d).is_tuple && mn.kind == NodeKind::NODE_VARIANT {
                n = mn.as_data.variant.payload.len;
            } else if !self.mod_ast_ref(m).ext_agg(d).is_tuple && mn.kind != NodeKind::NODE_FIELD {
                n = 0;
            }
            for j in 0..n {
                let mut tn = mid;
                if !self.mod_ast_ref(m).ext_agg(d).is_tuple && mn.kind == NodeKind::NODE_FIELD {
                    tn = mn.as_data.field.ty;
                } else if !self.mod_ast_ref(m).ext_agg(d).is_tuple {
                    tn = self.mod_ast_ref(m).member_type_node(
                        self.mod_ast_ref(m).list(mn.as_data.variant.payload)[j as usize],
                        true,
                    );
                }
                let lt = self.lower_type_in(m, tn);
                let ft = self.subst_type(lt, &gp[0], &ga[0], gn);
                let r = self.tc_holds_by_value_field(ft, tm, td, depth, seen, stack);
                if r != 0 {
                    return r;
                }
            }
        }
        return 0;
    }

    pub(module) fn tc_check_binder_capture(self: &mut Self, id: NodeId, blid: NodeId) bool {
        switch self.proj_cbase.get(&blid) {
            Some(cb) => {
                if self.icx.closure_depth > *cb {
                    let csp3 = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::CLOSURE_CANNOT_CAPTURE_FIELD_BINDER_TYPE,
                        csp3,
                        format("a closure cannot capture the field binder (its type differs per field)"),
                    );
                    return false;
                }
            },
            None => {},
        }
        return true;
    }
}

const fn ghost_call_start(v: &Vector<u64>, id: NodeId) usize {
    let target = id as u64 << 32;
    let mut lo: usize = 0;
    let mut hi = v.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if v[mid] < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}
