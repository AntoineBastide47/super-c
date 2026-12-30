// Core IR lowering for functions, statements, contracts, and loops.
import ir::lower::core as *;
import ir::lower::expr as *;
import ir::lower::places_match as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import module::loader as loader;
import ir::core as ir;
import ir::layout as lay;
import ir::interp as iri;
import pattern::pattern as pat;
import typechecker::render as rnd;

extend Lowerer {
    /// Lower function or method `fnode` into `self.body`; returns false with `err` set on failure (caller must discard `self.body`).
    pub(package) fn lower_fn(self: &mut Self, fnode: NodeId) bool {
        self.begin_body(fnode);
        let fd = self.f.ext(fnode).function;
        self.body.is_generic = fd.generics.len != 0;
        self.ghost_fn = fd.is_ghost();
        let sp = self.f.node(fnode).span;
        let rets = fd.returns;
        for i in 0..rets.len {
            let rt = self.ret_ty(self.f.list(rets)[i as usize]);
            let _ = self.t.add_local(self.local_decl(rt, ir::LS_RET, true, sp, NODE_NONE));
        }
        self.body.returns = rets.len;
        let params = fd.params;
        for i in 0..params.len {
            let pn = self.f.list(params)[i as usize];
            let pd = self.f.node(pn).as_parameter();
            let l = self.t.add_local(self.local_decl(self.nty(pn), ir::LS_ARG, pd.is_mutable, self.f.node(pn).span, pn));
            self.bind(pn, l);
        }
        self.body.args = params.len;
        self.open_entry();
        for i in 0..params.len {
            self.scope_locals.push(rets.len + i);
        }
        self.scope_enter();
        if self.free_can_accept(fnode) {
            self.free_mask = true;
            self.mask_call(loader::SugarItem::SI_CANCEL_MENTER, sp);
        }
        if fd.is_intrinsic() {
            let mut ops = self.avget();
            for i in 0..params.len {
                ops.push(self.copy_op(self.place_of_local(rets.len + i)));
            }
            let rt = if rets.len == 1 {
                self.t.locals.at(0).ty
            } else {
                Ast::builtin(BuiltinType::BT_VOID)
            };
            let r = self.lower_intrinsic(DefId { module: self.module, node: fnode }, &mut ops, rt, sp);
            self.avput(ops);
            if r != ir::IR_NONE && rets.len == 1 {
                let pl = self.place_of_local(0);
                self.assign(pl, self.rv_use(r, rt), sp);
            }
        } else {
            let (cs, ce) = self.f.a().contracts_of(fnode);
            if ce != cs {
                self.contract_fn = fnode;
                for i in cs..ce {
                    let bd = self.f.a().contracts.at(i as usize).binder;
                    if bd != NODE_NONE {
                        self.bind(bd, 0);
                    }
                }
                self.lower_contracts(fnode, CT_REQUIRES, sp);
                self.lower_contracts(fnode, CT_PANICS, sp);
                self.lower_contracts(fnode, CT_DECREASES, sp);
                self.lower_olds(fnode, sp);
            }
            if fd.body != NODE_NONE {
                self.lower_stmt(fd.body);
            }
        }
        self.scope_exit();
        if rets.len == 0 || fd.body == NODE_NONE && !fd.is_intrinsic() {
            self.lower_ensures(sp);
        }
        self.emit_deads_down_to(0);
        return self.finish_body(sp);
    }

    /// Lower closure `cnode`: parameters then captures become argument locals bound to their original declaring nodes.
    pub(package) fn lower_closure_body(self: &mut Self, cnode: NodeId) bool {
        self.begin_body(cnode);
        let cd = self.f.ext_closure(cnode);
        let sp = self.f.node(cnode).span;
        let rets = cd.returns;
        for i in 0..rets.len {
            let rt = self.ret_ty(self.f.list(rets)[i as usize]);
            let _ = self.t.add_local(self.local_decl(rt, ir::LS_RET, true, sp, NODE_NONE));
        }
        self.body.returns = rets.len;
        if rets.len == 0 && (cd.expr_body || cd.ret_infer) {
            let bt = self.nty(cd.body);
            if bt != TYPE_NONE && !(self.f.ty(bt).kind == TypeKind::TYPE_BUILTIN && self.f.ty(bt).builtin() == BuiltinType::BT_VOID) {
                let _ = self.t.add_local(self.local_decl(bt, ir::LS_RET, true, sp, NODE_NONE));
                self.body.returns = 1;
            }
        }
        let params = cd.params;
        for i in 0..params.len {
            let pn = self.f.list(params)[i as usize];
            let l = self.t.add_local(self.local_decl(self.nty(pn), ir::LS_ARG, false, self.f.node(pn).span, pn));
            self.bind(pn, l);
        }
        let caps = cd.captures;
        for i in 0..caps.len {
            let c = self.f.list(caps)[i as usize];
            let decl = self.cap_decl(c);
            let l = self.t.add_local(self.local_decl(self.nty(c), ir::LS_ARG, true, self.f.node(c).span, decl));
            if decl != NODE_NONE {
                self.bind(decl, l);
            }
            if c != decl {
                self.bind(c, l);
            }
        }
        self.body.args = params.len + caps.len;
        self.open_entry();
        for i in 0..params.len {
            self.scope_locals.push(self.body.returns + i);
        }
        self.scope_enter();
        if cd.expr_body && self.body.returns != 0 {
            let pl = self.place_of_local(0);
            self.lower_value_into(cd.body, pl, EXT_NONE);
        } else {
            self.lower_stmt(cd.body);
        }
        self.scope_exit();
        self.emit_deads_down_to(0);
        return self.finish_body(sp);
    }

    /// Lower constant or static initializer `cnode` as a single-return body.
    pub(package) fn lower_const(self: &mut Self, cnode: NodeId) bool {
        let cd = self.f.node(cnode).as_const_def();
        return self.lower_value_body(cd.value, self.nty(cnode), self.f.node(cnode).span);
    }

    /// Re-lower constant `cnode` reusing this `Lowerer`'s pool capacities (`retarget` first for another module).
    pub(package) fn relower_const(self: &mut Self, cnode: NodeId) bool {
        self.begin_body(cnode);
        return self.lower_const(cnode);
    }

    /// Lower a bare typed expression `expr` as a single-return body for expression-level CTFE.
    pub(package) fn lower_expr_root(self: &mut Self, expr: NodeId) bool {
        return self.lower_value_body(expr, self.nty(expr), self.f.node(expr).span);
    }

    fn lower_value_body(self: &mut Self, expr: NodeId, ty: TypeId, sp: tok::Span) bool {
        let _ = self.t.add_local(self.local_decl(ty, ir::LS_RET, true, sp, NODE_NONE));
        self.body.returns = 1;
        self.open_entry();
        if expr != NODE_NONE {
            let pl = self.place_of_local(0);
            let _ = self.lower_into(expr, pl, false, sp);
        }
        return self.finish_body(sp);
    }

    fn open_entry(self: &mut Self) {
        self.body.entry = self.open_block();
        self.cur = self.body.entry;
        self.run_start = 0;
    }

    fn free_can_accept(self: &mut Self, fnode: NodeId) bool {
        let fd = self.f.ext(fnode).function;
        let nm = self.f.node(fd.name).as_data.name.text;
        if self.src.slice(nm.start as usize, nm.end as usize) != "free" || !self.chk_enabled() {
            return false;
        }
        let pk = self.p();
        let ext = pk.module_ast_const(self.module).container_of(fnode);
        if ext == NODE_NONE || self.f.node(ext).kind != NodeKind::NODE_EXTEND || self.f.ext(ext).extend_def.interface_type == NODE_NONE {
            return false;
        }
        let iface = self.f.res(self.f.ext(ext).extend_def.interface_type);
        let fh = pk.prelude_lookup("Free", true);
        if iface.module != fh.mid || iface.node != fh.node {
            return false;
        }
        return pk.cancel_on(self.module, self.f.node(fnode).span);
    }

    fn mask_call(self: &mut Self, si: loader::SugarItem, sp: tok::Span) {
        let pk = self.p();
        let c0 = self.t.oper_pool.len() as u32;
        let _ = self.emit_call(
            pk.sugar_item(si),
            ir::IR_NONE,
            c0,
            0,
            0,
            0,
            TYPE_NONE,
            TYPE_NONE,
            Ast::builtin(BuiltinType::BT_VOID),
            sp,
        );
    }

    fn finish_body(self: &mut Self, sp: tok::Span) bool {
        if self.free_mask {
            self.mask_call(loader::SugarItem::SI_CANCEL_MEXIT, sp);
        }
        let t = ir::term0(ir::TM_RETURN, sp);
        let end = self.open_block();
        self.seal(t, end);
        while self.t.blocks.len() != 0 && !self.t.blocks.at(self.t.blocks.len() - 1).sealed {
            let _ = self.t.blocks.pop();
        }
        if self.err.len() == 0 {
            self.body.seal_from(&mut self.t);
        }
        return self.err.len() == 0;
    }

    pub(module) fn lower_stmt(self: &mut Self, id: NodeId) {
        if id == NODE_NONE || self.err.len() != 0 {
            return;
        }
        let k = self.f.node(id).kind;
        let site = !self.ghost_fn && !self.in_site;
        switch k {
            NodeKind::NODE_BLOCK => {
                let (cs, ce) = self.f.a().contracts_of(id);
                if ce > cs && self.f.a().contracts.at(cs as usize).kind == CT_CALC {
                    self.lower_calc(id, cs, self.in_site);
                } else if ce > cs && !self.in_site {
                    self.lower_ghost_site(id, CT_ASSERT, cs);
                } else {
                    self.lower_block(id);
                }
            },
            NodeKind::NODE_LET => {
                if site && self.ghost_stmt(id) {
                    self.lower_ghost_site(id, CT_GHOST, u32::MAX);
                } else {
                    self.lower_let(id);
                }
            },
            NodeKind::NODE_EXPRESSION_STATEMENT => {
                let v = self.f.node(id).as_data.single.value;
                if site && (self.lemma_call(v) || self.ghost_stmt(id)) {
                    self.lower_ghost_site(id, CT_GHOST, u32::MAX);
                    return;
                }
                self.tp(ir::TP_MARK_PUSH, 0, id);
                let cb = self.chk_open(v, true);
                let mut op = ir::IR_NONE;
                if self.f.node(v).kind == NodeKind::NODE_MATCH {
                    let _ = self.lower_match(v, ir::IR_NONE);
                } else {
                    op = self.lower_expr(v);
                }
                self.chk_close(cb);
                self.tp(ir::TP_MARK_POP, 0, id);
                if op != ir::IR_NONE {
                    let _ = self.own_temp(op, id);
                }
            },
            NodeKind::NODE_RETURN => {
                self.lower_return(id);
            },
            NodeKind::NODE_IF => {
                self.lower_if_stmt(id);
            },
            NodeKind::NODE_WHILE => {
                self.lower_while(id);
            },
            NodeKind::NODE_FOR | NodeKind::NODE_INLINE_FOR => {
                self.lower_for(id);
            },
            NodeKind::NODE_BREAK => {
                self.lower_break(id);
            },
            NodeKind::NODE_CONTINUE => {
                self.lower_continue(id);
            },
            NodeKind::NODE_DEFER => {
                self.defers.push(id);
            },
            NodeKind::NODE_MATCH => {
                let cb = self.chk_open(id, false);
                let _ = self.lower_match(id, ir::IR_NONE);
                self.chk_close(cb);
            },
            NodeKind::NODE_ASM => {
                self.lower_asm(id);
            },
            NodeKind::NODE_STATIC_ASSERT => {
                self.lower_ghost_site(id, CT_STATIC, u32::MAX);
            },
            NodeKind::NODE_CONST | NodeKind::NODE_FUNCTION | NodeKind::NODE_STRUCT | NodeKind::NODE_ENUM | NodeKind::NODE_TYPE_ALIAS => {},
            _ => {
                let cb = self.chk_open(id, false);
                let _ = self.lower_expr(id);
                self.chk_close(cb);
            },
        }
    }

    fn lower_asm(self: &mut Self, id: NodeId) {
        let d = self.f.ext(id).asm_stmt;
        let sp = self.f.node(id).span;
        let mut argv = self.avget();
        let mut i: u32 = 0;
        while i + 1 < d.outputs.len {
            let pe = self.f.list(d.outputs)[(i + 1) as usize];
            let pl = self.lower_place(pe);
            if pl == ir::IR_NONE {
                return;
            }
            argv.push(self.copy_op(pl));
            i += 2;
        }
        i = 0;
        while i + 1 < d.inputs.len {
            let ve = self.f.list(d.inputs)[(i + 1) as usize];
            let op = self.lower_expr(ve);
            if op == ir::IR_NONE {
                return;
            }
            argv.push(op);
            i += 2;
        }
        let start = self.pool_ops(&argv);
        let cons = self.body.asm_spans.len() as u32;
        i = 0;
        while i + 1 < d.outputs.len {
            self.body.asm_spans.push(self.f.node(self.f.list(d.outputs)[i as usize]).as_data.literal.raw);
            i += 2;
        }
        i = 0;
        while i + 1 < d.inputs.len {
            self.body.asm_spans.push(self.f.node(self.f.list(d.inputs)[i as usize]).as_data.literal.raw);
            i += 2;
        }
        for k in 0..d.clobbers.len {
            self.body.asm_spans.push(self.f.node(self.f.list(d.clobbers)[k as usize]).as_data.literal.raw);
        }
        let rec = self.body.asms.len() as NodeId;
        self.body.asms.push(
            ir::AsmRec {
                template: if d.template == NODE_NONE {
                    tok::Span::empty()
                } else {
                    self.f.node(d.template).as_data.literal.raw
                },
                cons: cons,
                nout: d.outputs.len / 2,
                nin: d.inputs.len / 2,
                nclob: d.clobbers.len,
            },
        );
        let ut = Ast::builtin(BuiltinType::BT_VOID);
        let _ = self.rv_temp(
            ir::Rvalue {
                kind: ir::RV_INTRINSIC,
                a: start,
                b: argv.len() as u32,
                c: ir::IN_ASM,
                target: ut,
                item: DefId { module: self.module, node: rec },
            },
            sp,
        );
        self.avput(argv);
    }

    fn lower_let(self: &mut Self, id: NodeId) {
        let ld = self.f.node(id).as_let();
        let sp = self.f.node(id).span;
        let nk = self.f.node(ld.name).kind;
        self.tp(ir::TP_MARK_PUSH, 0, id);
        if nk != NodeKind::NODE_IDENTIFIER {
            if ld.value == NODE_NONE {
                self.fail_at("let-pattern-without-value", NODE_NONE);
                return;
            }
            let cb = self.chk_open(ld.value, false);
            let s0 = self.t.statements.len() as u32;
            let b0 = self.t.blocks.len() as u32;
            let blk0 = self.cur;
            let vpl = self.value_temp(ld.value, true, sp);
            self.chk_close(cb);
            if vpl == ir::IR_NONE {
                return;
            }
            let km = self.known_keys.len();
            let rid = self.built_def(vpl, s0, b0, blk0);
            if rid != ir::IR_NONE {
                self.note_known(self.t.places.at(vpl as usize).base, rid);
            }
            self.pattern_bind(ld.name, vpl);
            if ld.is_mutable {
                self.forget_known(km);
            }
            let tk: u8 = pick(nk == NodeKind::NODE_PATTERN_TUPLE, ir::TP_LET_TUPLE, ir::TP_LET);
            self.tp(tk, 0, id);
            return;
        }
        let ty = self.nty(id);
        let l = self.t.add_local(self.local_decl(ty, ir::LS_USER, ld.is_mutable, sp, id));
        self.bind(id, l);
        self.bind(ld.name, l);
        self.user_local_live(l, sp);
        if ld.value == NODE_NONE {
            self.body.has_uninit_decl = true;
        }
        if ld.value != NODE_NONE {
            self.pending_lets.push(l);
            let cb = self.chk_open(ld.value, true);
            let pl = self.place_of_local(l);
            let s0 = self.t.statements.len() as u32;
            let b0 = self.t.blocks.len() as u32;
            let blk0 = self.cur;
            let ok = self.lower_into(ld.value, pl, true, sp);
            self.chk_close(cb);
            let _ = self.pending_lets.pop();
            if !ok {
                return;
            }
            if !ld.is_mutable {
                let rid = self.built_def(pl, s0, b0, blk0);
                if rid != ir::IR_NONE {
                    self.note_known(l, rid);
                }
            }
        }
        self.tp(ir::TP_LET, 0, id);
    }

    fn lower_block(self: &mut Self, id: NodeId) {
        self.tp(ir::TP_SCOPE_PUSH, 0, id);
        self.scope_enter();
        let stmts = self.f.node(id).as_data.block.statements;
        for i in 0..stmts.len {
            self.lower_stmt(self.f.list(stmts)[i as usize]);
            if self.err.len() != 0 {
                return;
            }
            self.tp(ir::TP_NLL, i, id);
        }
        self.tp(ir::TP_SCOPE_POP, 0, id);
        self.scope_exit();
    }

    fn lemma_call(self: &Self, v: NodeId) bool {
        if self.f.node(v).kind != NodeKind::NODE_CALL {
            return false;
        }
        let d = switch self.f.call_info(v) {
            Some(x) => DefId { module: ci_module(x), node: ci_decl(x) },
            None => DefId { module: 0, node: NODE_NONE },
        };
        if d.node == NODE_NONE || Ast::in_body(d.node) || self.decl_kind(d) != NodeKind::NODE_FUNCTION {
            return false;
        }
        return self.p().module_ast_const(d.module).ext(d.node).function.is_lemma();
    }

    fn ghost_stmt(self: &Self, id: NodeId) bool {
        let (cs, ce) = self.f.a().contracts_of(id);
        return ce > cs;
    }

    fn lower_olds(self: &mut Self, fnode: NodeId, sp: tok::Span) {
        let (cs, ce) = self.f.a().contracts_of(fnode);
        for i in cs..ce {
            let c = *self.f.a().contracts.at(i as usize);
            if c.kind != CT_OLD && c.kind != CT_OLD_RUN {
                continue;
            }
            let (b0, s0, l0) = (self.t.blocks.len(), self.t.statements.len(), self.t.locals.len());
            let outer = replace(&mut self.in_site, true);
            let osp = self.f.node(c.expr).span;
            let e = self.f.node(c.expr).as_data.single.value;
            let pred = self.cur;
            let chain = self.open_block();
            self.seal(ir::goto_term(chain, sp), chain);
            self.tp(ir::TP_MARK_PUSH, 0, e);
            let cb = self.chk_open(e, false);
            let op = self.lower_expr(e);
            self.chk_close(cb);
            self.tp(ir::TP_MARK_POP, 0, e);
            if op == ir::IR_NONE {
                self.in_site = outer;
                return;
            }
            let ty = self.nty(c.expr);
            let o = self.temp(ty, osp);
            let mut ld = *self.t.locals.at(o as usize);
            ld.decl = c.expr;
            if c.kind == CT_OLD {
                ld.dkind = ir::LK_GHOST;
            }
            self.t.locals.set(o as usize, ld);
            let opl = self.place_of_local(o);
            self.assign(opl, self.rv_use(op, ty), osp);
            self.bind(c.expr, o);
            let mut tm = ir::term0(ir::TM_ASSERT, osp);
            tm.a = self.kop(ir::CK_BOOL, Ast::builtin(BuiltinType::BT_BOOL), 1, osp);
            let value = self.copy_op(self.place_of_local(o));
            self.in_site = outer;
            self.finish_contract_site(b0, s0, l0, pred, chain, tm, i, c.kind, value);
        }
    }

    pub(module) fn lower_quantifier(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        let d = self.f.ext_for(id);
        let sp = self.f.node(id).span;
        let ex = self.f.node(id).kind == NodeKind::NODE_EXISTS;
        let rd = self.f.node(d.iterable).as_pattern_range();
        let ity = self.nty(d.binding);
        let bt = Ast::builtin(BuiltinType::BT_BOOL);
        let lo = self.lower_expr(rd.start);
        if lo == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let hi0 = self.lower_expr(rd.end);
        if hi0 == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let ho = *self.t.operands.at(hi0 as usize);
        let mut ecst = ir::IR_NONE;
        let mut epl = ir::IR_NONE;
        if ho.kind == ir::OP_CONST {
            ecst = ho.data;
        } else {
            epl = self.spill(hi0, sp);
        }
        let rpl = self.out_place(dest, bt, sp);
        let entry = self.open_block();
        self.seal(ir::goto_term(entry, sp), entry);
        let l = self.t.add_local(self.local_decl(ity, ir::LS_USER, true, self.f.node(d.binding).span, d.binding));
        self.bind(d.binding, l);
        let ipl = self.place_of_local(l);
        let init = self.kop(ir::CK_BOOL, bt, (!ex) as i64, sp);
        self.assign(rpl, self.rv_use(init, bt), sp);
        self.assign(ipl, self.rv_use(lo, ity), sp);
        let head = self.open_block();
        let body_b = self.open_block();
        let decided = self.open_block();
        let step = self.open_block();
        let exit = self.open_block();
        self.seal(ir::goto_term(head, sp), head);
        let iop = self.copy_op(ipl);
        let eop = self.range_end(ecst, epl);
        let cop = self.bool_bin(iop, eop, pick(rd.inclusive, tt::TokenType::LessThanEqual, tt::TokenType::LessThan), sp);
        self.branch_bool(cop, body_b, exit, sp);
        let c = self.lower_expr(d.body);
        if c == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let check = self.cur;
        if ex {
            self.branch_on(c, decided, step, decided, sp);
        } else {
            self.branch_on(c, step, decided, decided, sp);
        }
        let fin = self.kop(ir::CK_BOOL, bt, ex as i64, sp);
        self.assign(rpl, self.rv_use(fin, bt), sp);
        self.seal(ir::goto_term(exit, sp), step);
        if rd.inclusive {
            let eop2 = self.range_end(ecst, epl);
            let more = self.cmp_test(ipl, eop2, tt::TokenType::LessThan, sp);
            let inc = self.open_block();
            self.branch_bool(more, inc, exit, sp);
        }
        let iop2 = self.copy_op(ipl);
        let one = self.kop(ir::CK_INT, ity, 1, sp);
        self.assign(ipl, ir::rv(ir::RV_BINARY, iop2, one, tt::TokenType::Plus as u8, ity), sp);
        self.seal(ir::goto_term(head, sp), exit);
        let hop = self.range_end(ecst, epl);
        self.body.quants.push(
            ir::QuantSite {
                entry: entry,
                body: body_b,
                check: check,
                exit: exit,
                var: l,
                lo: lo,
                hi: hop,
                result: rpl,
                flags: pick(ex, ir::QF_EXISTS, 0) | pick(rd.inclusive, ir::QF_INCLUSIVE, 0),
            },
        );
        return self.out_op(dest, rpl);
    }

    fn lower_ghost_site(self: &mut Self, id: NodeId, kind: u32, clause: u32) {
        let outer = replace(&mut self.in_site, true);
        self.lower_site_in(id, kind, clause, outer);
        self.in_site = outer;
    }

    fn lower_site_in(self: &mut Self, id: NodeId, kind: u32, clause: u32, outer: bool) {
        let (b0, s0, l0) = (self.t.blocks.len(), self.t.statements.len(), self.t.locals.len());
        let sp = self.f.node(id).span;
        let pred = self.cur;
        let chain = self.open_block();
        self.seal(ir::goto_term(chain, sp), chain);
        let mut tm = ir::term0(ir::TM_ASSERT, sp);
        if kind == CT_ASSERT {
            self.lower_block(id);
            if self.err.len() != 0 {
                return;
            }
            let c = *self.f.a().contracts.at(clause as usize);
            let csp = self.f.node(c.expr).span;
            tm.span = tok::Span { start: c.at, end: csp.end };
            self.tp(ir::TP_MARK_PUSH, 0, c.expr);
            let cb = self.chk_open(c.expr, false);
            tm.a = self.lower_loop_cond(c.expr, csp);
            self.chk_close(cb);
            self.tp(ir::TP_MARK_POP, 0, c.expr);
        } else if kind == CT_STATIC {
            let c = self.f.node(id).as_data.binary.left;
            let csp = self.f.node(c).span;
            let cb = self.chk_open(c, false);
            tm.a = self.lower_loop_cond(c, csp);
            self.chk_close(cb);
        } else if self.f.node(id).kind == NodeKind::NODE_LET {
            let sl = self.scope_locals.len();
            let lb = self.t.locals.len();
            self.lower_let(id);
            self.scope_locals.truncate(sl);
            for l in lb..self.t.locals.len() {
                if self.t.locals.at(l).storage == ir::LS_USER {
                    self.t.locals.index_mut(l).dkind = ir::LK_GHOST;
                }
            }
            tm.a = self.kop(ir::CK_BOOL, Ast::builtin(BuiltinType::BT_BOOL), 1, sp);
        } else {
            let v = self.f.node(id).as_data.single.value;
            self.tp(ir::TP_MARK_PUSH, 0, id);
            let cb = self.chk_open(v, true);
            let op = self.lower_expr(v);
            self.chk_close(cb);
            self.tp(ir::TP_MARK_POP, 0, id);
            if op != ir::IR_NONE {
                let _ = self.own_temp(op, id);
            }
            tm.a = self.kop(ir::CK_BOOL, Ast::builtin(BuiltinType::BT_BOOL), 1, sp);
        }
        if self.err.len() != 0 || tm.a == ir::IR_NONE {
            return;
        }
        self.in_site = outer;
        self.finish_contract_site(b0, s0, l0, pred, chain, tm, clause, kind, ir::IR_NONE);
    }

    fn lower_calc(self: &mut Self, id: NodeId, cs: u32, in_outer_site: bool) {
        let e0 = self.f.a().contracts.at(cs as usize).expr;
        let stmts = self.f.node(id).as_data.block.statements;
        if stmts.len == 0 {
            return;
        }
        let outer = replace(&mut self.in_site, true);
        let mut prev_pl = ir::IR_NONE;
        for i in 0..stmts.len {
            if self.err.len() != 0 {
                break;
            }
            let sid = self.f.list(stmts)[i as usize];
            let (scs, sce) = self.f.a().contracts_of(sid);
            if sce <= scs {
                continue;
            }
            let sc = *self.f.a().contracts.at(scs as usize);
            let op_code = calc_step_op(sc.kind);
            let hint = calc_step_hint(sc.kind);
            let tok_op: tt::TokenType = switch op_code {
                0 => tt::TokenType::EqualEqual,
                1 => tt::TokenType::LessThanEqual,
                2 => tt::TokenType::LessThan,
                3 => tt::TokenType::GreaterThanEqual,
                _ => tt::TokenType::GreaterThan,
            };
            let esp = self.f.node(sc.expr).span;
            let step_sp = tok::Span { start: sc.at, end: esp.end };
            let (b0, s0, l0) = (self.t.blocks.len(), self.t.statements.len(), self.t.locals.len());
            let pred = self.cur;
            let mut chain = pred;
            if !in_outer_site {
                chain = self.open_block();
                self.seal(ir::goto_term(chain, step_sp), chain);
            }
            if prev_pl == ir::IR_NONE {
                let e0sp = self.f.node(e0).span;
                let e0op = self.lower_expr(e0);
                if self.err.len() != 0 || e0op == ir::IR_NONE {
                    break;
                }
                prev_pl = self.op_place(e0op, e0sp);
                let pb = self.t.places.at(prev_pl as usize).base;
                self.t.locals.index_mut(pb as usize).dkind = ir::LK_GHOST;
            }
            self.lower_block(sid);
            if self.err.len() != 0 {
                break;
            }
            let cur_op = self.lower_expr(sc.expr);
            if self.err.len() != 0 || cur_op == ir::IR_NONE {
                break;
            }
            let cur_pl = self.op_place(cur_op, esp);
            let cb_loc = self.t.places.at(cur_pl as usize).base;
            self.t.locals.index_mut(cb_loc as usize).dkind = ir::LK_GHOST;
            let lop = self.copy_op(prev_pl);
            let rop = self.copy_op(cur_pl);
            let cmp_op = self.bool_bin(lop, rop, tok_op, step_sp);
            let mut tm = ir::term0(ir::TM_ASSERT, step_sp);
            tm.a = cmp_op;
            tm.sw_len = ir::ASSERT_CALC_STEP;
            if hint == CALC_HINT_UNFOLD && sc.binder != NODE_NONE {
                tm.callee = self.f.a().resolution_def(sc.binder);
            }
            if !in_outer_site {
                self.in_site = outer;
                self.finish_contract_site(b0, s0, l0, pred, chain, tm, scs, sc.kind, ir::IR_NONE);
                self.in_site = true;
            } else {
                let cont = self.open_block();
                tm.t0 = cont;
                self.seal(tm, cont);
            }
            prev_pl = cur_pl;
        }
        self.in_site = outer;
    }

    fn finish_contract_site(
        self: &mut Self,
        b0: usize,
        s0: usize,
        l0: usize,
        pred: ir::BlockId,
        chain: ir::BlockId,
        mut tm: ir::Terminator,
        clause: u32,
        kind: u32,
        value: ir::OperandId,
    ) {
        let check = self.cur;
        let cont = self.open_block();
        tm.t0 = cont;
        self.seal(tm, cont);
        if !self.in_site {
            self.body.contract_blocks += (self.t.blocks.len() - b0) as u32;
            self.body.contract_stmts += (self.t.statements.len() - s0) as u32;
            self.body.contract_locals += (self.t.locals.len() - l0) as u32;
        }
        self.body.contracts.push(
            ir::ContractSite {
                pred: pred,
                chain: chain,
                check: check,
                cont: cont,
                clause: clause,
                kind: kind,
                value: value,
            },
        );
    }

    pub(module) fn lower_pat_check(self: &mut Self, op: ir::OperandId, t: TypeId, sp: tok::Span) {
        let y = *self.f.ty(t);
        let p = *self.f.ty(y.pat());
        let base = self.pat_base_ty(t);
        let pl = self.op_place(op, sp);
        let n: u32 = ast::pick((p.qualifier & PK_VARIANT) != 0, 1, 2);
        for k in 0..n {
            let bound = pick(k == 0, p.as_data.arr.elem, p.as_data.arr.len);
            if (p.qualifier & PK_VARIANT) == 0 && bound == TYPE_NONE {
                continue;
            }
            let (b0, s0, l0) = (self.t.blocks.len(), self.t.statements.len(), self.t.locals.len());
            let pred = self.cur;
            let chain = self.open_block();
            self.seal(ir::goto_term(chain, sp), chain);
            let mut cond = ir::IR_NONE;
            if (p.qualifier & PK_VARIANT) != 0 {
                let vd = self.pat_variant(y, self.f.ty(bound).as_data.value as u32);
                let mut payload = ir::IR_NONE;
                cond = self.variant_test(pl, vd, sp, &mut payload);
            } else {
                let by = *self.f.ty(bound);
                let bop = if by.kind == TypeKind::TYPE_CONST {
                    self.kop(ir::CK_INT, base, by.as_data.value, sp)
                } else {
                    self.copy_op(
                        self.place_of_local(
                            self.item_local(DefId { module: by.module, node: by.as_data.decl }, base, sp),
                        ),
                    )
                };
                let rel = if k == 0 {
                    tt::TokenType::GreaterThanEqual
                } else if (p.qualifier & PK_HI_EXCL) != 0 {
                    tt::TokenType::LessThan
                } else {
                    tt::TokenType::LessThanEqual
                };
                cond = self.cmp_test(pl, bop, rel, sp);
            }
            if self.err.len() != 0 || cond == ir::IR_NONE {
                return;
            }
            let mut tm = ir::term0(ir::TM_ASSERT, sp);
            tm.a = cond;
            self.finish_contract_site(b0, s0, l0, pred, chain, tm, u32::MAX, CT_PATTERN, ir::IR_NONE);
        }
    }

    pub(module) fn lower_checked_cast(self: &mut Self, id: NodeId, ty: TypeId, dest: ir::PlaceId) ir::OperandId {
        let d = self.f.node(id).as_cast();
        let sp = self.f.node(id).span;
        let op = self.lower_expr(d.expression);
        if op == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let oy = *self.f.ty(ty);
        if oy.kind != TypeKind::TYPE_INSTANCE {
            self.fail_at("checked-cast-type", id);
            return ir::IR_NONE;
        }
        let t = self.f.instance(oy.as_data.inst).args[0];
        let mut sord: i64 = -1;
        let svd = self.carrier_variant(ty, "Some", "Some", &mut sord);
        let mut nord: i64 = -1;
        let nvd = self.carrier_variant(ty, "None", "None", &mut nord);
        if sord < 0 || nvd.node == NODE_NONE {
            self.fail_at("checked-cast-carrier", id);
            return ir::IR_NONE;
        }
        let pl = self.op_place(op, sp);
        let rpl = self.out_place(dest, ty, sp);
        let none_b = self.open_block();
        let join = self.open_block();
        let y = *self.f.ty(t);
        let p = *self.f.ty(y.pat());
        let base = self.pat_base_ty(t);
        if (p.qualifier & PK_VARIANT) != 0 {
            let vd = self.pat_variant(y, self.f.ty(p.as_data.arr.elem).as_data.value as u32);
            let mut payload = ir::IR_NONE;
            let cond = self.variant_test(pl, vd, sp, &mut payload);
            if cond == ir::IR_NONE {
                return ir::IR_NONE;
            }
            self.require(cond, none_b, sp);
        } else {
            for k in 0..2 {
                let bound = pick(k == 0, p.as_data.arr.elem, p.as_data.arr.len);
                if bound == TYPE_NONE {
                    continue;
                }
                let by = *self.f.ty(bound);
                let bop = if by.kind == TypeKind::TYPE_CONST {
                    self.kop(ir::CK_INT, base, by.as_data.value, sp)
                } else {
                    self.copy_op(
                        self.place_of_local(
                            self.item_local(DefId { module: by.module, node: by.as_data.decl }, base, sp),
                        ),
                    )
                };
                let rel = if k == 0 {
                    tt::TokenType::GreaterThanEqual
                } else if (p.qualifier & PK_HI_EXCL) != 0 {
                    tt::TokenType::LessThan
                } else {
                    tt::TokenType::LessThanEqual
                };
                let cond = self.cmp_test(pl, bop, rel, sp);
                self.require(cond, none_b, sp);
            }
        }
        let v = self.rv_temp(self.rv_use(self.copy_op(pl), t), sp);
        let mut sargs = self.avget();
        sargs.push(self.copy_op(v));
        let _ = self.finish_aggregate(ir::AGG_VARIANT, svd, &sargs, ty, sp, rpl);
        self.avput(sargs);
        self.seal(ir::goto_term(join, sp), none_b);
        let nargs = self.avget();
        let _ = self.finish_aggregate(ir::AGG_VARIANT, nvd, &nargs, ty, sp, rpl);
        self.avput(nargs);
        self.seal(ir::goto_term(join, sp), join);
        return self.out_op(dest, rpl);
    }

    pub(module) fn pat_base_ty(self: &mut Self, t: TypeId) TypeId {
        return unsafe (&mut *self.p().module_ast_ptr(self.body.module)).pat_base(t);
    }

    pub(module) fn pat_variant(self: &Self, y: Ty, k: u32) DefId {
        let mut dm = y.module;
        let mut dn = y.as_data.decl;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.f.instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
        }
        let ea = self.p().module_ast_const(dm);
        return DefId { module: dm, node: ea.list(ea.ext(dn).aggregate.members)[k as usize] };
    }

    pub(module) fn lower_contracts(self: &mut Self, owner: NodeId, kind: u32, sp: tok::Span) {
        let (cs, ce) = self.f.a().contracts_of(owner);
        for i in cs..ce {
            let c = *self.f.a().contracts.at(i as usize);
            if c.kind != kind {
                continue;
            }
            let (b0, s0, l0) = (self.t.blocks.len(), self.t.statements.len(), self.t.locals.len());
            let outer = replace(&mut self.in_site, true);
            let pred = self.cur;
            let chain = self.open_block();
            self.seal(ir::goto_term(chain, sp), chain);
            let csp = self.f.node(c.expr).span;
            let clause_sp = tok::Span { start: c.at, end: csp.end };
            self.tp(ir::TP_MARK_PUSH, 0, c.expr);
            let cb = self.chk_open(c.expr, false);
            let cop = self.lower_loop_cond(c.expr, csp);
            self.chk_close(cb);
            self.tp(ir::TP_MARK_POP, 0, c.expr);
            if cop == ir::IR_NONE {
                self.in_site = outer;
                return;
            }
            let mut value = ir::IR_NONE;
            let mut tm = ir::term0(ir::TM_ASSERT, clause_sp);
            tm.a = cop;
            if kind == CT_DECREASES {
                value = cop;
                tm.a = self.kop(ir::CK_BOOL, Ast::builtin(BuiltinType::BT_BOOL), 1, csp);
            }
            self.in_site = outer;
            self.finish_contract_site(b0, s0, l0, pred, chain, tm, i, kind, value);
        }
    }

    pub(module) fn lower_ensures(self: &mut Self, sp: tok::Span) {
        if self.contract_fn != NODE_NONE {
            self.lower_contracts(self.contract_fn, CT_ENSURES, sp);
        }
    }

    fn lower_return(self: &mut Self, id: NodeId) {
        let rd = self.f.node(id).as_data.return_stmt;
        let sp = self.f.node(id).span;
        self.tp(ir::TP_MARK_PUSH, 0, id);
        if rd.values.len == 1 && self.body.returns > 1 {
            let v = self.f.list(rd.values)[0];
            let cb = self.chk_open(v, false);
            let tpl = self.value_temp(v, true, sp);
            self.chk_close(cb);
            if tpl == ir::IR_NONE {
                return;
            }
            for i in 0..self.body.returns {
                let ty = self.t.locals.at(i as usize).ty;
                let mpl = self.place_project(
                    tpl,
                    ir::Projection { kind: ir::PJ_FIELD, data: member_data(NODE_NONE, i), sub: NODE_NONE, ty: ty },
                );
                self.tp(ir::TP_RET_VAL, i, v);
                let pl = self.place_of_local(i);
                let rv = self.rv_use(self.copy_op(mpl), ty);
                self.assign(pl, rv, sp);
            }
        } else {
            for i in 0..rd.values.len {
                let v = self.f.list(rd.values)[i as usize];
                let mut root = NODE_NONE;
                if rd.values.len == 1 {
                    root = v;
                }
                let cb = self.chk_open(root, false);
                let pl = self.place_of_local(i);
                let ok = self.lower_into(v, pl, true, sp);
                self.chk_close(cb);
                if !ok {
                    return;
                }
                self.tp(ir::TP_RET_VAL, i, v);
            }
        }
        self.tp(ir::TP_RET_POST, 0, id);
        self.emit_defers_for_return(sp);
        self.lower_ensures(sp);
        self.emit_deads_down_to(0);
        if self.free_mask {
            self.mask_call(loader::SugarItem::SI_CANCEL_MEXIT, sp);
        }
        let t = ir::term0(ir::TM_RETURN, sp);
        let next = self.open_block();
        self.seal(t, next);
    }

    const fn find_loop(self: &Self, label: tok::Span) i64 {
        let mut i = self.loops.len();
        while i > 0 {
            i -= 1;
            if label.end <= label.start {
                return i as i64;
            }
            let l = self.loops[i].label;
            if l.end > l.start && l.end - l.start == label.end - label.start && self.src.slice(
                l.start as usize,
                l.end as usize,
            ) == self.src.slice(label.start as usize, label.end as usize) {
                return i as i64;
            }
        }
        return -1;
    }

    fn lower_loop_flow(self: &mut Self, id: NodeId, is_break: bool) {
        let fd = self.f.node(id).as_data.flow;
        let sp = self.f.node(id).span;
        let li = self.find_loop(fd.label);
        if li < 0 {
            self.fail_at(
                if is_break {
                    "break-outside-loop"
                } else {
                    "continue-outside-loop"
                },
                NODE_NONE,
            );
            return;
        }
        let lc = self.loops[li as usize];
        if is_break && fd.value != NODE_NONE {
            if lc.result != ir::IR_NONE {
                if !self.lower_into(fd.value, lc.result, true, sp) {
                    return;
                }
            } else if self.lower_expr(fd.value) == ir::IR_NONE {
                return;
            }
        }
        self.emit_defers_mode(
            if is_break {
                lc.brk_defer_depth
            } else {
                lc.defer_depth
            },
            1,
        );
        self.emit_deads_down_to(lc.locals_depth);
        let t = ir::goto_term(
            if is_break {
                lc.brk
            } else {
                lc.cont
            },
            sp,
        );
        let next = self.open_block();
        self.seal(t, next);
    }

    fn lower_break(self: &mut Self, id: NodeId) {
        self.lower_loop_flow(id, true);
    }

    fn lower_continue(self: &mut Self, id: NodeId) {
        self.lower_loop_flow(id, false);
    }

    pub(module) fn branch_bool(
        self: &mut Self,
        cond: ir::OperandId,
        then_b: ir::BlockId,
        els: ir::BlockId,
        sp: tok::Span,
    ) {
        self.branch_on(cond, then_b, els, then_b, sp);
    }

    pub(module) fn branch_on(
        self: &mut Self,
        cond: ir::OperandId,
        then_b: ir::BlockId,
        els: ir::BlockId,
        next: ir::BlockId,
        sp: tok::Span,
    ) {
        let mut t = ir::term0(ir::TM_SWITCH, sp);
        t.a = cond;
        t.sw_start = self.t.switch_pool.len() as u32;
        self.t.switch_pool.push(1u64 << 32 | then_b as u64);
        t.sw_len = 1;
        t.t0 = els;
        self.seal(t, next);
    }

    fn lower_if_stmt(self: &mut Self, id: NodeId) {
        let d = self.f.node(id).as_data.if_stmt;
        let mut kc: i32 = -1;
        if self.proj_frames.len() != 0 {
            kc = self.binder_cond(d.condition);
        }
        if kc < 0 {
            kc = self.custom_attr_cond(d.condition);
        }
        if kc < 0 {
            kc = self.zst_cond(d.condition);
        }
        if kc < 0 {
            kc = self.bc_cond(d.condition);
        }
        if kc == 1 {
            self.lower_stmt(d.then_branch);
        } else if kc == 0 {
            self.lower_stmt(d.else_branch);
        } else {
            let cb = self.chk_open(id, false);
            let _ = self.lower_if_arms(id, ir::IR_NONE);
            self.chk_close(cb);
        }
    }

    pub(module) fn lower_if_arms(self: &mut Self, id: NodeId, dest: ir::PlaceId) bool {
        let d = self.f.node(id).as_data.if_stmt;
        let sp = self.f.node(id).span;
        self.tp(ir::TP_MARK_PUSH, 0, id);
        let cop = self.lower_expr(d.condition);
        self.tp(ir::TP_MARK_POP, 0, id);
        if cop == ir::IR_NONE {
            return false;
        }
        let depth = self.ext_depth_for(id);
        let then_b = self.open_block();
        let els_b = self.open_block();
        let join = self.open_block();
        self.branch_bool(cop, then_b, els_b, sp);
        self.tp(ir::TP_FLOW_SAVE, 0, id);
        self.lower_arm(d.then_branch, dest, depth);
        self.tp(ir::TP_FLOW_ELSE, 0, id);
        self.seal(ir::goto_term(join, sp), els_b);
        self.lower_arm(d.else_branch, dest, depth);
        self.tp(ir::TP_FLOW_JOIN, 0, id);
        self.seal(ir::goto_term(join, sp), join);
        return true;
    }

    pub(module) fn lower_arm(self: &mut Self, n: NodeId, dest: ir::PlaceId, depth: u32) {
        if dest == ir::IR_NONE {
            self.lower_stmt(n);
        } else {
            self.lower_value_into(n, dest, depth);
        }
    }

    pub(module) fn loop_safepoint(self: &mut Self, sp: tok::Span) {
        if self.loop_ticks() {
            self.safepoint(sp);
        }
    }

    fn loop_ticks(self: &mut Self) bool {
        let ow9 = self.body.owner;
        if ow9.node != NODE_NONE {
            let osp = self.p().module_ast_const(ow9.module).at_const(ow9.node).span;
            if !self.p().co_on(ow9.module, osp) {
                return false;
            }
            self.body.inst_ticks = self.p().co_inst_on(ow9.module, osp);
        }
        return true;
    }

    fn safepoint(self: &mut Self, sp: tok::Span) {
        if self.in_defer == 0 && self.chk_mask == 0 && self.p().cancel_used && self.chk_enabled() {
            self.safepoint_cancel(sp);
            return;
        }
        let ut = Ast::builtin(BuiltinType::BT_VOID);
        let _ = self.rv_temp(ir::rv(ir::RV_INTRINSIC, 0, 0, ir::IN_SAFEPOINT, ut), sp);
    }

    fn safepoint_cancel(self: &mut Self, sp: tok::Span) {
        let it = Ast::builtin(BuiltinType::BT_I32);
        let pl = self.rv_temp(ir::rv(ir::RV_INTRINSIC, 0, 0, ir::IN_SAFEPOINT_C, it), sp);
        let cond = self.copy_op(pl);
        if self.sp_ladder_b != 0xFFFFFFFFu32 && self.sp_ladder_locals.eq(&self.scope_locals) && self.sp_ladder_defers.eq(
            &self.defers,
        ) && self.sp_ladder_pending.eq(&self.pending_lets) {
            let cont0 = self.open_block();
            self.branch_on(cond, self.sp_ladder_b, cont0, cont0, sp);
            return;
        }
        let ladder_b = self.open_block();
        let cont_b = self.open_block();
        self.branch_bool(cond, ladder_b, cont_b, sp);
        self.cancel_ladder(cont_b, sp);
        self.sp_ladder_b = ladder_b;
        self.sp_ladder_locals = self.scope_locals.clone();
        self.sp_ladder_defers = self.defers.clone();
        self.sp_ladder_pending = self.pending_lets.clone();
    }

    fn lower_while(self: &mut Self, id: NodeId) {
        let d = self.f.node(id).as_while();
        let sp = self.f.node(id).span;
        self.tp(ir::TP_LOOP_PUSH, 0, id);
        let cond_at = self.tape.len();
        let head = self.open_block();
        let body_b = self.open_block();
        let exit = self.open_block();
        if d.is_do {
            self.seal(ir::goto_term(body_b, sp), body_b);
        } else {
            self.seal(ir::goto_term(head, sp), head);
            self.lower_contracts(id, CT_INVARIANT, sp);
            self.lower_contracts(id, CT_DECREASES, sp);
        }
        if !d.is_do {
            if d.condition != NODE_NONE {
                self.tp(ir::TP_MARK_PUSH, 0, id);
                let cb = self.chk_open(d.condition, false);
                let cop = self.lower_loop_cond(d.condition, sp);
                self.chk_close(cb);
                self.tp(ir::TP_MARK_POP, 0, id);
                if cop == ir::IR_NONE {
                    return;
                }
                self.branch_bool(cop, body_b, exit, sp);
            } else {
                self.seal(ir::goto_term(body_b, sp), body_b);
            }
        }
        let ar9: u32 = ast::pick(d.is_do || d.condition == NODE_NONE, 1, 0);
        self.loop_body(d.label, exit, head, ar9, d.body, id, sp, self.scope_locals.len(), self.defers.len(), true);
        if d.is_do {
            self.seal(ir::goto_term(head, sp), head);
            if d.condition != NODE_NONE {
                let cond_from = self.tape.len();
                self.tp(ir::TP_MARK_PUSH, 0, id);
                let cb = self.chk_open(d.condition, false);
                let cop = self.lower_loop_cond(d.condition, sp);
                self.chk_close(cb);
                self.tp(ir::TP_MARK_POP, 0, id);
                self.tape_splice(cond_at, cond_from);
                if cop == ir::IR_NONE {
                    return;
                }
                self.branch_bool(cop, body_b, exit, sp);
                self.seal(ir::goto_term(exit, sp), exit);
            } else {
                self.seal(ir::goto_term(body_b, sp), exit);
            }
        } else {
            self.seal(ir::goto_term(head, sp), exit);
        }
        self.tp(ir::TP_LOOP_POP, 0, id);
    }

    fn lower_loop_cond(self: &mut Self, c: NodeId, sp: tok::Span) ir::OperandId {
        self.scope_enter();
        let mark = self.scope_locals.len();
        let mut cop = self.lower_expr(c);
        if cop != ir::IR_NONE && self.scope_locals.len() > mark && self.t.operands.at(cop as usize).kind != ir::OP_CONST {
            cop = self.copy_op(self.spill(cop, sp));
        }
        self.scope_exit();
        return cop;
    }

    pub(module) fn env_resolve(self: &Self, t: TypeId, rm: &mut ModuleId, rt: &mut TypeId) bool {
        let mut cm = self.module;
        let mut ct = t;
        let mut guard = 0;
        while guard < 16 {
            let y = *self.p().module_ast_const(cm).type_at(ct);
            if y.kind != TypeKind::TYPE_GENERIC {
                *rm = cm;
                *rt = ct;
                return true;
            }
            let mut hit = false;
            let mut i = self.env.len();
            while i > 0 {
                i -= 1;
                let sb = *self.env.at(i);
                if sb.pm == y.module && sb.pnode == y.as_data.decl {
                    cm = sb.am;
                    ct = sb.at;
                    hit = true;
                    break;
                }
            }
            if !hit {
                return false;
            }
            guard += 1;
        }
        return false;
    }

    fn env_subst_ty(self: &mut Self, t: TypeId) TypeId {
        if t == TYPE_NONE || t == TYPE_ERROR {
            return t;
        }
        let y = *self.f.ty(t);
        if y.kind == TypeKind::TYPE_GENERIC {
            let mut rm = self.module;
            let mut rt = t;
            if self.env_resolve(t, &mut rm, &mut rt) {
                let r = self.reintern_ty(rm, rt);
                if self.p().has_gen_syntax {
                    let gm = self.p().gen_ty_of(r);
                    if gm != TYPE_NONE {
                        return gm;
                    }
                }
                return r;
            }
            return t;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let src = *self.f.instance(y.as_data.inst);
            let mut na = src;
            let mut changed = false;
            for i in 0..src.n {
                na.args[i as usize] = self.env_subst_ty(src.args[i as usize]);
                if na.args[i as usize] != src.args[i as usize] {
                    changed = true;
                }
            }
            let res = if changed {
                let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
                sa.intern_instance(src.module, src.decl, na.args[0..src.n as usize])
            } else {
                t
            };
            if self.p().has_gen_syntax {
                let gm = self.p().gen_ty_of(res);
                if gm != TYPE_NONE {
                    return gm;
                }
            }
            return res;
        }
        if self.p().has_gen_syntax {
            let gm = self.p().gen_ty_of(t);
            if gm != TYPE_NONE {
                return gm;
            }
        }
        return t;
    }

    pub(module) fn reintern_ty(self: &mut Self, rm: ModuleId, rt: TypeId) TypeId {
        if rm == self.module || rt == TYPE_NONE {
            return rt;
        }
        let oa = self.p().module_ast_const(rm);
        let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
        return sa.reintern(oa, rt);
    }

    pub(module) fn proj_ty_map(self: &mut Self, t: TypeId, pm: ModuleId, params: NodeList, args: *const TypeId, n: u32) TypeId {
        if t == TYPE_NONE {
            return t;
        }
        let y = *self.f.ty(t);
        if y.has_pat() {
            let b0 = unsafe (*self.p().module_ast_ptr(self.module)).pat_base(t);
            let b = self.proj_ty_map(b0, pm, params, args, n);
            let py = *self.f.ty(y.pat());
            let mut np = py;
            if (py.qualifier & PK_VARIANT) == 0 {
                np.as_data.arr.elem = self.proj_ty_map(py.as_data.arr.elem, pm, params, args, n);
                np.as_data.arr.len = self.proj_ty_map(py.as_data.arr.len, pm, params, args, n);
            }
            if b == b0 && np.as_data.arr.elem == py.as_data.arr.elem && np.as_data.arr.len == py.as_data.arr.len {
                return t;
            }
            let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
            if np.as_data.arr.len != TYPE_NONE {
                let hy = *sa.type_at(np.as_data.arr.len);
                if let Some(v) = pat_hi_incl(&np, &hy, lay::target_for(self.p().arch).ptr == 4) {
                    np.as_data.arr.len = sa.const_value(cval_bits(v), hy.cbt());
                    np.qualifier = np.qualifier & ~PK_HI_EXCL;
                }
            }
            let pt = sa.intern_type(np);
            return sa.with_pat(b, pt);
        }
        if y.kind == TypeKind::TYPE_GENERIC && args != null {
            let da = self.p().module_ast_const(pm);
            for i in 0..n {
                if y.module == pm && da.list(params)[i as usize] == y.as_data.decl {
                    return unsafe args[i as usize];
                }
            }
            return t;
        }
        if y.kind == TypeKind::TYPE_FIELD_PROJECTION && args == null {
            let fi = self.proj_frame_of(y.as_data.proj.binder);
            if fi < 0 {
                return t;
            }
            let fr = *self.proj_frames.at(fi as usize);
            let vt = if fr.mode == 0 {
                self.proj_field_ty(fr.owner_st, fr.idx)
            } else if fr.mode == 1 {
                self.proj_payload_ty(fr.owner_st, fr.idx, 0)
            } else {
                self.proj_payload_ty(fr.owner_st, fr.vidx, fr.idx)
            };
            if vt == TYPE_NONE {
                return t;
            }
            return vt;
        }
        if y.arr_sym() {
            let e = self.proj_ty_map(y.as_data.arr.elem, pm, params, args, n);
            let lt = self.proj_ty_map(y.as_data.arr.len, pm, params, args, n);
            if e == y.as_data.arr.elem && lt == y.as_data.arr.len {
                return t;
            }
            let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
            return sa.intern_array(y.kind, e, lt);
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_ARRAY {
            let e = self.proj_ty_map(y.as_data.elem, pm, params, args, n);
            if e == y.as_data.elem {
                return t;
            }
            let mut nt = y;
            nt.as_data.elem = e;
            let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
            return sa.intern_type(nt);
        }
        if y.kind == TypeKind::TYPE_INSTANCE || y.fn_sig() || y.fn_inst() {
            let src = *self.f.instance(y.rec());
            let mut na = src;
            let mut changed = false;
            for i in 0..src.n {
                na.args[i as usize] = self.proj_ty_map(src.args[i as usize], pm, params, args, n);
                if na.args[i as usize] != src.args[i as usize] {
                    changed = true;
                }
            }
            if changed {
                let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
                if y.fn_sig() {
                    return sa.intern_sig_rec(&na, y.qualifier);
                }
                if y.fn_inst() {
                    return sa.intern_closure_inst(y.module, y.as_data.fnp.decl, src.decl, na.args[0..src.n as usize]);
                }
                return sa.intern_instance(src.module, src.decl, na.args[0..src.n as usize]);
            }
            return t;
        }
        return t;
    }

    pub(module) const fn proj_owner_decl(self: &Self, owner: TypeId, out_m: &mut ModuleId) NodeId {
        let y = *self.f.ty(owner);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            *out_m = y.module;
            return y.as_data.decl;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.f.instance(y.as_data.inst);
            *out_m = it.module;
            return it.decl;
        }
        return NODE_NONE;
    }

    pub(module) fn proj_field_node(self: &Self, owner: TypeId, idx: i64, out_m: &mut ModuleId) NodeId {
        let dn = self.proj_owner_decl(owner, out_m);
        if dn == NODE_NONE {
            return NODE_NONE;
        }
        let da = self.p().module_ast_const(*out_m);
        if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
            return NODE_NONE;
        }
        let ag = da.ext_agg(dn);
        let mut k: i64 = 0;
        for i in 0..ag.members.len {
            let fid = da.list(ag.members)[i as usize];
            if !ag.is_tuple && da.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            if k == idx {
                return fid;
            }
            k += 1;
        }
        return NODE_NONE;
    }

    fn frame_node(self: &Self, fr: ProjFrame, out_m: &mut ModuleId) NodeId {
        if fr.mode == 0 {
            return self.proj_field_node(fr.owner_st, fr.idx, out_m);
        }
        if fr.mode == 1 {
            return self.proj_variant_node(fr.owner_st, fr.idx, out_m);
        }
        let pv = self.proj_variant_node(fr.owner_st, fr.vidx, out_m);
        if pv == NODE_NONE {
            return NODE_NONE;
        }
        let dap = self.p().module_ast_const(*out_m);
        let pls = dap.at_const(pv).as_data.variant.payload;
        if fr.idx >= pls.len as i64 {
            return NODE_NONE;
        }
        return dap.list(pls)[fr.idx as usize];
    }

    pub(module) const fn proj_variant_node(self: &Self, owner: TypeId, idx: i64, out_m: &mut ModuleId) NodeId {
        let dn = self.proj_owner_decl(owner, out_m);
        if dn == NODE_NONE {
            return NODE_NONE;
        }
        let da = self.p().module_ast_const(*out_m);
        if da.at_const(dn).kind != NodeKind::NODE_ENUM {
            return NODE_NONE;
        }
        let ag = da.ext_agg(dn);
        if idx < 0 || idx >= ag.members.len as i64 {
            return NODE_NONE;
        }
        return da.list(ag.members)[idx as usize];
    }

    pub(module) fn proj_field_ty(self: &mut Self, owner: TypeId, idx: i64) TypeId {
        let mut dm: ModuleId = 0;
        let fid = self.proj_field_node(owner, idx, &mut dm);
        if fid == NODE_NONE {
            return TYPE_NONE;
        }
        return self.proj_member_ty(owner, dm, fid);
    }

    pub(module) fn proj_member_ty(self: &mut Self, owner: TypeId, dm: ModuleId, fid: NodeId) TypeId {
        if !self.checked_here(dm, fid) {
            return TYPE_NONE;
        }
        let da = self.p().module_ast_const(dm);
        let ftl = da.type_of(da.member_type_node(fid, true));
        if ftl == TYPE_NONE {
            return TYPE_NONE;
        }
        let mut ft = self.reintern_ty(dm, ftl);
        let y = *self.f.ty(owner);
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.f.instance(y.as_data.inst);
            let gda = self.p().module_ast_const(it.module);
            let gens = gda.ext(it.decl).aggregate.generics;
            let mut gn = gens.len;
            if gn > it.n as u32 {
                gn = it.n;
            }
            ft = self.proj_ty_map(ft, it.module, gens, &it.args[0], gn);
        }
        return ft;
    }

    pub(module) const fn proj_frame_of(self: &Self, binder: NodeId) i64 {
        let mut i = self.proj_frames.len();
        while i > 0 {
            i -= 1;
            if self.proj_frames.at(i).binder == binder {
                return i as i64;
            }
        }
        return 0 - 1;
    }

    pub(module) fn proj_subst_ty(self: &mut Self, t: TypeId) TypeId {
        if self.proj_frames.len() == 0 {
            return t;
        }
        return self.proj_ty_map(t, 0, NodeList { start: 0, len: 0 }, null, 0);
    }

    pub(module) fn ret_ty(self: &mut Self, rn: NodeId) TypeId {
        let n = *self.f.node(rn);
        return self.nty(pick(n.kind == NodeKind::NODE_PARAMETER, n.as_data.parameter.ty, rn));
    }

    pub(module) fn nty(self: &mut Self, id: NodeId) TypeId {
        let t = self.f.node_type(id);
        if t == TYPE_ERROR {
            self.fail_at(ERR_TYPE_SLUG, id);
        }
        return self.proj_subst_ty(t);
    }

    pub(module) fn proj_payload_ty(self: &mut Self, owner: TypeId, vidx: i64, k: i64) TypeId {
        let mut dm: ModuleId = 0;
        let vid = self.proj_variant_node(owner, vidx, &mut dm);
        if vid == NODE_NONE {
            return TYPE_NONE;
        }
        let da = self.p().module_ast_const(dm);
        let pls = da.at_const(vid).as_data.variant.payload;
        if k < 0 || k >= pls.len as i64 {
            return TYPE_NONE;
        }
        return self.proj_member_ty(owner, dm, da.list(pls)[k as usize]);
    }

    fn proj_tag_val(self: &mut Self, owner: TypeId, idx: i64) i64 {
        let mut dm: ModuleId = 0;
        let dn = self.proj_owner_decl(owner, &mut dm);
        if dn == NODE_NONE {
            return idx;
        }
        return self.tag_of_decl(dm, dn, idx);
    }

    pub(package) fn tag_of_decl(self: &mut Self, dm: ModuleId, dn: NodeId, idx: i64) i64 {
        let da = self.p().module_ast_const(dm);
        let ms = da.ext(dn).aggregate.members;
        let mut cur: i64 = 0 - 1;
        let mut i: i64 = 0;
        while i <= idx && i < ms.len as i64 {
            cur = self.next_tag(dm, da.list(ms)[i as usize], cur);
            i += 1;
        }
        return cur;
    }

    pub(module) fn tags_of_decl(self: &mut Self, dm: ModuleId, dn: NodeId, out: &mut Vector<u32>) bool {
        let da = self.p().module_ast_const(dm);
        let ms = da.ext(dn).aggregate.members;
        let mut cur: i64 = 0 - 1;
        let mut neg = false;
        for i in 0..ms.len {
            cur = self.next_tag(dm, da.list(ms)[i as usize], cur);
            neg = neg || cur < 0;
            out.push((cur as u64 & 0xFFFFFFFF) as u32);
        }
        return neg;
    }

    pub(module) fn tag_ty(self: &mut Self, dm: ModuleId, dn: NodeId, idx: i64, tag: &mut i64) TypeId {
        let mut neg = false;
        if !lay::variant_tag(self.p(), dm, dn, idx, tag, &mut neg) {
            self.fail_at("enum-discriminant", dn);
        }
        return Ast::builtin(
            if neg {
                BT_I32
            } else {
                BT_U32
            },
        );
    }

    fn next_tag(self: &mut Self, dm: ModuleId, vid: NodeId, prev: i64) i64 {
        if self.p().module_ast_const(dm).at_const(vid).as_data.variant.value == NODE_NONE {
            return prev + 1;
        }
        let cev = self.p().cir as *mut iri::Interp;
        let mut v: i64 = 0;
        if cev == null || !unsafe (*cev).discr(dm, vid, prev, &mut v) {
            self.fail_at("enum-discriminant", vid);
        }
        return v;
    }

    // Lower a member access on an `inline for` reflection binder (`f.index`, `f.size`, `f.offset`, `f.kind`,
    // `f.name`, `v.tag`, `v.payload`, `v.is_active`, `f.value`/`f.other`) into a constant or projected place.
    // Fails with `binder-escape` if `blid` has no active `ProjFrame` on the stack.
    pub(module) fn lower_proj_member_place(self: &mut Self, id: NodeId, blid: NodeId) ir::PlaceId {
        // Phase 1: resolve active `ProjFrame` and handle compile-time scalar metadata (`index`, `size`, `offset`, `kind`, `tag`, `payload`).
        let fi = self.proj_frame_of(blid);
        if fi < 0 {
            self.fail_at("binder-escape", id);
            return ir::IR_NONE;
        }
        let fr = *self.proj_frames.at(fi as usize);
        let md = self.f.node(id).as_member();
        let nsp = self.f.node(md.member).as_data.name.text;
        let name = self.src.slice(nsp.start as usize, nsp.end as usize);
        let sp = self.f.node(id).span;
        let mut ty = self.nty(id);
        if name == "index" {
            if ty == TYPE_NONE {
                ty = Ast::builtin(BuiltinType::BT_USIZE);
            }
            let op = self.kop(ir::CK_INT, ty, fr.idx, sp);
            return self.spill(op, sp);
        }
        if fr.mode != 1 && (name == "size" || name == "kind" || name == "offset") {
            let fty = if fr.mode == 0 {
                self.proj_field_ty(fr.owner_st, fr.idx)
            } else {
                self.proj_payload_ty(fr.owner_st, fr.vidx, fr.idx)
            };
            if fty == TYPE_NONE {
                self.fail_at("binder-escape", id);
                return ir::IR_NONE;
            }
            let mut v: i64 = -1;
            if name == "size" {
                let l = self.lay.layout(self.module, fty);
                if l.ok {
                    v = l.size as i64;
                }
            } else if name == "offset" {
                let mut dmf: ModuleId = 0;
                let fid = if fr.mode == 0 {
                    self.proj_field_node(fr.owner_st, fr.idx, &mut dmf)
                } else {
                    NODE_NONE
                };
                if fid != NODE_NONE {
                    v = self.lay.field_offset(self.module, fr.owner_st, fid);
                }
            } else {
                let pk9 = self.p();
                let sh = pk9.prelude_lookup("str", true);
                let lh = pk9.prelude_lookup("Slice", true);
                if pk9.cir != null && sh.node != NODE_NONE && lh.node != NODE_NONE {
                    let cev = unsafe &mut *(pk9.cir as *mut iri::Interp);
                    v = cev.ti_tag(self.module, fty, sh.mid, sh.node, lh.mid, lh.node);
                    if v < 0 {
                        v = 0;
                    }
                }
            }
            if v < 0 {
                self.fail_at("binder-layout", id);
                return ir::IR_NONE;
            }
            if ty == TYPE_NONE {
                ty = Ast::builtin(BuiltinType::BT_USIZE);
            }
            let op = self.kop(ir::CK_INT, ty, v, sp);
            return self.spill(op, sp);
        }
        if fr.mode == 1 && (name == "tag" || name == "payload" || name == "size") {
            let mut dmv: ModuleId = 0;
            let vid = self.proj_variant_node(fr.owner_st, fr.idx, &mut dmv);
            if vid == NODE_NONE {
                self.fail_at("binder-escape", id);
                return ir::IR_NONE;
            }
            let mut v: i64 = fr.idx;
            if name == "tag" {
                v = self.proj_tag_val(fr.owner_st, fr.idx);
            } else if name == "size" {
                v = self.lay.variant_extent(self.module, fr.owner_st, vid);
                if v < 0 {
                    self.fail_at("binder-layout", id);
                    return ir::IR_NONE;
                }
                if ty == TYPE_NONE {
                    ty = Ast::builtin(BuiltinType::BT_USIZE);
                }
            } else {
                let dav = self.p().module_ast_const(dmv);
                v = dav.at_const(vid).as_data.variant.payload.len;
            }
            if ty == TYPE_NONE {
                ty = Ast::builtin(BuiltinType::BT_I32);
            }
            let op = self.kop(ir::CK_INT, ty, v, sp);
            return self.spill(op, sp);
        }
        // Phase 2: materialize field/variant `name` as a raw string constant (or synthetic `_<idx>` bytes for tuples).
        if name == "name" {
            let mut dmn: ModuleId = 0;
            let nid2 = self.frame_node(fr, &mut dmn);
            if nid2 == NODE_NONE {
                self.fail_at("binder-escape", id);
                return ir::IR_NONE;
            }
            let dan = self.p().module_ast_const(dmn);
            let nk = dan.at_const(nid2).kind;
            let span2 = if nk == NodeKind::NODE_FIELD {
                dan.at_const(dan.at_const(nid2).as_data.field.name).as_data.name.text
            } else if nk == NodeKind::NODE_VARIANT {
                dan.at_const(dan.at_const(nid2).as_data.variant.name).as_data.name.text
            } else {
                tok::Span { start: 0, end: 0 }
            };
            if span2.end <= span2.start {
                let at = self.body.bytes.len();
                self.body.bytes.push(b'_');
                let mut digits = String::new();
                digits.push_i64(fr.idx);
                for k in 0..digits.len() {
                    self.body.bytes.push(digits.as_str().byte_at(k));
                }
                let n = self.body.bytes.len() - at;
                let op = self.kop(
                    ir::CK_BYTES,
                    ty,
                    at as i64 << 32 | n as i64,
                    tok::Span { start: sp.start, end: sp.start },
                );
                return self.spill(op, sp);
            }
            let op = self.const_op(
                ir::Constant {
                    kind: ir::CK_STR,
                    ty: ty,
                    val: tt::TokenType::RawStringLiteral as i64,
                    raw: span2,
                    item: DefId { module: dmn, node: nid2 },
                },
            );
            return self.spill(op, sp);
        }
        // Phase 3: lower dynamic variant-active checks and `value`/`other` deref + field/downcast place projections.
        if fr.mode == 1 && (name == "is_active" || name == "other_active") {
            let mut dmv: ModuleId = 0;
            let vid = self.proj_variant_node(fr.owner_st, fr.idx, &mut dmv);
            if vid == NODE_NONE {
                self.fail_at("binder-escape", id);
                return ir::IR_NONE;
            }
            let mut sub = fr.sub0;
            if name == "other_active" && fr.sub1 != ir::IR_NONE {
                sub = fr.sub1;
            }
            let mut pay = ir::IR_NONE;
            let cond = self.variant_test(sub, DefId { module: dmv, node: vid }, sp, &mut pay);
            if cond == ir::IR_NONE {
                return ir::IR_NONE;
            }
            return self.spill(cond, sp);
        }
        if name == "value" || name == "other" {
            let mut sub = fr.sub0;
            if name == "other" && fr.sub1 != ir::IR_NONE {
                sub = fr.sub1;
            }
            let base = self.place_project(sub, ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: fr.owner_st });
            if fr.mode == 0 {
                let mut dmf: ModuleId = 0;
                let fid = self.proj_field_node(fr.owner_st, fr.idx, &mut dmf);
                let fty = self.proj_field_ty(fr.owner_st, fr.idx);
                if fid == NODE_NONE || fty == TYPE_NONE {
                    self.fail_at("binder-escape", id);
                    return ir::IR_NONE;
                }
                let mut dmo: ModuleId = 0;
                let odn = self.proj_owner_decl(fr.owner_st, &mut dmo);
                let dao = self.p().module_ast_const(dmo);
                let mut fdata: u32 = 0;
                if dao.at_const(odn).kind == NodeKind::NODE_STRUCT && dao.ext_agg(odn).is_union {
                    fdata = ir::PJ_UNION_FIELD;
                }
                let daf = self.p().module_ast_const(dmf);
                let fsub = if daf.at_const(fid).kind == NodeKind::NODE_FIELD {
                    fid
                } else {
                    NODE_NONE
                };
                let fdata2 = pick(fsub == NODE_NONE, fr.idx as u32, fdata);
                return self.place_project(base, ir::Projection { kind: ir::PJ_FIELD, data: fdata2, sub: fsub, ty: fty });
            }
            let vk = pick(fr.mode == 1, fr.idx, fr.vidx);
            let pk = pick(fr.mode == 1, 0i64, fr.idx);
            let mut dmv: ModuleId = 0;
            let vid = self.proj_variant_node(fr.owner_st, vk, &mut dmv);
            let pty = self.proj_payload_ty(fr.owner_st, vk, pk);
            if vid == NODE_NONE || pty == TYPE_NONE {
                self.fail_at("binder-escape", id);
                return ir::IR_NONE;
            }
            let dcast = self.place_project(
                base,
                ir::Projection { kind: ir::PJ_DOWNCAST, data: vk as u32, sub: vid, ty: fr.owner_st },
            );
            let dav = self.p().module_ast_const(dmv);
            let pls = dav.at_const(vid).as_data.variant.payload;
            let pe = dav.list(pls)[pk as usize];
            let psub = pick(dav.at_const(pe).kind == NodeKind::NODE_FIELD, pe, NODE_NONE);
            return self.place_project(dcast, ir::Projection { kind: ir::PJ_FIELD, data: pk as u32, sub: psub, ty: pty });
        }
        self.fail_at("binder-member", id);
        return ir::IR_NONE;
    }

    fn meta_call_val(self: &mut Self, id: NodeId, out: &mut i64, out_dm: &mut ModuleId, out_node: &mut NodeId) i32 {
        if self.f.node(id).kind != NodeKind::NODE_CALL {
            return -1;
        }
        let d = self.f.node(id).as_data.call;
        if self.f.node(d.callee).kind != NodeKind::NODE_MEMBER {
            return -1;
        }
        let cn = *self.f.node(d.callee);
        if cn.as_member().path || cn.as_data.member.object == NODE_NONE {
            return -1;
        }
        let mobj = cn.as_data.member.object;
        if self.f.node(mobj).kind != NodeKind::NODE_IDENTIFIER {
            return -1;
        }
        let blid = self.f.a().resolution(mobj);
        if blid == NODE_NONE || self.f.node(blid).kind != NodeKind::NODE_INLINE_FOR {
            return -1;
        }
        let fi = self.proj_frame_of(blid);
        if fi < 0 {
            return -1;
        }
        let nsp = self.f.node(cn.as_data.member.member).as_data.name.text;
        let name = self.src.slice(nsp.start as usize, nsp.end as usize);
        let is_has = name == "has_meta";
        let is_b = name == "meta_bool";
        let is_i = name == "meta_int";
        let is_s = name == "meta_str";
        if !is_has && !is_b && !is_i && !is_s {
            return -1;
        }
        if d.args.len != 1 {
            return -1;
        }
        let a0 = self.f.list(d.args)[0];
        if self.f.node(a0).kind != NodeKind::NODE_LITERAL {
            return -1;
        }
        let ksp = self.f.node(a0).span;
        let key = self.src.slice((ksp.start + 1) as usize, (ksp.end - 1) as usize);
        let fr = *self.proj_frames.at(fi as usize);
        let mut dm: ModuleId = 0;
        let node = self.frame_node(fr, &mut dm);
        let mut mi: i64 = -1;
        let mut ma = MetaAttr {
            owner: NODE_NONE,
            vkind: 0,
            ival: 0,
            key: tok::Span::empty(),
            vspan: tok::Span::empty(),
        };
        if node != NODE_NONE {
            let da = self.p().module_ast_const(dm);
            let dsrc = self.p().source_of(dm as usize);
            for i in 0..da.metas.len() {
                let m2 = *da.metas.at(i);
                if m2.owner == node && dsrc.slice(m2.key.start as usize, m2.key.end as usize) == key {
                    mi = i as i64;
                    ma = m2;
                    break;
                }
            }
        }
        *out_dm = dm;
        *out_node = node;
        if is_s {
            *out = mi;
            return 2;
        }
        if is_has {
            *out = if mi >= 0 {
                1
            } else {
                0
            };
            return 0;
        }
        if is_b {
            *out = if mi >= 0 && ma.vkind == 0 && ma.ival != 0 {
                1
            } else {
                0
            };
            return 0;
        }
        *out = if mi >= 0 && ma.vkind == 1 {
            ma.ival
        } else {
            0
        };
        return 1;
    }

    pub(module) fn lower_meta_call(self: &mut Self, id: NodeId, ty: TypeId, sp: tok::Span) ir::OperandId {
        let mut v: i64 = 0;
        let mut dm: ModuleId = 0;
        let mut node = NODE_NONE;
        let k = self.meta_call_val(id, &mut v, &mut dm, &mut node);
        if k < 0 {
            return ir::IR_NONE;
        }
        if k == 2 {
            let mut rsp = tok::Span::empty();
            if v >= 0 {
                let da = self.p().module_ast_const(dm);
                let ma = *da.metas.at(v as usize);
                if ma.vkind == 2 {
                    rsp = ma.vspan;
                }
            }
            return self.const_op(
                ir::Constant {
                    kind: ir::CK_STR,
                    ty: ty,
                    val: tt::TokenType::RawStringLiteral as i64,
                    raw: rsp,
                    item: DefId { module: dm, node: node },
                },
            );
        }
        let cty = if ty != TYPE_NONE {
            ty
        } else if k == 1 {
            Ast::builtin(BuiltinType::BT_I64)
        } else {
            Ast::builtin(BuiltinType::BT_BOOL)
        };
        return self.kop(ir::CK_INT, cty, v, sp);
    }

    fn ty_has_generic(self: &Self, t: TypeId) bool {
        if t == TYPE_NONE || t == TYPE_ERROR {
            return false;
        }
        let y = *self.f.ty(t);
        if y.kind == TypeKind::TYPE_GENERIC || y.kind == TypeKind::TYPE_FIELD_PROJECTION {
            return true;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.f.instance(y.as_data.inst);
            for i in 0..it.n {
                if self.ty_has_generic(it.args[i as usize]) {
                    return true;
                }
            }
            return false;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
            return self.ty_has_generic(y.as_data.elem);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.ty_has_generic(y.as_data.arr.elem);
        }
        return false;
    }

    const fn decl_of_type(self: &Self, t: TypeId) DefId {
        if t == TYPE_NONE || t == TYPE_ERROR {
            return DefId { module: 0, node: NODE_NONE };
        }
        let y = *self.f.ty(t);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_OPAQUE {
            return DefId { module: y.module, node: y.as_data.decl };
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.f.instance(y.as_data.inst);
            return DefId { module: it.module, node: it.decl };
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    pub(module) const fn is_reflect_intrinsic_callee(self: &Self, callee: NodeId, name: str) bool {
        let mut c = callee;
        if self.f.node(c).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            c = self.f.node(c).as_data.specialization.expression;
        }
        if self.f.node(c).kind != NodeKind::NODE_MEMBER || !self.f.node(c).as_member().path {
            return false;
        }
        if self.f.res(c).node != NODE_NONE {
            return false;
        }
        let ob = self.f.node(c).as_data.member.object;
        let mem = self.f.node(c).as_data.member.member;
        if self.f.node(mem).kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let od = self.f.res(ob);
        if od.node == NODE_NONE || !self.p().modules[od.module as usize].prelude {
            return false;
        }
        let oa = self.p().module_ast_const(od.module);
        if oa.at_const(od.node).kind != NodeKind::NODE_STRUCT {
            return false;
        }
        let onm = oa.at_const(oa.ext_name(od.node)).as_data.name.text;
        let osrc = self.p().source_of(od.module as usize);
        if osrc.slice(onm.start as usize, onm.end as usize) != "Reflect" {
            return false;
        }
        let s = self.f.node(mem).as_data.name.text;
        return (s.end - s.start) as usize == name.len() && self.src.slice(s.start as usize, s.end as usize) == name;
    }

    // Decode a compile-time custom-attribute reflection call (`has_attr`, `attr`, `attrs`, `fn_*`, `annotated`,
    // `annotated_fns`) into `(out_kind, out_def, out_at, out_gen)`.
    // Returns true iff `id` matches a reflection attribute query; sets `out_gen` when type arguments remain generic.
    fn custom_attr_call_info(
        self: &mut Self,
        id: NodeId,
        out_kind: &mut i32,
        out_def: &mut DefId,
        out_at: &mut TypeId,
        out_gen: &mut bool,
    ) bool {
        // Phase 1: match `binder.has_attr/attr/attrs<A>()` inside an active `inline for` projection frame.
        *out_kind = -1;
        *out_def = DefId { module: 0, node: NODE_NONE };
        *out_at = TYPE_NONE;
        *out_gen = false;
        if self.f.node(id).kind != NodeKind::NODE_CALL {
            return false;
        }
        let d = self.f.node(id).as_data.call;
        let ck = self.f.node(d.callee).kind;
        if ck == NodeKind::NODE_MEMBER && !self.f.node(d.callee).as_member().path && d.args.len == 0 {
            let cn = *self.f.node(d.callee);
            if cn.as_data.member.targs.len == 1 && cn.as_data.member.object != NODE_NONE {
                let mobj = cn.as_data.member.object;
                if self.f.node(mobj).kind == NodeKind::NODE_IDENTIFIER {
                    let blid = self.f.a().resolution(mobj);
                    if blid != NODE_NONE && self.f.node(blid).kind == NodeKind::NODE_INLINE_FOR {
                        let fi = self.proj_frame_of(blid);
                        if fi >= 0 {
                            let nsp = self.f.node(cn.as_data.member.member).as_data.name.text;
                            let name = self.src.slice(nsp.start as usize, nsp.end as usize);
                            let k = if name == "has_attr" {
                                0
                            } else if name == "attr" {
                                1
                            } else if name == "attrs" {
                                2
                            } else {
                                -1
                            };
                            if k >= 0 {
                                let mut raw_at = TYPE_NONE;
                                switch self.f.type_args_opt(id) {
                                    Some(mu) => {
                                        if mu.n >= 1 {
                                            raw_at = mu.args[0];
                                        }
                                    },
                                    None => {},
                                }
                                let at = self.env_subst_ty(self.proj_subst_ty(raw_at));
                                let fr = *self.proj_frames.at(fi as usize);
                                let mut dm: ModuleId = 0;
                                let fnode = self.frame_node(fr, &mut dm);
                                *out_kind = k;
                                *out_def = DefId { module: dm, node: fnode };
                                *out_at = at;
                                *out_gen = at == TYPE_NONE || self.ty_has_generic(at);
                                return true;
                            }
                        }
                    }
                }
            }
        }
        // Phase 2: match type-level (`has_attr<T, A>`), function-level (`fn_has_attr<A>(f)`), and global `annotated<A>()` queries.
        let tk = if d.args.len == 0 && self.is_reflect_intrinsic_callee(d.callee, "has_attr") {
            0
        } else if d.args.len == 0 && self.is_reflect_intrinsic_callee(d.callee, "attr") {
            1
        } else if d.args.len == 0 && self.is_reflect_intrinsic_callee(d.callee, "attrs") {
            2
        } else {
            -1
        };
        if tk >= 0 {
            let mut raw_t = TYPE_NONE;
            let mut raw_at = TYPE_NONE;
            switch self.f.type_args_opt(id) {
                Some(mu) => {
                    if mu.n >= 2 {
                        raw_t = mu.args[0];
                        raw_at = mu.args[1];
                    }
                },
                None => {},
            }
            let tt = self.env_subst_ty(self.proj_subst_ty(raw_t));
            let at = self.env_subst_ty(self.proj_subst_ty(raw_at));
            let gen = tt == TYPE_NONE || at == TYPE_NONE || self.ty_has_generic(tt) || self.ty_has_generic(at);
            *out_kind = tk;
            *out_def = if gen {
                DefId { module: 0, node: NODE_NONE }
            } else {
                self.decl_of_type(tt)
            };
            *out_at = at;
            *out_gen = gen;
            return true;
        }
        let fk = if d.args.len == 1 && self.is_reflect_intrinsic_callee(d.callee, "fn_has_attr") {
            0
        } else if d.args.len == 1 && self.is_reflect_intrinsic_callee(d.callee, "fn_attr") {
            1
        } else if d.args.len == 1 && self.is_reflect_intrinsic_callee(d.callee, "fn_attrs") {
            2
        } else {
            -1
        };
        if fk >= 0 {
            let mut raw_at = TYPE_NONE;
            switch self.f.type_args_opt(id) {
                Some(mu) => {
                    if mu.n >= 1 {
                        raw_at = mu.args[0];
                    }
                },
                None => {},
            }
            let at = self.env_subst_ty(self.proj_subst_ty(raw_at));
            let mut fn_arg = self.f.list(d.args)[0];
            if self.f.node(fn_arg).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                fn_arg = self.f.node(fn_arg).as_data.specialization.expression;
            }
            let mut fdef = self.f.res(fn_arg);
            if (fdef.node == NODE_NONE || self.decl_kind(fdef) != NodeKind::NODE_FUNCTION) && self.f.node(fn_arg).kind == NodeKind::NODE_MEMBER && self.f.node(
                fn_arg,
            ).as_member().path {
                fdef = self.f.res(self.f.node(fn_arg).as_data.member.member);
            }
            *out_kind = fk;
            *out_def = fdef;
            *out_at = at;
            *out_gen = at == TYPE_NONE || self.ty_has_generic(at);
            return true;
        }
        let ak = if d.args.len == 0 && self.is_reflect_intrinsic_callee(d.callee, "annotated") {
            3
        } else if d.args.len == 0 && self.is_reflect_intrinsic_callee(d.callee, "annotated_fns") {
            4
        } else {
            -1
        };
        if ak >= 0 {
            let mut raw_at = TYPE_NONE;
            switch self.f.type_args_opt(id) {
                Some(mu) => {
                    if mu.n >= 1 {
                        raw_at = mu.args[0];
                    }
                },
                None => {},
            }
            let at = self.env_subst_ty(self.proj_subst_ty(raw_at));
            *out_kind = ak;
            *out_def = DefId { module: 0, node: NODE_NONE };
            *out_at = at;
            *out_gen = at == TYPE_NONE || self.ty_has_generic(at);
            return true;
        }
        return false;
    }

    pub(module) fn custom_attr_cond(self: &mut Self, cond: NodeId) i32 {
        let k = self.f.node(cond).kind;
        if k == NodeKind::NODE_CALL {
            let mut ck = -1;
            let mut def = DefId { module: 0, node: NODE_NONE };
            let mut at = TYPE_NONE;
            let mut gen = false;
            if self.custom_attr_call_info(cond, &mut ck, &mut def, &mut at, &mut gen) && ck == 0 {
                if gen {
                    self.body.has_reflect = true;
                    return -1;
                }
                let has = def.node != NODE_NONE && rnd::decl_has_custom_attr(
                    self.p(),
                    def.module,
                    def.node,
                    self.module,
                    at,
                );
                return ast::pick(has, 1, 0);
            }
            return -1;
        }
        if k == NodeKind::NODE_UNARY && self.f.node(cond).as_unary().op == tt::TokenType::Bang {
            let inner = self.custom_attr_cond(self.f.node(cond).as_data.unary.operand);
            if inner >= 0 {
                return 1 - inner;
            }
            return -1;
        }
        if k == NodeKind::NODE_BINARY {
            let b = self.f.node(cond).as_binary();
            if b.op == tt::TokenType::AmpersandAmpersand {
                let l = self.custom_attr_cond(b.left);
                if l == 0 {
                    return 0;
                }
                let r = self.custom_attr_cond(b.right);
                if l == 1 && r >= 0 {
                    return r;
                }
                return -1;
            }
            if b.op == tt::TokenType::PipePipe {
                let l = self.custom_attr_cond(b.left);
                if l == 1 {
                    return 1;
                }
                let r = self.custom_attr_cond(b.right);
                if l == 0 && r >= 0 {
                    return r;
                }
                return -1;
            }
        }
        return -1;
    }

    pub(module) fn lower_custom_attr_call(self: &mut Self, id: NodeId, ty: TypeId, sp: tok::Span, dest: ir::PlaceId) ir::OperandId {
        let mut ck = -1;
        let mut def = DefId { module: 0, node: NODE_NONE };
        let mut at = TYPE_NONE;
        let mut gen = false;
        if !self.custom_attr_call_info(id, &mut ck, &mut def, &mut at, &mut gen) {
            return ir::IR_NONE;
        }
        if gen {
            self.body.has_reflect = true;
        }
        if ck == 0 {
            let has = !gen && def.node != NODE_NONE && rnd::decl_has_custom_attr(
                self.p(),
                def.module,
                def.node,
                self.module,
                at,
            );
            let cty = if ty != TYPE_NONE {
                ty
            } else {
                Ast::builtin(BuiltinType::BT_BOOL)
            };
            return self.kop(ir::CK_INT, cty, pick(has, 1i64, 0i64), sp);
        }
        let ik = if ck == 1 {
            ir::IN_CUSTOM_ATTR
        } else if ck == 2 {
            ir::IN_CUSTOM_ATTRS
        } else if ck == 3 {
            ir::IN_ANNOTATED
        } else {
            ir::IN_ANNOTATED_FNS
        };
        let mut rv = ir::rv(ir::RV_INTRINSIC, 0, at, ik, ty);
        if !gen {
            rv.item = def;
        }
        return self.rv_out(dest, rv, sp);
    }

    fn binder_cond(self: &mut Self, cond: NodeId) i32 {
        let k = self.f.node(cond).kind;
        if k == NodeKind::NODE_CALL {
            let mut mv: i64 = 0;
            let mut mdm: ModuleId = 0;
            let mut mnode = NODE_NONE;
            if self.meta_call_val(cond, &mut mv, &mut mdm, &mut mnode) == 0 {
                return ast::pick(mv != 0, 1, 0);
            }
            return -1;
        }
        if k == NodeKind::NODE_UNARY && self.f.node(cond).as_unary().op == tt::TokenType::Bang {
            let inner = self.binder_cond(self.f.node(cond).as_data.unary.operand);
            if inner >= 0 {
                return 1 - inner;
            }
            return -1;
        }
        if k != NodeKind::NODE_BINARY {
            return -1;
        }
        let b = self.f.node(cond).as_binary();
        {
            let mut mmv: i64 = 0;
            let mut mdm2: ModuleId = 0;
            let mut mn2 = NODE_NONE;
            let mut mside = b.left;
            let mut mk2 = self.meta_call_val(mside, &mut mmv, &mut mdm2, &mut mn2);
            if mk2 < 0 {
                mside = b.right;
                mk2 = self.meta_call_val(mside, &mut mmv, &mut mdm2, &mut mn2);
            }
            if mk2 == 0 || mk2 == 1 {
                let mlit = pick(mside == b.left, b.right, b.left);
                return self.binder_cond_cmp(cond, mmv, mlit, mside == b.left);
            }
            if mk2 == 2 && (b.op == tt::TokenType::EqualEqual || b.op == tt::TokenType::BangEqual) {
                let mlit2 = pick(mside == b.left, b.right, b.left);
                let ln = *self.f.node(mlit2);
                if ln.kind == NodeKind::NODE_LITERAL && ln.as_literal().token_type == tt::TokenType::StringLiteral {
                    let want = self.src.slice((ln.span.start + 1) as usize, (ln.span.end - 1) as usize);
                    let mut eqv = false;
                    if mmv >= 0 {
                        let da3 = self.p().module_ast_const(mdm2);
                        let ma3 = *da3.metas.at(mmv as usize);
                        if ma3.vkind == 2 {
                            let dsrc3 = self.p().source_of(mdm2 as usize);
                            eqv = dsrc3.slice(ma3.vspan.start as usize, ma3.vspan.end as usize) == want;
                        }
                    } else {
                        eqv = want.len() == 0;
                    }
                    if b.op == tt::TokenType::BangEqual {
                        eqv = !eqv;
                    }
                    return ast::pick(eqv, 1, 0);
                }
                return -1;
            }
        }
        let mut mem = b.left;
        let mut lit = b.right;
        if self.f.node(mem).kind != NodeKind::NODE_MEMBER {
            mem = b.right;
            lit = b.left;
        }
        if self.f.node(mem).kind != NodeKind::NODE_MEMBER || self.f.node(mem).as_member().path {
            return -1;
        }
        let obj = self.f.node(mem).as_data.member.object;
        if self.f.node(obj).kind != NodeKind::NODE_IDENTIFIER {
            return -1;
        }
        let lid = self.f.a().resolution(obj);
        if lid == NODE_NONE || self.f.node(lid).kind != NodeKind::NODE_INLINE_FOR {
            return -1;
        }
        let fi = self.proj_frame_of(lid);
        if fi < 0 {
            return -1;
        }
        let fr = *self.proj_frames.at(fi as usize);
        let msp = self.f.node(self.f.node(mem).as_data.member.member).as_data.name.text;
        let mname = self.src.slice(msp.start as usize, msp.end as usize);
        let mut mv: i64 = 0;
        if mname == "index" || fr.mode == 1 && mname == "tag" {
            mv = if fr.mode == 1 && mname == "tag" {
                self.proj_tag_val(fr.owner_st, fr.idx)
            } else {
                fr.idx
            };
        } else if fr.mode == 1 && mname == "payload" {
            let mut dmx: ModuleId = 0;
            let vid = self.proj_variant_node(fr.owner_st, fr.idx, &mut dmx);
            if vid == NODE_NONE {
                return -1;
            }
            let dax = self.p().module_ast_const(dmx);
            mv = dax.at_const(vid).as_data.variant.payload.len;
        } else {
            return -1;
        }
        return self.binder_cond_cmp(cond, mv, lit, mem == b.left);
    }

    pub(module) fn bc_cond(self: &mut Self, cond: NodeId) i32 {
        let pk = self.p();
        if pk.build_module < 0 || pk.cir == null || self.bc_closed(cond, pk.build_module, 0) != 2 {
            return -1;
        }
        let cev = unsafe &mut *(pk.cir as *mut iri::Interp);
        let v = cev.eval(self.module, cond);
        if v.kind != iri::IV_BOOL {
            return -1;
        }
        return (v.i != 0) as i32;
    }

    fn bc_closed(self: &Self, nid: NodeId, bm: i32, depth: u32) i32 {
        if nid == NODE_NONE || depth > 24 {
            return 0;
        }
        let n = *self.f.node(nid);
        if n.kind == NodeKind::NODE_LITERAL {
            return 1;
        }
        if n.kind == NodeKind::NODE_UNARY {
            return self.bc_closed(n.as_data.unary.operand, bm, depth + 1);
        }
        if n.kind == NodeKind::NODE_CAST {
            return self.bc_closed(n.as_data.cast.expression, bm, depth + 1);
        }
        if n.kind == NodeKind::NODE_BINARY {
            let l = self.bc_closed(n.as_data.binary.left, bm, depth + 1);
            if l == 0 {
                return 0;
            }
            let r = self.bc_closed(n.as_data.binary.right, bm, depth + 1);
            return if r == 0 {
                0
            } else if l > r {
                l
            } else {
                r
            };
        }
        if n.kind != NodeKind::NODE_IDENTIFIER && (n.kind != NodeKind::NODE_MEMBER || !n.as_member().path) {
            return 0;
        }
        let d = self.f.res(nid);
        if d.node == NODE_NONE {
            return 0;
        }
        let dn = self.p().module_ast_const(d.module).at_const(d.node);
        if dn.kind == NodeKind::NODE_VARIANT {
            return 1;
        }
        if dn.kind != NodeKind::NODE_CONST || dn.as_const_def().is_static_mut || dn.as_const_def().is_extern {
            return 0;
        }
        return ast::pick(d.module as i32 == bm, 2, 1);
    }

    pub(module) fn bc_profile_arm(self: &Self, d: MatchData) NodeId {
        let pk = self.p();
        let vn = self.f.node(d.value);
        if vn.kind != NodeKind::NODE_IDENTIFIER || self.f.res(d.value).module as i32 != pk.build_module {
            return NODE_NONE;
        }
        let sp = vn.as_data.name.text;
        if bc_index(self.src.slice(sp.start as usize, sp.end as usize)) != BC_PROFILE {
            return NODE_NONE;
        }
        let mut taken = NODE_NONE;
        for i in 0..d.arms.len {
            let ad = self.f.node(self.f.list(d.arms)[i as usize]).as_data.match_arm;
            if ad.guard != NODE_NONE {
                return NODE_NONE;
            }
            let pn = *self.f.node(ad.pattern);
            let mut hit = self.bc_profile_hit(ad.pattern, pk.profile_name());
            if pn.kind == NodeKind::NODE_PATTERN_OR {
                hit = 0;
                for j in 0..pn.as_data.pattern.children.len {
                    let h = self.bc_profile_hit(self.f.list(pn.as_data.pattern.children)[j as usize], pk.profile_name());
                    if h < 0 {
                        return NODE_NONE;
                    }
                    hit = hit | h;
                }
            }
            if hit < 0 {
                return NODE_NONE;
            }
            if hit == 1 && taken == NODE_NONE {
                taken = ad.body;
            }
        }
        return taken;
    }

    fn bc_profile_hit(self: &Self, pat: NodeId, name: str) i32 {
        let pn = self.f.node(pat);
        if pn.kind == NodeKind::NODE_PATTERN_WILDCARD {
            return 1;
        }
        if pn.kind != NodeKind::NODE_PATTERN_LITERAL {
            return -1;
        }
        let ln = self.f.node(pn.as_data.single.value);
        if ln.kind != NodeKind::NODE_LITERAL || ln.as_literal().token_type != tt::TokenType::StringLiteral {
            return -1;
        }
        let raw = ln.as_data.literal.raw;
        let text = self.src.slice(raw.start as usize + 1, raw.end as usize - 1);
        if text.find_byte(b'\\') >= 0 {
            return -1;
        }
        return (text == name) as i32;
    }

    fn zst_cond(self: &mut Self, cond: NodeId) i32 {
        let n = *self.f.node(cond);
        if n.kind != NodeKind::NODE_BINARY {
            return -1;
        }
        let bd = n.as_binary();
        let lk = self.f.node(bd.left).kind;
        let rk = self.f.node(bd.right).kind;
        let lm = lk == NodeKind::NODE_SIZEOF || lk == NodeKind::NODE_ALIGNOF;
        let rm9 = rk == NodeKind::NODE_SIZEOF || rk == NodeKind::NODE_ALIGNOF;
        if !lm && !rm9 {
            return -1;
        }
        let mn = pick(lm, bd.left, bd.right);
        let ln = pick(lm, bd.right, bd.left);
        let measured = self.nty(self.f.node(mn).as_data.single.value);
        if measured == TYPE_NONE {
            return -1;
        }
        {
            if self.p().cir == null {
                return -1;
            }
            let cev0 = unsafe &mut *(self.p().cir as *mut iri::Interp);
            let cv0 = cev0.eval(self.module, ln);
            if cv0.kind != iri::IV_INT || cv0.i != 0 {
                return -1;
            }
        }
        let ne = self.env.len();
        let mut frames = Vector::<lay::LayoutEnv>::new();
        frames.reserve(ne);
        for i in 0..ne {
            let sb = *self.env.at(ne - 1 - i);
            let mut fr9 = lay::LayoutEnv {
                parent: null,
                penv: null,
                pmod: sb.pm,
                params: [NODE_NONE; 8],
                argm: sb.am,
                args: [0; 8],
                n: 1,
            };
            fr9.params[0] = sb.pnode;
            fr9.args[0] = sb.at;
            frames.push(fr9);
        }
        for i in 0..ne {
            if i + 1 < ne {
                let pp9: *const lay::LayoutEnv = frames.at(i + 1);
                frames[i].parent = pp9;
                frames[i].penv = pp9;
            }
        }
        let head = if ne != 0 {
            frames.at(0) as *const lay::LayoutEnv
        } else {
            null
        };
        let lo = self.lay.layout_of(self.module, measured, head, 0);
        if !lo.ok && lo.unbound {
            self.body.has_zst_cond = true;
            return -1;
        }
        let mk = self.f.node(mn).kind;
        let mv = if !lo.ok {
            1i64
        } else if mk == NodeKind::NODE_SIZEOF {
            lo.size as i64
        } else {
            lo.align as i64
        };
        let r = self.binder_cond_cmp(cond, mv, ln, lm);
        if r < 0 {
            self.body.has_zst_cond = true;
        }
        return r;
    }

    fn binder_cond_cmp(self: &mut Self, cond: NodeId, mv: i64, lit: NodeId, mem_left: bool) i32 {
        if self.p().cir == null {
            return -1;
        }
        let cev = unsafe &mut *(self.p().cir as *mut iri::Interp);
        let cv = cev.eval(self.module, lit);
        if cv.kind != iri::IV_INT {
            return -1;
        }
        let a = pick(mem_left, mv, cv.i);
        let b = pick(mem_left, cv.i, mv);
        let op = self.f.node(cond).as_binary().op;
        let mut r = false;
        if op == tt::TokenType::EqualEqual {
            r = a == b;
        } else if op == tt::TokenType::BangEqual {
            r = a != b;
        } else if op == tt::TokenType::LessThan {
            r = a < b;
        } else if op == tt::TokenType::GreaterThan {
            r = a > b;
        } else if op == tt::TokenType::LessThanEqual {
            r = a <= b;
        } else if op == tt::TokenType::GreaterThanEqual {
            r = a >= b;
        } else {
            return -1;
        }
        return r as i32;
    }

    fn expand_binder(self: &mut Self, id: NodeId) bool {
        let d = self.f.ext_for(id);
        let pt = self.nty(id);
        if pt == TYPE_NONE || self.f.ty(pt).kind != TypeKind::TYPE_FIELD_PROJECTION {
            return false;
        }
        let cd = self.f.node(d.iterable).as_data.call;
        let mut cl = cd.callee;
        if self.f.node(cl).kind == NodeKind::NODE_MEMBER {
            cl = self.f.node(cl).as_data.member.member;
        }
        let csp = self.f.node(cl).as_data.name.text;
        let cname = self.src.slice(csp.start as usize, csp.end as usize);
        let mut mode: u8 = 0;
        if cname == "variants" {
            mode = 1;
        } else if cname == "payloads" {
            mode = 2;
        }
        let mut orm = self.module;
        let mut ort = self.f.ty(pt).as_data.proj.owner;
        if !self.env_resolve(self.f.ty(pt).as_data.proj.owner, &mut orm, &mut ort) {
            return false;
        }
        let mut owner = self.reintern_ty(orm, ort);
        if self.env.len() != 0 || self.p().has_gen_syntax {
            owner = self.env_subst_ty(owner);
        }
        let mut dm0: ModuleId = 0;
        let od0 = self.proj_owner_decl(owner, &mut dm0);
        if od0 == NODE_NONE {
            return concrete_kind(self.f.ty(owner).kind);
        }
        if self.p().has_gen_syntax {
            let da0 = self.p().module_ast_const(dm0);
            if da0.at_const(od0).kind == NodeKind::NODE_STRUCT && da0.ext_agg(od0).is_generative {
                return false;
            }
        }
        let mut sub0 = ir::IR_NONE;
        let mut sub1 = ir::IR_NONE;
        let sp = self.f.node(id).span;
        if mode == 2 {
            let pav = self.f.list(cd.args)[0];
            let outer = self.f.a().resolution(pav);
            let ofi = self.proj_frame_of(outer);
            if ofi < 0 {
                return false;
            }
            sub0 = self.proj_frames.at(ofi as usize).sub0;
            sub1 = self.proj_frames.at(ofi as usize).sub1;
            let vk = self.proj_frames.at(ofi as usize).idx;
            let mut dmv: ModuleId = 0;
            let vid = self.proj_variant_node(owner, vk, &mut dmv);
            if vid == NODE_NONE {
                return false;
            }
            let dav = self.p().module_ast_const(dmv);
            let np = dav.at_const(vid).as_data.variant.payload.len;
            let mut k: i64 = 0;
            while k < np as i64 {
                self.proj_frames.push(
                    ProjFrame { binder: id, idx: k, vidx: vk, mode: 2, sub0: sub0, sub1: sub1, owner_st: owner },
                );
                self.unrolled_body(d.body, id, k != 0);
                let _ = self.proj_frames.pop();
                if self.err.len() != 0 {
                    return true;
                }
                k += 1;
            }
            return true;
        }
        for i in 0..cd.args.len {
            let a = self.f.list(cd.args)[i as usize];
            let op = self.lower_expr(a);
            if op == ir::IR_NONE {
                return true;
            }
            let pl = self.spill(op, sp);
            if i == 0 {
                sub0 = pl;
            } else {
                sub1 = pl;
            }
        }
        let mut k: i64 = 0;
        loop {
            let mut dmk: ModuleId = 0;
            let nk = if mode == 1 {
                self.proj_variant_node(owner, k, &mut dmk)
            } else {
                self.proj_field_node(owner, k, &mut dmk)
            };
            if nk == NODE_NONE {
                break;
            }
            self.proj_frames.push(
                ProjFrame { binder: id, idx: k, vidx: 0, mode: mode, sub0: sub0, sub1: sub1, owner_st: owner },
            );
            self.unrolled_body(d.body, id, k != 0);
            let _ = self.proj_frames.pop();
            if self.err.len() != 0 {
                return true;
            }
            k += 1;
        }
        return true;
    }

    fn eval_bound(self: &mut Self, node: NodeId, out: &mut i64) bool {
        if node == NODE_NONE {
            return false;
        }
        let cev = unsafe &mut *(self.p().cir as *mut iri::Interp);
        let cv = cev.eval(self.module, node);
        if cv.kind == iri::IV_INT {
            *out = cv.i;
            return true;
        }
        let d = self.f.res(node);
        if d.node != NODE_NONE {
            let mut i = self.env.len();
            while i > 0 {
                i -= 1;
                let sb = *self.env.at(i);
                if sb.pm == d.module && sb.pnode == d.node {
                    let y = *self.p().module_ast_const(sb.am).type_at(sb.at);
                    if y.kind == TypeKind::TYPE_CONST {
                        *out = y.as_data.value;
                        return true;
                    }
                    return false;
                }
            }
        }
        return self.fold_reflect_bound(node, out);
    }

    pub(module) const fn node_name_eq(self: &Self, id: NodeId, name: str) bool {
        let sp = self.f.node(id).as_data.name.text;
        if sp.end <= sp.start {
            return false;
        }
        return self.src.slice(sp.start as usize, sp.end as usize) == name;
    }

    fn fold_reflect_bound(self: &mut Self, node: NodeId, out: &mut i64) bool {
        let n = *self.f.node(node);
        if n.kind != NodeKind::NODE_MEMBER {
            return false;
        }
        let md = n.as_member();
        if !self.node_name_eq(md.member, "len") {
            return false;
        }
        let objn = *self.f.node(md.object);
        if objn.kind != NodeKind::NODE_MEMBER {
            return false;
        }
        let md2 = objn.as_member();
        let is_fields = self.node_name_eq(md2.member, "fields");
        if !is_fields && !self.node_name_eq(md2.member, "variants") {
            return false;
        }
        let call = *self.f.node(md2.object);
        if call.kind != NodeKind::NODE_CALL {
            return false;
        }
        if !self.is_intrinsic_callee(call.as_data.call.callee, "type_info") {
            return false;
        }
        let mut tt = TYPE_NONE;
        switch self.f.type_args_opt(md2.object) {
            Some(mu) => {
                if mu.n == 0 {
                    return false;
                }
                tt = mu.args[0];
            },
            None => {
                return false;
            },
        }
        let mut tm = self.module;
        if !self.env_resolve(tt, &mut tm, &mut tt) {
            return false;
        }
        let y = *self.p().module_ast_const(tm).type_at(tt);
        let mut dm = tm;
        let mut dn = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dm = y.module;
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.p().module_ast_const(tm).instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
        }
        if dn == NODE_NONE {
            return false;
        }
        let cev = unsafe &mut *(self.p().cir as *mut iri::Interp);
        *out = if is_fields {
            cev.field_count(dm, dn)
        } else {
            cev.variant_count_of(dm, dn)
        };
        return true;
    }

    // Lower a `for` or `inline for` loop into Core IR blocks, dispatching across reflection binders,
    // reversed ranges, `Iterator` protocols, range values, indexed views, unrolled inline ranges, and
    // general range loops (emitting `RangeLoop` metadata and chunked safepoints for counted ranges).
    fn lower_for(self: &mut Self, id: NodeId) {
        // Phase 1: dispatch reflection `inline for`, reversed ranges, iterator calls, range values, and indexed containers.
        let d = self.f.ext_for(id);
        let sp = self.f.node(id).span;
        if self.f.node(d.iterable).kind == NodeKind::NODE_CALL {
            let cd = self.f.node(d.iterable).as_data.call;
            let ci2 = self.f.call_info(d.iterable);
            let mut resolved = false;
            switch ci2 {
                Some(v2) => {
                    resolved = ci_decl(v2) != NODE_NONE;
                },
                None => {},
            }
            if !resolved && self.f.res(cd.callee).node == NODE_NONE {
                self.for_open(id);
                if self.expand_binder(id) {
                    self.for_close(id);
                    return;
                }
                self.body.has_reflect = true;
                let ity = self.nty(id);
                let mut argv = self.avget();
                for i in 0..cd.args.len {
                    let a = self.f.list(cd.args)[i as usize];
                    let op = self.lower_expr(a);
                    if op == ir::IR_NONE {
                        return;
                    }
                    argv.push(op);
                }
                let fresh = self.pool_ops(&argv);
                let kept = argv.len() as u32;
                self.avput(argv);
                let l = self.for_binding(id, d.binding, ity, false, sp);
                let pl = self.place_of_local(l);
                self.assign(pl, ir::rv(ir::RV_INTRINSIC, fresh, kept, ir::IN_REFLECT, ity), sp);
                self.tp(ir::TP_BODY_START, 1, id);
                self.lower_stmt(d.body);
                self.tp(ir::TP_BODY_END, 0, id);
                self.for_close(id);
                return;
            }
        }
        let rr = self.rev_range(id);
        if rr != NODE_NONE {
            self.for_open(id);
            self.lower_for_rev(id, rr);
            self.for_close(id);
            return;
        }
        if self.f.node(d.iterable).kind != NodeKind::NODE_RANGE {
            switch self.f.call_info(id) {
                Some(ci) => {
                    self.for_open(id);
                    self.lower_for_iter(id, DefId { module: ci_module(ci), node: ci_decl(ci) });
                    self.for_close(id);
                    return;
                },
                None => {},
            }
            let ity = self.nty(d.iterable);
            let ik = self.f.ty(ity).kind;
            if ik == TypeKind::TYPE_INSTANCE && self.is_range_instance(ity) {
                self.for_open(id);
                self.lower_for_range_value(id);
                self.for_close(id);
                return;
            }
            if ik == TypeKind::TYPE_ARRAY || ik == TypeKind::TYPE_SLICE || ik == TypeKind::TYPE_INSTANCE {
                self.for_open(id);
                self.lower_for_indexed(id);
                self.for_close(id);
                return;
            }
            self.fail_at("for-iterable", id);
            return;
        }
        // Phase 2: unroll constant-bounded `inline for` over a literal range via CTFE when bounds evaluate statically.
        let rd = self.f.node(d.iterable).as_pattern_range();
        let ity = self.nty(id);
        if self.f.node(id).kind == NodeKind::NODE_INLINE_FOR && self.p().cir != null {
            let mut lo: i64 = 0;
            let mut hi: i64 = 0;
            let lok = rd.start == NODE_NONE || self.eval_bound(rd.start, &mut lo);
            let hok = self.eval_bound(rd.end, &mut hi);
            if !(lok && hok) {
                self.body.has_reflect = true;
            }
            if lok && hok {
                self.for_open(id);
                if rd.inclusive {
                    hi += 1;
                }
                let mut v = lo;
                while v < hi {
                    let l = self.for_binding(id, d.binding, ity, false, sp);
                    let cvo = self.kop(ir::CK_INT, ity, v, sp);
                    let rvc = self.rv_use(cvo, ity);
                    self.assign(self.place_of_local(l), rvc, sp);
                    self.unrolled_body(d.body, id, v != lo);
                    if self.err.len() != 0 {
                        return;
                    }
                    v += 1;
                }
                self.for_close(id);
                return;
            }
        }
        // Phase 3: lower runtime range loop (init, header/contracts, tiny/counted safepoint chunking, body, and step).
        self.for_open(id);
        let sop: ir::OperandId = if rd.start != NODE_NONE {
            self.lower_expr(rd.start)
        } else {
            self.kop(ir::CK_INT, ity, 0, sp)
        };
        if sop == ir::IR_NONE {
            return;
        }
        let mut epl = ir::IR_NONE;
        let mut ecst = ir::IR_NONE;
        if rd.end != NODE_NONE {
            let eop = self.lower_expr(rd.end);
            if eop == ir::IR_NONE {
                return;
            }
            let eo = *self.t.operands.at(eop as usize);
            if eo.kind == ir::OP_CONST {
                ecst = eo.data;
            } else {
                epl = self.spill(eop, sp);
            }
        }
        let l = self.for_binding(id, d.binding, ity, true, sp);
        let ipl = self.place_of_local(l);
        let rv0 = self.rv_use(sop, ity);
        self.assign(ipl, rv0, sp);
        let (head, body_b, step, exit) = self.open_loop_blocks(sp);
        self.lower_contracts(id, CT_INVARIANT, sp);
        self.lower_contracts(id, CT_DECREASES, sp);
        if !self.binding_mut(d.binding) {
            let end_k = pick(rd.end != NODE_NONE && epl == ir::IR_NONE, ecst, ir::IR_NONE);
            self.body.ranges.push(ir::RangeLoop { head: head, ind: l, end_pl: epl, end_k: end_k });
        }
        let mut tiny = false;
        if rd.end != NODE_NONE && ecst != ir::IR_NONE && self.counted_ty(ity) && !self.binding_mut(d.binding) && self.loop_ticks() {
            let cancel_on = self.in_defer == 0 && self.chk_mask == 0 && self.p().cancel_used && self.chk_enabled();
            let so = *self.t.operands.at(sop as usize);
            let ec = *self.t.constants.at(ecst as usize);
            if !cancel_on && so.kind == ir::OP_CONST && self.t.constants.at(so.data as usize).kind == ir::CK_INT && ec.kind == ir::CK_INT {
                let lo = self.t.constants.at(so.data as usize).val;
                let hi = ec.val;
                let lim: u64 = pick(rd.inclusive, 63u64, 64u64);
                let sg = !bt_is_unsigned(self.f.ty(ity).builtin());
                tiny = if sg {
                    lo <= hi && (hi as u64).wrapping_sub(lo as u64) <= lim
                } else {
                    lo as u64 <= hi as u64 && hi as u64 - lo as u64 <= lim
                };
            }
        }
        let counted = !tiny && rd.end != NODE_NONE && !rd.inclusive && self.counted_ty(ity) && !self.binding_mut(
            d.binding,
        ) && self.loop_ticks();
        let mut pre = ir::IR_NONE;
        let mut inner = ir::IR_NONE;
        if rd.end == NODE_NONE {
            self.seal(ir::goto_term(body_b, sp), body_b);
        } else {
            let iop = self.copy_op(ipl);
            let eop2 = self.range_end(ecst, epl);
            let cmp_op = pick(rd.inclusive, tt::TokenType::LessThanEqual, tt::TokenType::LessThan);
            let cop = self.bool_bin(iop, eop2, cmp_op, sp);
            self.branch_bool(cop, body_b, exit, sp);
            if counted {
                inner = self.chunk_open(sp, &mut pre);
            }
        }
        self.loop_body(
            d.label,
            exit,
            step,
            0,
            d.body,
            id,
            sp,
            self.scope_locals.len(),
            self.defers.len(),
            !counted && !tiny,
        );
        self.seal(ir::goto_term(step, sp), step);
        if tiny && !self.chunk_free(body_b) {
            self.safepoint(sp);
        }
        if rd.inclusive {
            let eop3 = self.range_end(ecst, epl);
            let more = self.cmp_test(ipl, eop3, tt::TokenType::LessThan, sp);
            let inc = self.open_block();
            self.branch_bool(more, inc, exit, sp);
        }
        let iop2 = self.copy_op(ipl);
        let one = self.kop(ir::CK_INT, ity, 1, sp);
        self.assign(ipl, ir::rv(ir::RV_BINARY, iop2, one, tt::TokenType::Plus as u8, ity), sp);
        self.seal(ir::goto_term(head, sp), exit);
        if counted {
            let eop4 = self.range_end(ecst, epl);
            self.chunk_close(pre, inner, step, ipl, eop4, head, exit, sp);
        }
        self.for_close(id);
    }

    fn rev_range(self: &mut Self, id: NodeId) NodeId {
        let d = self.f.ext_for(id);
        if self.f.node(id).kind == NodeKind::NODE_INLINE_FOR || self.f.node(d.iterable).kind != NodeKind::NODE_CALL {
            return NODE_NONE;
        }
        let cd = self.f.node(d.iterable).as_data.call;
        if cd.args.len != 1 || !self.counted_ty(self.nty(id)) || self.binding_mut(d.binding) {
            return NODE_NONE;
        }
        let r = self.f.list(cd.args)[0];
        if self.f.node(r).kind != NodeKind::NODE_RANGE {
            return NODE_NONE;
        }
        let rd = self.f.node(r).as_pattern_range();
        if rd.inclusive || rd.start == NODE_NONE || rd.end == NODE_NONE {
            return NODE_NONE;
        }
        let t = switch self.f.call_info(d.iterable) {
            Some(ci) => DefId { module: ci_module(ci), node: ci_decl(ci) },
            None => DefId { module: 0, node: NODE_NONE },
        };
        let p = self.p();
        if t.node == NODE_NONE || !p.modules.at(t.module as usize).prelude {
            return NODE_NONE;
        }
        let a = p.module_ast_const(t.module);
        if a.at_const(t.node).kind != NodeKind::NODE_FUNCTION {
            return NODE_NONE;
        }
        let sp2 = a.at_const(a.ext_name(t.node)).as_data.name.text;
        if p.source_of(t.module as usize).slice(sp2.start as usize, sp2.end as usize) != "rev" {
            return NODE_NONE;
        }
        return r;
    }

    fn lower_for_rev(self: &mut Self, id: NodeId, range: NodeId) {
        let d = self.f.ext_for(id);
        let sp = self.f.node(id).span;
        let rd = self.f.node(range).as_pattern_range();
        let ity = self.nty(id);
        let sop = self.lower_expr(rd.start);
        if sop == ir::IR_NONE {
            return;
        }
        let mut spl = ir::IR_NONE;
        let mut scst = ir::IR_NONE;
        let so = *self.t.operands.at(sop as usize);
        if so.kind == ir::OP_CONST {
            scst = so.data;
        } else {
            spl = self.spill(sop, sp);
        }
        let eop = self.lower_expr(rd.end);
        if eop == ir::IR_NONE {
            return;
        }
        let l = self.for_binding(id, d.binding, ity, true, sp);
        let ipl = self.place_of_local(l);
        let rv0 = self.rv_use(eop, ity);
        self.assign(ipl, rv0, sp);
        let (head, body_b, step, exit) = self.open_loop_blocks(sp);
        let s1 = self.range_end(scst, spl);
        let more = self.cmp_test(ipl, s1, tt::TokenType::GreaterThan, sp);
        self.branch_bool(more, body_b, exit, sp);
        let iop = self.copy_op(ipl);
        let one = self.kop(ir::CK_INT, ity, 1, sp);
        self.assign(ipl, ir::rv(ir::RV_BINARY, iop, one, tt::TokenType::Minus as u8, ity), sp);
        self.loop_body(d.label, exit, step, 0, d.body, id, sp, self.scope_locals.len(), self.defers.len(), true);
        self.seal(ir::goto_term(step, sp), step);
        self.seal(ir::goto_term(head, sp), exit);
    }

    fn open_loop_blocks(self: &mut Self, sp: tok::Span) (ir::BlockId, ir::BlockId, ir::BlockId, ir::BlockId) {
        let head = self.open_block();
        let body_b = self.open_block();
        let step = self.open_block();
        let exit = self.open_block();
        self.seal(ir::goto_term(head, sp), head);
        return (head, body_b, step, exit);
    }

    fn range_end(self: &mut Self, ecst: u32, epl: ir::PlaceId) ir::OperandId {
        if ecst != ir::IR_NONE {
            let c = *self.t.constants.at(ecst as usize);
            return self.const_op(c);
        }
        return self.copy_op(epl);
    }

    const fn counted_ty(self: &Self, t: TypeId) bool {
        let y = self.f.ty(t);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return false;
        }
        let bt = y.builtin() as u32;
        return bt >= BuiltinType::BT_I8 as u32 && bt <= BuiltinType::BT_USIZE as u32;
    }

    const fn binding_mut(self: &Self, binding: NodeId) bool {
        if binding == NODE_NONE {
            return false;
        }
        let bn = self.f.node(binding);
        if bn.kind == NodeKind::NODE_PATTERN_NAME {
            return self.f.node(bn.as_data.pattern.name).as_name().is_mutable;
        }
        return bn.kind != NodeKind::NODE_IDENTIFIER && bn.kind != NodeKind::NODE_PATTERN_WILDCARD;
    }

    fn chunk_open(self: &mut Self, sp: tok::Span, pre: &mut ir::BlockId) ir::BlockId {
        self.safepoint(sp);
        *pre = self.cur;
        if !self.in_site {
            self.body.count_blocks += 1;
        }
        let inner = self.open_block();
        self.seal(ir::goto_term(inner, sp), inner);
        return inner;
    }

    fn chunk_close(
        self: &mut Self,
        pre: ir::BlockId,
        inner: ir::BlockId,
        step: ir::BlockId,
        ipl: ir::PlaceId,
        eop: ir::OperandId,
        head: ir::BlockId,
        exit: ir::BlockId,
        sp: tok::Span,
    ) {
        if !self.chunk_free(inner) {
            return;
        }
        if !self.in_site {
            self.body.count_blocks += 2;
            self.body.chunks += 1;
        }
        let ity = self.t.places.at(ipl as usize).ty;
        let chunk = self.open_block();
        self.cur = chunk;
        self.run_start = self.t.statements.len() as u32;
        let iop = self.copy_op(ipl);
        let start = self.t.oper_pool.len() as u32;
        self.t.oper_pool.push(iop);
        self.t.oper_pool.push(eop);
        let lim = self.rv_temp(ir::rv(ir::RV_INTRINSIC, start, 2, ir::IN_CHUNK, ity), sp);
        let test = self.open_block();
        self.seal(ir::goto_term(test, sp), test);
        let lop = self.copy_op(lim);
        let more = self.cmp_test(ipl, lop, tt::TokenType::LessThan, sp);
        self.branch_on(more, inner, head, exit, sp);
        self.t.blocks[pre as usize].term.t0 = chunk;
        self.t.blocks[step as usize].term.t0 = test;
    }

    const fn chunk_free(self: &Self, first: ir::BlockId) bool {
        for bi in first as usize..self.t.blocks.len() {
            let bb = *self.t.blocks.at(bi);
            if bb.term.kind == ir::TM_CALL || bb.term.kind == ir::TM_DROP {
                return false;
            }
            for si in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let s = *self.t.statements.at(si as usize);
                if s.kind == ir::ST_ASSIGN {
                    let rv = self.t.rvalues.at(s.rvalue as usize);
                    if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_SAFEPOINT || rv.c == ir::IN_SAFEPOINT_C) {
                        return false;
                    }
                }
            }
        }
        return true;
    }

    fn is_range_instance(self: &Self, t: TypeId) bool {
        let y = *self.f.ty(t);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *self.f.instance(y.as_data.inst);
        let hit = self.p().prelude_lookup("Range", true);
        return hit.node != NODE_NONE && it.module == hit.mid && it.decl == hit.node;
    }

    fn field_of(self: &Self, sd: DefId, name: str, decl: &mut NodeId) i64 {
        let a = self.p().module_ast_const(sd.module);
        let src = self.p().source_of(sd.module as usize);
        let ms = a.ext(sd.node).aggregate.members;
        for i in 0..ms.len {
            let fid = a.list(ms)[i as usize];
            if a.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let sp = a.at_const(a.at_const(fid).as_data.field.name).as_data.name.text;
            if src.slice(sp.start as usize, sp.end as usize) == name {
                *decl = fid;
                return i;
            }
        }
        return -1;
    }

    fn lower_for_range_value(self: &mut Self, id: NodeId) {
        let d = self.f.ext_for(id);
        let sp = self.f.node(id).span;
        let rpl = self.lower_place(d.iterable);
        if rpl == ir::IR_NONE {
            return;
        }
        let rty = self.t.places.at(rpl as usize).ty;
        let it = *self.f.instance(self.f.ty(rty).as_data.inst);
        let sd = DefId { module: it.module, node: it.decl };
        let elem = self.nty(id);
        let bt = Ast::builtin(BuiltinType::BT_BOOL);
        let mut f_start = NODE_NONE;
        let mut f_end = NODE_NONE;
        let mut f_inc = NODE_NONE;
        let o_start = self.field_of(sd, "start", &mut f_start);
        let o_end = self.field_of(sd, "end", &mut f_end);
        let o_inc = self.field_of(sd, "inclusive", &mut f_inc);
        if o_start < 0 || o_end < 0 || o_inc < 0 {
            self.fail_at("range-fields", id);
            return;
        }
        let l = self.for_binding(id, d.binding, elem, true, sp);
        let xpl = self.place_of_local(l);
        let spl = self.place_project(
            rpl,
            ir::Projection { kind: ir::PJ_FIELD, data: o_start as u32, sub: f_start, ty: elem },
        );
        let sop = self.copy_op(spl);
        let rv0 = self.rv_use(sop, elem);
        self.assign(xpl, rv0, sp);
        let (head, body_b, step, exit) = self.open_loop_blocks(sp);
        let epl = self.place_project(
            rpl,
            ir::Projection { kind: ir::PJ_FIELD, data: o_end as u32, sub: f_end, ty: elem },
        );
        let ipl = self.place_project(rpl, ir::Projection { kind: ir::PJ_FIELD, data: o_inc as u32, sub: f_inc, ty: bt });
        let le_op = self.lower_cmp2(xpl, epl, tt::TokenType::LessThanEqual, sp);
        let lt_op = self.lower_cmp2(xpl, epl, tt::TokenType::LessThan, sp);
        let inc_op = self.copy_op(ipl);
        let npl = self.rv_temp(ir::rv(ir::RV_UNARY, inc_op, tt::TokenType::Bang as u32, 0, bt), sp);
        let inc_op2 = self.copy_op(ipl);
        let a1 = self.bool_and(inc_op2, le_op, sp);
        let nop = self.copy_op(npl);
        let a2 = self.bool_and(nop, lt_op, sp);
        let cond = self.bool_bin(a1, a2, tt::TokenType::PipePipe, sp);
        self.branch_bool(cond, body_b, exit, sp);
        self.loop_body(d.label, exit, step, 0, d.body, id, sp, self.scope_locals.len(), self.defers.len(), true);
        self.seal(ir::goto_term(step, sp), step);
        let more = self.lower_cmp2(xpl, epl, tt::TokenType::LessThan, sp);
        let inc = self.open_block();
        self.branch_bool(more, inc, exit, sp);
        let xop = self.copy_op(xpl);
        let one = self.kop(ir::CK_INT, elem, 1, sp);
        self.assign(xpl, ir::rv(ir::RV_BINARY, xop, one, tt::TokenType::Plus as u8, elem), sp);
        self.seal(ir::goto_term(head, sp), exit);
    }

    fn lower_cmp2(self: &mut Self, l: ir::PlaceId, r: ir::PlaceId, rel: tt::TokenType, sp: tok::Span) ir::OperandId {
        let rop = self.copy_op(r);
        return self.cmp_test(l, rop, rel, sp);
    }

    pub(module) fn bool_and(self: &mut Self, a: ir::OperandId, b: ir::OperandId, sp: tok::Span) ir::OperandId {
        return self.bool_bin(a, b, tt::TokenType::AmpersandAmpersand, sp);
    }

    pub(module) fn bool_bin(self: &mut Self, a: ir::OperandId, b: ir::OperandId, op: tt::TokenType, sp: tok::Span) ir::OperandId {
        let bt = Ast::builtin(BuiltinType::BT_BOOL);
        let pl = self.rv_temp(ir::rv(ir::RV_BINARY, a, b, op as u8, bt), sp);
        return self.copy_op(pl);
    }

    fn lower_for_iter(self: &mut Self, id: NodeId, next_def: DefId) {
        let d = self.f.ext_for(id);
        let sp = self.f.node(id).span;
        let it_pl = self.lower_place(d.iterable);
        if it_pl == ir::IR_NONE {
            return;
        }
        let mut opt_ty = TYPE_NONE;
        switch self.f.type_args_opt(id) {
            Some(mu) => {
                if mu.n == 0 {
                    self.fail_at("iter-opt-type", id);
                    return;
                }
                opt_ty = mu.args[0];
            },
            None => {
                self.fail_at("iter-opt-type", id);
                return;
            },
        }
        let elem = self.nty(id);
        let mut ok_ord: i64 = -1;
        let vd = self.carrier_variant(opt_ty, "Some", "Ok", &mut ok_ord);
        if ok_ord < 0 {
            self.fail_at("iter-carrier", id);
            return;
        }
        let l = self.for_binding_decl(id, d.binding, elem, true, sp);
        let t = self.temp(opt_ty, sp);
        let tpl = self.place_of_local(t);
        let head = self.open_block();
        let body_b = self.open_block();
        let exit = self.open_block();
        self.seal(ir::goto_term(head, sp), head);
        let recv = self.copy_op(it_pl);
        let start = self.t.oper_pool.len() as u32;
        self.t.oper_pool.push(recv);
        let dstart = self.t.dest_pool.len() as u32;
        self.t.dest_pool.push(tpl);
        let mut tm = ir::term0(ir::TM_CALL, sp);
        tm.callee = next_def;
        tm.a = ir::IR_NONE;
        tm.args_start = start;
        tm.args_len = 1;
        tm.dests_start = dstart;
        tm.dests_len = 1;
        let cont = self.open_block();
        tm.t0 = cont;
        self.seal(tm, cont);
        if self.chk_mask == 0 && !self.chk_narrow {
            self.cancel_check_at(next_def, false, 0, tpl, opt_ty, sp);
        } else {
            self.poison_check_at(next_def, false, 0, tpl, opt_ty, sp);
        }
        let ut = Ast::builtin(BuiltinType::BT_U32);
        let dp = self.rv_temp(ir::rv(ir::RV_DISCRIMINANT, tpl, 0, 0, ut), sp);
        let oop = self.kop(ir::CK_INT, ut, ok_ord, sp);
        let cond = self.eq_test(dp, oop, sp);
        self.branch_bool(cond, body_b, exit, sp);
        let ppl = self.place_project(
            tpl,
            ir::Projection { kind: ir::PJ_DOWNCAST, data: ok_ord as u32, sub: vd.node, ty: opt_ty },
        );
        let fpl = self.place_project(ppl, ir::Projection { kind: ir::PJ_FIELD, data: 0, sub: NODE_NONE, ty: elem });
        let eop = self.copy_op(fpl);
        let lbase = self.iter_binding_live(l, sp);
        let xpl = self.place_of_local(l);
        let erv = self.rv_use(eop, elem);
        self.assign(xpl, erv, sp);
        self.loop_body(d.label, exit, head, 0, d.body, id, sp, lbase, self.defers.len(), true);
        self.iter_binding_dead(lbase);
        self.seal(ir::goto_term(head, sp), exit);
    }

    fn lower_for_indexed(self: &mut Self, id: NodeId) {
        let d = self.f.ext_for(id);
        let sp = self.f.node(id).span;
        let mut ipl = self.lower_place(d.iterable);
        if ipl == ir::IR_NONE {
            return;
        }
        let elem_ty = self.nty(id);
        let consume = d.consumes && self.f.ty(self.t.places.at(ipl as usize).ty).kind == TypeKind::TYPE_ARRAY && !self.t.place_has_deref(
            ipl,
        ) && self.t.locals.at(self.t.places.at(ipl as usize).base as usize).storage != ir::LS_STATIC_REF;
        if consume {
            let aop = self.copy_op(ipl);
            self.mark_user_move(aop);
            ipl = self.spill(aop, sp);
        }
        let ut = Ast::builtin(BuiltinType::BT_USIZE);
        let lpl = self.len_temp(ipl, sp);
        let il = self.temp(ut, sp);
        let idx_pl = self.place_of_local(il);
        let zero = self.kop(ir::CK_INT, ut, 0, sp);
        let rz = self.rv_use(zero, ut);
        self.assign(idx_pl, rz, sp);
        let dmark = self.defers.len();
        if consume {
            self.defers.push(DEFER_TAIL | self.tail_drops.len() as NodeId);
            self.tail_drops.push(TailDrop { arr: ipl, idx: idx_pl, len: lpl, elem: elem_ty, span: sp });
        }
        let el = self.for_binding_decl(id, d.binding, elem_ty, true, sp);
        let (head, body_b, step, exit) = self.open_loop_blocks(sp);
        self.body.ranges.push(ir::RangeLoop { head: head, ind: il, end_pl: lpl, end_k: ir::IR_NONE });
        let iop = self.copy_op(idx_pl);
        let lop = self.copy_op(lpl);
        let cop = self.bool_bin(iop, lop, tt::TokenType::LessThan, sp);
        self.branch_bool(cop, body_b, exit, sp);
        let counted = !consume && self.loop_ticks();
        let mut pre = ir::IR_NONE;
        let mut inner = ir::IR_NONE;
        if counted {
            inner = self.chunk_open(sp, &mut pre);
        }
        let iop2 = self.copy_op(idx_pl);
        let mut iop_e = iop2;
        if self.checked_view(self.peeled_view_ty(ipl)) {
            let lop_e = self.copy_op(lpl);
            let ck_e = self.bounds_check_len(iop2, lop_e, NODE_NONE, sp);
            iop_e = self.copy_op(ck_e);
        }
        let epl = self.place_project(ipl, ir::Projection { kind: ir::PJ_INDEX_OP, data: iop_e, sub: 0, ty: elem_ty });
        let eop = self.copy_op(epl);
        if !consume {
            self.mark_user_move(eop);
        }
        let erv = self.rv_use(eop, elem_ty);
        let lbase = self.iter_binding_live(el, sp);
        let bind_pl = self.place_of_local(el);
        self.assign(bind_pl, erv, sp);
        self.loop_body(d.label, exit, step, 0, d.body, id, sp, lbase, dmark, !counted);
        self.iter_binding_dead(lbase);
        self.seal(ir::goto_term(step, sp), step);
        let iop3 = self.copy_op(idx_pl);
        let one = self.kop(ir::CK_INT, ut, 1, sp);
        self.assign(idx_pl, ir::rv(ir::RV_BINARY, iop3, one, tt::TokenType::Plus as u8, ut), sp);
        self.seal(ir::goto_term(head, sp), exit);
        if counted {
            let lop4 = self.copy_op(lpl);
            self.chunk_close(pre, inner, step, idx_pl, lop4, head, exit, sp);
        }
        self.defers.truncate(dmark);
    }
}
