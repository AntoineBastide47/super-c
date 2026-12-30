// Flow-sensitive borrowck lowering, loan conflicts, and diagnostics.
import borrowck::borrowck as bck;
import borrowck::flow_ir::core as *;
import borrowck::flow_ir::universal as *;
import lexer::token as tok;
import ast::ast as *;
import module::loader as loader;
import typechecker::typechecker as tc;
import ir::core as ir;
import ir::contracts as ir_ct;
import ir::lower as irl;
import borrowck::move_paths as bmp;
import borrowck::facts as bfx;
import borrowck::dataflow as bdf;
import borrowck::loans as bln;
import ir::tailcall as irt;
import utils::errors as diag;
import utils::diag_codes as dc;

extend tc::TypeChecker {
    fn bc_lower_err(self: &mut Self, lw: &irl::Lowerer, owner: NodeId) {
        if lw.err == irl::UNKNOWN_INTRINSIC_SLUG && self.pkg().bootstrap {
            return;
        }
        let sp = if lw.err_node != NODE_NONE {
            self.ast_ref().at_const(lw.err_node).span
        } else {
            self.ast_ref().at_const(owner).span
        };
        self.errors.emit_span(
            dc::CANNOT_BORROW_CHECK_BODY_UNSUPPORTED_CONSTRUCT,
            sp,
            format("cannot borrow-check this body: unsupported construct ({})", lw.err),
        );
        self.errors.note(format("this is a compiler limitation; please report it"));
    }

    /// Lower `fnid` and every transitively nested closure body into `bodies`, updating `mut_caps`.
    /// Return false if any body failed to lower (already diagnosed via `bc_lower_err`).
    pub(package) fn bc_ir_lower(self: &mut Self, fnid: NodeId, ctx: &mut BorrowCtx, bodies: &mut Vector<irl::Lowerer>) bool {
        let pkg = self.package as *const loader::Package;
        let m = self.cur_module();
        let mut lw = bc_lw_take(ctx, pkg, m, fnid);
        let tl0 = if ctx.st.all {
            std::parallel::platform::now_ns()
        } else {
            0u64
        };
        let lowered = lw.lower_fn(fnid);
        if tl0 != 0 {
            ctx.st.lower_ns.push(m as u64 << 32 | fnid as u64);
            ctx.st.lower_ns.push(std::parallel::platform::now_ns() - tl0);
        }
        if !lowered {
            self.bc_lower_err(&lw, fnid);
            ctx.lower_pool.push(lw);
            return false;
        }
        let mut cns = Vector::<NodeId>::new();
        let mut pars = Vector::<NodeId>::new();
        for c in 0..lw.closures.len() {
            cns.push(lw.closures[c]);
            pars.push(NODE_NONE);
        }
        bodies.push(lw);
        let mut ok = true;
        let mut i: usize = 0;
        while i < cns.len() {
            let cn = cns[i];
            let mut cl = bc_lw_take(ctx, pkg, m, cn);
            if cl.lower_closure_body(cn) {
                for c2 in 0..cl.closures.len() {
                    cns.push(cl.closures[c2]);
                    pars.push(cn);
                }
                bodies.push(cl);
            } else {
                self.bc_lower_err(&cl, cn);
                ctx.lower_pool.push(cl);
                ok = false;
            }
            i += 1;
        }
        for b in 0..bodies.len() {
            let bw = bodies.at(b);
            for k in 0..bw.mut_binds.len() {
                let d = bw.mut_binds[k];
                let mut c = bw.body.owner.node;
                loop {
                    let idx = self.tc_capture_index(c, d);
                    if idx >= 0 && !self.tc_value_owns(
                        self.ast_ref().type_of(
                            self.ast_ref().list(self.ast_ref().ext(c).closure.captures)[idx as usize],
                        ),
                    ) {
                        let old = self.ast_mut().ext_mut(c).closure.mut_caps as u64;
                        self.ast_mut().ext_mut(c).closure.mut_caps = (old | 1u64 << idx as u64) as u32;
                        let rc = switch self.ast_ref().closure_fact_ref(c) {
                            Some(cf) => cf.ref_caps,
                            None => panic("every checked closure has recorded facts"),
                        };
                        let _ = self.ast_mut().set_closure_caps(c, old | 1u64 << idx as u64, rc);
                    }
                    let mut p = NODE_NONE;
                    for j in 0..cns.len() {
                        if cns[j] == c {
                            p = pars[j];
                            break;
                        }
                    }
                    if p == NODE_NONE {
                        break;
                    }
                    c = p;
                }
            }
        }
        return ok;
    }

    /// Analyze `bodies` in inner-closure-first order so closure capture summaries precede enclosing
    /// bodies, appending deduplicated flow diagnostics to `out`.
    pub(package) fn bc_ir_analyze(
        self: &mut Self,
        ow: &mut bfx::Owner,
        bodies: &mut Vector<irl::Lowerer>,
        ctx: &mut BorrowCtx,
        out: &mut Vector<FlowErr>,
    ) {
        let mut seen = Vector::<u64>::new();
        let n = bodies.len();
        let mut order = Vector::<usize>::new();
        if n > 1 {
            order.reserve(n);
            let mut done = Vector::<bool>::new();
            done.resize_default(n);
            let mut stack = Vector::<u64>::new();
            for r in 0..n {
                if done[r] {
                    continue;
                }
                done.set(r, true);
                stack.push(r as u64 << 32);
                while stack.len() != 0 {
                    let top = stack[stack.len() - 1];
                    let b = (top >> 32) as usize;
                    let c = (top & 0xFFFFFFFFu64) as usize;
                    if c == bodies.at(b).closures.len() {
                        stack.truncate(stack.len() - 1);
                        order.push(b);
                        continue;
                    }
                    stack.set(stack.len() - 1, top + 1);
                    let cn = bodies.at(b).closures[c];
                    for cb in 0..n {
                        if !done[cb] && bodies.at(cb).body.owner.node == cn {
                            done.set(cb, true);
                            stack.push(cb as u64 << 32);
                            break;
                        }
                    }
                }
            }
        }
        let mut selfs: u32 = 0;
        let mut tcalls: u32 = 0;
        let mut clean = true;
        let f = self.icx.current_fn;
        let tagged = self.ast_ref().attr_of(f, AttrKind::ATTR_TAIL_RECURSE) != null;
        let tc_tagged = self.ast_ref().attr_of(f, AttrKind::ATTR_TAIL_CALL) != null;
        let convert = ctx.keep != null || ctx.elaborate || tagged || tc_tagged;
        for oi in 0..n {
            let b = if n > 1 {
                order[oi]
            } else {
                0usize
            };
            if ctx.st.pr.on {
                ctx.st.tally_ir(bodies.at(b));
            }
            let n0 = out.len();
            let td = ctx.st.pr.start();
            self.bc_gen_sigs(ow, &bodies.at(b).body);
            ctx.st.pr.stop(BP_DECL, td);
            self.bc_ir_body(ow, &bodies.at(b).body, ctx, &mut seen, out);
            if convert {
                let rejected = self.errors.errors.len() != self.err_wm || out.len() != n0 || ctx.moves.errs.len() != 0 || ctx.solver.errs.len() != 0;
                bc_elaborate(ow, ctx, &mut bodies.index_mut(b).body, !rejected);
                clean = clean && !rejected;
                if !rejected {
                    let tt = ctx.st.pr.start();
                    let (ds, dt) = self.bc_tail_calls(ow, ctx, &mut bodies.index_mut(b).body);
                    selfs += ds;
                    tcalls += dt;
                    ctx.st.pr.stop(BP_TAIL, tt);
                }
            }
            ctx.trim_scratch();
        }
        if tagged && clean && selfs == 0 {
            let nm = self.ast_ref().at_const(self.ast_ref().ext_name(f)).span;
            self.errors.emit_span(
                dc::TAIL_RECURSE_FUNCTION_NEVER_CALLS_ITSELF,
                nm,
                format(
                    "'@tail_recurse' function '{}' never calls itself",
                    diag::span_str(self.source, nm.start, nm.end),
                ),
            );
        }
        if tc_tagged && clean && selfs + tcalls == 0 {
            let nm = self.ast_ref().at_const(self.ast_ref().ext_name(f)).span;
            self.errors.emit_span(
                dc::TAIL_CALL_FUNCTION_HAS_NO_TAIL_CALL,
                nm,
                format("'@tail_call' function '{}' has no tail call", diag::span_str(self.source, nm.start, nm.end)),
            );
        }
    }

    fn bc_tail_calls(self: &mut Self, ow: &mut bfx::Owner, ctx: &mut BorrowCtx, body: &mut ir::CoreBody) (u32, u32) {
        let f = self.icx.current_fn;
        let m = self.cur_module();
        let tagged = self.ast_ref().attr_of(f, AttrKind::ATTR_TAIL_RECURSE) != null;
        let tc_tagged = self.ast_ref().attr_of(f, AttrKind::ATTR_TAIL_CALL) != null;
        if body.owner.node != f {
            let mut seen: u32 = 0;
            for bi in 0..body.blocks_len() {
                let t = &body.block_ref(bi as u32).term;
                if t.kind == ir::TM_CALL && t.callee.node == f && t.callee.module == m {
                    seen += 1;
                    if tagged {
                        self.bc_tail_err(
                            t.span,
                            format("the call is inside a closure, which runs in a frame of its own"),
                        );
                    }
                }
            }
            return seen, 0;
        }
        if body.contracts.len() != 0 {
            if tagged || tc_tagged {
                let mut conv = ir::CoreBody::compact_from(body);
                ir_ct::skip_contracts(&mut conv, false, ow.p().pat_checks_run(), null, false);
                return self.bc_tail_calls_on(ow, ctx, &mut conv, tagged, tc_tagged, false);
            }
            return 0, 0;
        }
        return self.bc_tail_calls_on(ow, ctx, body, tagged, tc_tagged, true);
    }

    fn bc_tail_calls_on(
        self: &mut Self,
        ow: &mut bfx::Owner,
        ctx: &mut BorrowCtx,
        body: &mut ir::CoreBody,
        tagged: bool,
        tc_tagged: bool,
        validate: bool,
    ) (u32, u32) {
        let mut misses = Vector::<irt::TailMiss>::new();
        let done = irt::convert(body, ow, &mut misses);
        if validate && done != 0 && ctx.validate {
            bc_validate_elaborated(ow, body);
        }
        if tagged {
            for i in 0..misses.len() {
                let ms = *misses.at(i);
                let why = self.bc_tail_reason(body, &ms, false);
                self.bc_tail_err(ms.span, why);
            }
        }
        let mut tcf: u32 = 0;
        if tc_tagged {
            let mut tm = Vector::<irt::TailMiss>::new();
            tcf = irt::check_tail_calls(body, ow, &mut tm);
            for i in 0..tm.len() {
                let ms = *tm.at(i);
                let why = self.bc_tail_reason(body, &ms, true);
                self.bc_tail_call_err(ms.span, why);
            }
        }
        return done + misses.len() as u32, tcf;
    }

    fn bc_tail_err(self: &mut Self, sp: tok::Span, why: String) {
        self.errors.emit_span(
            dc::TAIL_RECURSE_CALL_FUNCTION_ITSELF_CANNOT_BECOME,
            sp,
            format("'@tail_recurse': this call of the function to itself cannot become a jump: {}", why),
        );
    }

    fn bc_tail_call_err(self: &mut Self, sp: tok::Span, why: String) {
        self.errors.emit_span(
            dc::TAIL_CALL_CANNOT_BECOME_JUMP,
            sp,
            format("'@tail_call': this tail call cannot become a jump: {}", why),
        );
    }

    fn bc_tail_reason(self: &mut Self, body: &ir::CoreBody, ms: &irt::TailMiss, is_tail_call: bool) String {
        let mut nm = String::from_str("a temporary");
        if ms.local != irt::LOCAL_UNKNOWN && ms.local < body.locals_len() as u32 {
            let ln = body.local(ms.local).name();
            if ln.end > ln.start {
                nm = format("'{}'", diag::span_str(self.source, ln.start, ln.end));
            }
        } else {
            nm = String::from_str("a local of the call");
        }
        let mut pn = String::new();
        if ms.reason == irt::TR_ADJUST || ms.reason == irt::TR_BORROW {
            if is_tail_call {
                pn = format("argument {}", ms.arg + 1);
            } else {
                let ln = body.local(body.returns + ms.arg).name();
                pn = format("parameter '{}'", diag::span_str(self.source, ln.start, ln.end));
            }
        }
        return switch ms.reason {
            irt::TR_NOT_TAIL => format("it is not in tail position: the function does not return its result as it is"),
            irt::TR_DROP => format("{} is dropped after it returns", nm.as_str()),
            irt::TR_AFTER => if self.bc_in_defer(ms.at) {
                format("a 'defer' block runs after it returns")
            } else {
                format("code runs after it returns")
            },
            irt::TR_INSTANCE => format("it may call another instance of the function (other generic arguments)"),
            irt::TR_ADJUST => format(
                "the argument for {} has another type than the parameter (another instance, or a conversion the jump does not repeat)",
                pn.as_str(),
            ),
            irt::TR_BORROW => if is_tail_call {
                format(
                    "{} may hold a borrow of {}, which the call's frame teardown invalidates",
                    pn.as_str(),
                    nm.as_str(),
                )
            } else {
                format(
                    "the argument for {} may hold a borrow of {}, which the next iteration overwrites",
                    pn.as_str(),
                    nm.as_str(),
                )
            },
            irt::TR_CANCEL => format("it can accept a task cancellation, whose check runs after it returns"),
            irt::TR_VARIADIC => format("variadic functions and calls cannot be tail calls"),
            _ => format("the function takes a raw address of {}, which could be read after the call", nm.as_str()),
        };
    }

    fn bc_in_defer(self: &mut Self, sp: tok::Span) bool {
        let a = self.ast_ref();
        for i in 0..a.nnodes() {
            let n = a.at_const(a.nth_id(i));
            if n.kind == NodeKind::NODE_DEFER && n.span.start <= sp.start && sp.end <= n.span.end {
                return true;
            }
        }
        return false;
    }

    fn bc_gen_sigs(self: &mut Self, ow: &mut bfx::Owner, body: &ir::CoreBody) {
        for bi in 0..body.blocks_len() {
            let t = &body.block_ref(bi as u32).term;
            if t.kind != ir::TM_CALL {
                continue;
            }
            if t.callee.node != NODE_NONE && self.mod_ast_ref(t.callee.module).at_const(t.callee.node).kind == NodeKind::NODE_CLOSURE {
                let key = t.callee.module as u64 << 32 | t.callee.node as u64;
                if !ow.gen_sigs.contains_key(&key) {
                    let mut cls = Vector::<u8>::new();
                    let sig = self.tc_closure_sig(self.mod_ast_ref(t.callee.module).type_of(t.callee.node), &mut cls);
                    self.bc_closure_sig(ow, key, sig, &cls, t.callee);
                }
                continue;
            }
            if t.callee.node != NODE_NONE || t.a == ir::IR_NONE {
                continue;
            }
            let ct = body.operand(t.a).ty;
            let y = *self.type_at(ct);
            let key = y.module as u64 << 32 | y.as_data.decl as u64;
            if y.kind != TypeKind::TYPE_GENERIC && (y.kind != TypeKind::TYPE_FUNCTION || y.fn_sig()) || ow.gen_sigs.contains_key(
                &key,
            ) {
                continue;
            }
            if y.kind == TypeKind::TYPE_FUNCTION {
                let mut cls = Vector::<u8>::new();
                let sig = self.tc_closure_sig(ct, &mut cls);
                self.bc_closure_sig(ow, key, sig, &cls, DefId { module: y.module, node: y.as_data.decl });
                continue;
            }
            let fb = self.generic_fn_bound(y.module, y.as_data.decl);
            if fb != NODE_NONE {
                ow.gen_sigs.insert(key, self.lower_type_in(y.module, fb));
            }
        }
    }

    fn bc_closure_sig(self: &mut Self, ow: &mut bfx::Owner, key: u64, sig: TypeId, cls: &Vector<u8>, c: DefId) {
        if sig == TYPE_NONE {
            return;
        }
        ow.gen_sigs.insert(key, sig);
        ow.gen_cls.insert(key, ow.gen_cls_pool.len() as u64 << 16 | cls.len() as u64);
        for k in 0..cls.len() {
            ow.gen_cls_pool.push(cls[k]);
        }
        if sig == TYPE_ERROR {
            self.errors.emit_span(
                dc::CLOSURE_CANNOT_CALLED_FUNCTION_TYPE_CANNOT,
                self.mod_ast_ref(c.module).at_const(c.node).span,
                format("this closure cannot be called: a function type cannot show how its parameters relate lifetimes"),
            );
            self.note_lt_limits();
        }
    }

    fn bc_ir_free_rules(self: &mut Self, body: &ir::CoreBody, seen: &mut Vector<u64>, out: &mut Vector<FlowErr>) {
        let mut cap_lo: u32 = 0xFFFFFFFFu32;
        let mut cap_hi: u32 = 0;
        let onode = body.owner.node;
        if onode != NODE_NONE {
            if self.mod_ast_ref(body.owner.module).at_const(onode).kind == NodeKind::NODE_CLOSURE {
                cap_lo = body.returns + self.mod_ast_ref(body.owner.module).ext(onode).closure.params.len;
                cap_hi = body.returns + body.args;
            }
        }
        let ghost = ir_ct::ghost_blocks(
            body,
            self.pkg().contract_checks_run(body.module),
            self.pkg().ghost_fn(body.owner),
        );
        for bi in 0..body.blocks_len() {
            if ir::in_blocks(&ghost, bi as u32) {
                continue;
            }
            let blk = body.block_ref(bi as u32);
            for si in 0..blk.stmt_len {
                let s = body.stmt_ref(blk.stmt_start + si);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = body.rvalue_ref(s.rvalue);
                let k = rv.kind;
                if k == ir::RV_USE || k == ir::RV_UNARY || k == ir::RV_CAST || k == ir::RV_REPEAT || k == ir::RV_DYN {
                    self.bc_free_rule_op(body, cap_lo, cap_hi, rv.a, s.span, false, seen, out);
                } else if k == ir::RV_BINARY {
                    self.bc_free_rule_op(body, cap_lo, cap_hi, rv.a, s.span, false, seen, out);
                    self.bc_free_rule_op(body, cap_lo, cap_hi, rv.b, s.span, false, seen, out);
                } else if k == ir::RV_AGGREGATE || k == ir::RV_CLOSURE {
                    let mut by_ptr: u64 = 0;
                    if k == ir::RV_CLOSURE && rv.item.node != NODE_NONE {
                        if let Some(cf) = self.mod_ast_ref(body.module).closure_fact_ref(rv.item.node) {
                            by_ptr = cf.mut_caps | cf.ref_caps;
                        }
                    }
                    for i in 0..rv.b {
                        if by_ptr != 0 && (by_ptr >> i as u64 & 1u64) != 0 {
                            continue;
                        }
                        self.bc_free_rule_op(
                            body,
                            cap_lo,
                            cap_hi,
                            body.oper_arg((rv.a + i) as usize),
                            s.span,
                            false,
                            seen,
                            out,
                        );
                    }
                }
            }
            let t = blk.term;
            if t.kind == ir::TM_CALL {
                let mut exempt = false;
                if t.args_len == 1 && t.callee.node != NODE_NONE {
                    let fd = self.mod_ast_ref(t.callee.module).at_const(t.callee.node);
                    if fd.kind == NodeKind::NODE_FUNCTION {
                        let nm = self.mod_ast_ref(t.callee.module).at_const(
                            self.mod_ast_ref(t.callee.module).ext_name(t.callee.node),
                        ).as_data.name.text;
                        exempt = tc::span_is(self.mod_src(t.callee.module), nm, "free");
                    }
                }
                for i in 0..t.args_len {
                    self.bc_free_rule_op(
                        body,
                        cap_lo,
                        cap_hi,
                        body.oper_arg((t.args_start + i) as usize),
                        t.span,
                        exempt,
                        seen,
                        out,
                    );
                }
            } else if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT {
                self.bc_free_rule_op(body, cap_lo, cap_hi, t.a, t.span, false, seen, out);
            }
        }
    }

    // Enforces ownership move-out rules for one user-written move operand (`body.user_moves`):
    // rejects moving owning values out of `const` bindings, closure captures, dereferences, indexed
    // aggregates/slices, references, `Free` structs, or foreign `pub(read)` fields (recording
    // `E0507` suppression when inside `unsafe` blocks).
    fn bc_free_rule_op(
        self: &mut Self,
        body: &ir::CoreBody,
        cap_lo: u32,
        cap_hi: u32,
        oi: u32,
        sp: tok::Span,
        exempt: bool,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        if oi == ir::IR_NONE || oi as usize >= body.operands_len() {
            return;
        }
        let op = body.operand(oi);
        if op.kind != ir::OP_MOVE && op.kind != ir::OP_COPY {
            return;
        }
        let uw = (oi / 64) as usize;
        if uw >= body.user_moves.len() || (body.user_moves[uw] >> (oi & 63) as u64 & 1u64) == 0 {
            return;
        }
        // Unprojected root locals: block moving owning values out of `const` items or closure captures.
        let pl = body.place(op.data);
        if pl.proj_len == 0 {
            let bl = body.local(pl.base);
            if bl.storage == ir::LS_STATIC_REF && bl.item.node != NODE_NONE {
                if self.mod_ast_ref(bl.item.module).at_const(bl.item.node).kind == NodeKind::NODE_CONST {
                    let cd = self.mod_ast_ref(bl.item.module).at_const(bl.item.node).as_const_def();
                    if !cd.is_static_mut && !cd.is_extern && self.tc_value_owns(pl.ty) {
                        self.bc_ir_push(
                            out,
                            seen,
                            CAT_F_CONST,
                            sp,
                            format("cannot move a value out of a 'const' binding"),
                        );
                    }
                }
                return;
            }
            if pl.base >= cap_lo && pl.base < cap_hi && self.tc_value_owns(pl.ty) {
                self.bc_ir_push(
                    out,
                    seen,
                    CAT_F_CAP,
                    sp,
                    format("cannot move a captured value out of a closure (the closure's env owns it)"),
                );
            }
            return;
        }
        if !self.tc_value_owns(pl.ty) {
            return;
        }
        // Projected places: reject moves through deref/index, references, `Free` owners, or foreign `pub(read)` fields.
        let mut in_unsafe = false;
        for u in 0..self.bc_unsafe_spans.len() {
            let r = self.bc_unsafe_spans[u];
            if r >> 32 < sp.end as u64 && sp.start as u64 < (r & 0xFFFFFFFFu64) {
                in_unsafe = true;
            }
        }
        let base_ty = body.local(pl.base).ty;
        let bk = if base_ty != TYPE_NONE {
            self.type_at(base_ty).kind
        } else {
            TypeKind::TYPE_ERROR
        };
        let last = body.proj(pl.proj_start + pl.proj_len - 1);
        let mut last_in = base_ty;
        if pl.proj_len > 1 {
            last_in = body.proj(pl.proj_start + pl.proj_len - 2).ty;
        }
        let lik = if last_in != TYPE_NONE {
            self.type_at(last_in).kind
        } else {
            TypeKind::TYPE_ERROR
        };
        let is_index = last.kind == ir::PJ_INDEX_CONST || last.kind == ir::PJ_INDEX_OP;
        let deref_of_ind = lik == TypeKind::TYPE_REFERENCE || lik == TypeKind::TYPE_POINTER || is_index && (lik == TypeKind::TYPE_INSTANCE || lik == TypeKind::TYPE_STRUCT);
        if deref_of_ind && (last.kind == ir::PJ_DEREF || is_index) {
            if !exempt {
                if in_unsafe {
                    self.bc_note_e0507_used(sp);
                } else {
                    let msg = if self.type_at(pl.ty).kind == TypeKind::TYPE_GENERIC {
                        format(
                            "cannot move a value of a type parameter out of a dereference (it would be freed twice); add a 'Copy' bound to the parameter to copy it, or borrow it",
                        )
                    } else {
                        format("cannot move a Free value out of a dereference (it would be freed twice)")
                    };
                    self.bc_ir_push(out, seen, CAT_F_DEREF, sp, msg);
                }
            }
            return;
        }
        if bk == TypeKind::TYPE_POINTER {
            return;
        }
        let has_deref = body.place_has_deref(op.data);
        if bk == TypeKind::TYPE_REFERENCE && has_deref {
            if !exempt {
                if in_unsafe {
                    self.bc_note_e0507_used(sp);
                } else {
                    self.bc_ir_push(
                        out,
                        seen,
                        CAT_F_REF,
                        sp,
                        format(
                            "cannot move a field out of a reference; use 'replace' to swap ownership out (or an 'unsafe' block to take responsibility)",
                        ),
                    );
                }
            }
            return;
        }
        if !has_deref && !exempt && base_ty != TYPE_NONE && self.tc_type_is_free(base_ty) {
            self.bc_ir_push(
                out,
                seen,
                CAT_F_WHOLE,
                sp,
                format(
                    "cannot move a field out of a value implementing Free; move the whole value or swap in a replacement first",
                ),
            );
        }
        if !exempt {
            let mut cur_ty = base_ty;
            for pi in 0..pl.proj_len {
                let pr = body.proj(pl.proj_start + pi);
                if pr.kind == ir::PJ_FIELD && cur_ty != TYPE_NONE {
                    let cy = *self.type_at(cur_ty);
                    let mut sm: ModuleId = 0;
                    let mut sd = NODE_NONE;
                    if cy.kind == TypeKind::TYPE_STRUCT {
                        sm = cy.module;
                        sd = cy.as_data.decl;
                    } else if cy.kind == TypeKind::TYPE_INSTANCE {
                        let inst = *self.ast_ref().instance(cy.as_data.inst);
                        sm = inst.module;
                        sd = inst.decl;
                    }
                    if sd != NODE_NONE && sm != self.cur_module() {
                        if self.mod_ast_ref(sm).at_const(sd).kind == NodeKind::NODE_STRUCT {
                            let ms = self.mod_ast_ref(sm).ext(sd).aggregate.members;
                            let mut fi_idx: u32 = 0;
                            for j in 0..ms.len {
                                let fid = self.mod_ast_ref(sm).list(ms)[j as usize];
                                let fn4 = self.mod_ast_ref(sm).at_const(fid);
                                if fn4.kind == NodeKind::NODE_FIELD {
                                    if fi_idx == pr.data {
                                        if fn4.as_data.field.vis == VIS_PUB_READ {
                                            if in_unsafe {
                                                self.bc_note_e0507_used(sp);
                                            } else {
                                                self.bc_ir_push(
                                                    out,
                                                    seen,
                                                    CAT_F_WHOLE,
                                                    sp,
                                                    format(
                                                        "cannot move out of 'pub(read)' field outside its declaring file",
                                                    ),
                                                );
                                            }
                                        }
                                        break;
                                    }
                                    fi_idx += 1;
                                }
                            }
                        }
                    }
                }
                cur_ty = pr.ty;
            }
        }
    }

    fn bc_note_e0507_used(self: &mut Self, sp: tok::Span) {
        let m = self.cur_module() as u64 << 32;
        for u in 0..self.bc_unsafe_spans.len() {
            let r = self.bc_unsafe_spans[u];
            if r >> 32 < sp.end as u64 && sp.start as u64 < (r & 0xFFFFFFFFu64) {
                self.bc_e0507_used.push(m | r >> 32);
            }
        }
    }

    pub(module) fn bc_ir_push(
        self: &mut Self,
        out: &mut Vector<FlowErr>,
        seen: &mut Vector<u64>,
        cat: u8,
        sp: tok::Span,
        msg: String,
    ) {
        self.bc_ir_push_note(out, seen, cat, sp, tok::Span::new(0, 0), String::new(), msg);
    }

    fn bc_ir_push_note(
        self: &mut Self,
        out: &mut Vector<FlowErr>,
        seen: &mut Vector<u64>,
        cat: u8,
        sp: tok::Span,
        note_sp: tok::Span,
        note_msg: String,
        msg: String,
    ) {
        let key = cat as u64 << 32 | sp.start as u64;
        for k in 0..seen.len() {
            if seen[k] == key {
                return;
            }
        }
        seen.push(key);
        let same = note_sp.end > note_sp.start && note_sp.start == sp.start && note_sp.end == sp.end;
        let is_move = cat == CAT_MOVED || cat == CAT_MOVED_PARAM || cat == CAT_PARTIAL || cat == CAT_CAP_MOVED;
        let nlen = if note_sp.end > note_sp.start && !same {
            note_sp.end - note_sp.start
        } else {
            0
        };
        let nmsg = if nlen != 0 {
            note_msg
        } else if same && is_move && note_msg.len() != 0 {
            format("{}, in previous iteration of loop", note_msg)
        } else {
            String::new()
        };
        out.push(
            FlowErr {
                start: sp.start,
                len: sp.end - sp.start,
                note_start: note_sp.start,
                note_len: nlen,
                cat: cat,
                msg: msg,
                note_msg: nmsg,
            },
        );
    }

    fn bc_ir_body(
        self: &mut Self,
        ow: &mut bfx::Owner,
        body: &ir::CoreBody,
        ctx: &mut BorrowCtx,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        bc_run_stages(ow, ctx, body);
        let tr = ctx.st.pr.start();
        if body.user_moves.len() != 0 {
            self.bc_ir_free_rules(body, seen, out);
        }
        ctx.cap_spans.truncate(0);
        if ctx.moves.errs.len() != 0 {
            for bi in 0..body.blocks_len() {
                let blk = body.block_ref(bi as u32);
                for si in 0..blk.stmt_len {
                    let s = body.stmt_ref(blk.stmt_start + si);
                    if s.kind == ir::ST_ASSIGN && body.rvalue_ref(s.rvalue).kind == ir::RV_CLOSURE {
                        ctx.cap_spans.push(s.span.start);
                    }
                }
            }
        }
        for e in 0..ctx.moves.errs.len() {
            let er = *ctx.moves.errs.at(e);
            if er.kind == bdf::ME_UNINIT {
                self.bc_ir_push(out, seen, CAT_UNINIT, er.span, format("use of possibly uninitialized value"));
            } else if er.kind == bdf::ME_PARTIAL {
                let msp = ctx.moves.find_move_span(&ctx.forest, &ctx.facts, &ctx.cfg, &er);
                self.bc_ir_push_note(
                    out,
                    seen,
                    CAT_PARTIAL,
                    er.span,
                    msp,
                    format("value partially moved here"),
                    format("use of partially moved value"),
                );
            } else {
                let mut freed = false;
                let mut fp = er.path;
                while fp != bmp::MP_NONE {
                    for f in 0..ctx.facts.freed.len() {
                        if ctx.facts.freed[f] == fp {
                            freed = true;
                        }
                    }
                    fp = ctx.forest.paths.at(fp as usize).parent;
                }
                let mut cap = false;
                for c in 0..ctx.cap_spans.len() {
                    if ctx.cap_spans[c] == er.span.start {
                        cap = true;
                    }
                }
                if freed {
                    self.bc_ir_push(out, seen, CAT_FREED, er.span, format("use after free"));
                } else if cap {
                    let msp = ctx.moves.find_move_span(&ctx.forest, &ctx.facts, &ctx.cfg, &er);
                    self.bc_ir_push_note(
                        out,
                        seen,
                        CAT_CAP_MOVED,
                        er.span,
                        msp,
                        format("value moved here"),
                        format("closure captures a moved value (use of moved value)"),
                    );
                } else {
                    let pty = ctx.forest.paths.at(er.path as usize).ty;
                    let cat = if pty != TYPE_NONE && self.type_at(pty).kind == TypeKind::TYPE_GENERIC {
                        CAT_MOVED_PARAM
                    } else {
                        CAT_MOVED
                    };
                    let msp = ctx.moves.find_move_span(&ctx.forest, &ctx.facts, &ctx.cfg, &er);
                    self.bc_ir_push_note(
                        out,
                        seen,
                        cat,
                        er.span,
                        msp,
                        format("value moved here"),
                        format("use of moved value"),
                    );
                }
            }
        }
        ctx.escaping.truncate(0);
        for e in 0..ctx.solver.errs.len() {
            if ctx.solver.errs.at(e).kind == bln::BE_ESCAPE {
                ctx.escaping.push(ctx.solver.errs.at(e).loan);
            }
        }
        for e in 0..ctx.solver.errs.len() {
            let er = *ctx.solver.errs.at(e);
            if er.kind == bln::BE_CONFLICT {
                if er.acc == bln::ACC_DEAD {
                    let mut esc = false;
                    for k in 0..ctx.escaping.len() {
                        if ctx.escaping[k] == er.loan {
                            esc = true;
                        }
                    }
                    if esc {
                        continue;
                    }
                }
                self.bc_ir_conflict(body, &ctx.facts, &er, seen, out);
            } else if er.kind == bln::BE_ESCAPE {
                self.bc_ir_escape(body, &ctx.facts, &ctx.solver, &er, seen, out);
            }
        }
        if ctx.built {
            for c in 0..ctx.facts.clashes.len() {
                let cl = *ctx.facts.clashes.at(c);
                let k1 = ast::pick(cl.second == 2, "mutable", "immutable");
                let k2 = ast::pick(cl.first == 2, "mutable", "immutable");
                self.bc_ir_push(
                    out,
                    seen,
                    CAT_C_ISSUE,
                    cl.span,
                    format("cannot borrow this value as {} while it is already borrowed as {}", k1, k2),
                );
            }
        }
        if ctx.built && body.owner.node == self.icx.current_fn {
            self.bc_ir_universal(ow, body, ctx, seen, out);
        }
        if ctx.built && body.owner.node != NODE_NONE && self.mod_ast_ref(body.owner.module).at_const(body.owner.node).kind == NodeKind::NODE_CLOSURE {
            self.bc_closure_escape(ow, body, &ctx.facts, seen, out);
        }
        ctx.st.pr.stop(BP_RULES, tr);
    }

    fn bc_closure_escape(
        self: &mut Self,
        ow: &mut bfx::Owner,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        let np = self.mod_ast_ref(body.owner.module).ext(body.owner.node).closure.params.len.min(body.args);
        let no = f.norigins as usize;
        if no == 0 {
            return;
        }
        let mut ext = Vector::<bool>::new();
        let mut reach = Vector::<bool>::new();
        let key = body.owner.module as u64 << 32 | body.owner.node as u64;
        let start = ow.cap_reach_pool.len();
        ow.cap_reach_pool.resize_default(start + np as usize);
        ow.cap_reach.insert(key, start as u64 << 16 | np as u64);
        ow.cap_keep.insert(key, self.bc_closure_keep(ow, body, f, np));
        ow.res_deep.insert(key, self.bc_closure_result(body, f, np));
        for p in 0..np {
            let up = f.arg_universal[(body.returns + p) as usize];
            if up == bfx::BF_NONE {
                continue;
            }
            let mut pl = Vector::<tok::Span>::new();
            let st = self.bc_closure_param_lts(body, p, &mut pl);
            ext.truncate(0);
            ext.resize_default(no);
            ext.set(0, !st);
            for i in 0..body.args {
                let l = (body.returns + i) as usize;
                let uo = f.arg_universal[l];
                if st || uo == bfx::BF_NONE || uo == up || pl.len() != 0 && i >= np {
                    continue;
                }
                if i >= np && f.local_origin[l] != bfx::BF_NONE {
                    ext.set(f.local_origin[l] as usize, true);
                }
                let mut ql = Vector::<tok::Span>::new();
                let _ = i < np && self.bc_closure_param_lts(body, i, &mut ql);
                let mut shared = false;
                for a in 0..pl.len() {
                    for b in 0..ql.len() {
                        shared = shared || tc::spans_eq2(self.source, pl[a], self.source, ql[b]);
                    }
                }
                if !shared {
                    ext.set(uo as usize, true);
                }
            }
            reach.truncate(0);
            reach.resize_default(no);
            reach.set(up as usize, true);
            let mut grew = true;
            for _pass in 0..no + 1 {
                if !grew {
                    break;
                }
                grew = false;
                for k in 0..f.subsets.len() {
                    let e = *f.subsets.at(k);
                    if !reach[e.from as usize] || reach[e.to as usize] {
                        continue;
                    }
                    if ext[e.to as usize] {
                        let mut si: u32 = 0;
                        let blk = body.block(self.bc_uni_site(f, e.point, &mut si) as u32);
                        let sp = if si < blk.stmt_len {
                            body.stmt(blk.stmt_start + si).span
                        } else {
                            blk.term.span
                        };
                        self.bc_ir_push(
                            out,
                            seen,
                            CAT_U_STORE,
                            sp,
                            format(
                                "borrowed value does not live long enough: a closure argument is stored where it must outlive the closure",
                            ),
                        );
                        continue;
                    }
                    reach.set(e.to as usize, true);
                    grew = true;
                }
            }
            let mut m: u64 = 0;
            for k in np..body.args {
                let l = (body.returns + k) as usize;
                let lo = f.local_origin[l];
                let uo = f.arg_universal[l];
                if lo != bfx::BF_NONE && reach[lo as usize] || uo != bfx::BF_NONE && reach[uo as usize] {
                    m = if k - np < 64 {
                        m | 1u64 << (k - np) as u64
                    } else {
                        0xFFFFFFFFFFFFFFFFu64
                    };
                }
            }
            ow.cap_reach_pool.set(start + p as usize, m);
        }
    }

    fn bc_closure_result(self: &Self, body: &ir::CoreBody, f: &bfx::BodyFacts, np: u32) bool {
        let no = f.norigins as usize;
        if body.args - np > 64 {
            return false;
        }
        let by_ptr = switch self.mod_ast_ref(body.owner.module).closure_fact_ref(body.owner.node) {
            Some(cf) => cf.mut_caps | cf.ref_caps,
            None => 0u64,
        };
        let mut into = Vector::<bool>::new();
        into.resize_default(no);
        let mut stack = Vector::<u32>::new();
        for r in 0..body.returns {
            let lo = f.local_origin[r as usize];
            if lo != bfx::BF_NONE && !into[lo as usize] {
                into.set(lo as usize, true);
                stack.push(lo);
            }
            if r as usize < f.ret_origin.len() {
                let ro = f.ret_origin[r as usize];
                if ro != bfx::BF_NONE && !into[ro as usize] {
                    into.set(ro as usize, true);
                    stack.push(ro);
                }
            }
        }
        bc_reach_backward(f, &mut into, &mut stack);
        for k in np..body.args {
            let l = (body.returns + k) as usize;
            let lo = f.local_origin[l];
            let uo = f.arg_universal[l];
            if (by_ptr >> (k - np) as u64 & 1u64) == 0 && (lo != bfx::BF_NONE && into[lo as usize] || uo != bfx::BF_NONE && into[uo as usize]) {
                return false;
            }
        }
        let mut isret = Vector::<bool>::new();
        let mut fst = Vector::<u32>::new();
        let mut fe = Vector::<u32>::new();
        let mut seen = Vector::<bool>::new();
        for i in 0..f.loans.len() {
            let ln = *f.loans.at(i);
            let b = body.place(ln.place).base;
            if !into[ln.origin as usize] || ln.through || b < body.returns + np || b >= body.returns + body.args {
                continue;
            }
            if isret.len() == 0 {
                isret.resize_default(no);
                for r in 0..body.returns {
                    let lo = f.local_origin[r as usize];
                    if lo != bfx::BF_NONE {
                        isret.set(lo as usize, true);
                    }
                    if r as usize < f.ret_origin.len() && f.ret_origin[r as usize] != bfx::BF_NONE {
                        isret.set(f.ret_origin[r as usize] as usize, true);
                    }
                }
                bc_subset_csr(f, true, &mut fst, &mut fe);
            }
            seen.truncate(0);
            seen.resize_default(no * 3);
            stack.truncate(0);
            let l0 = (ln.level as u32).min(2);
            seen.set(ln.origin as usize * 3 + l0 as usize, true);
            stack.push(ln.origin * 3 + l0);
            while stack.len() != 0 {
                let x = stack[stack.len() - 1];
                stack.truncate(stack.len() - 1);
                let o = (x / 3) as usize;
                if isret[o] {
                    return false;
                }
                for j in fst[o]..fst[o + 1] {
                    let sb = *f.subsets.at(fe[j as usize] as usize);
                    let nd = bfx::sd_level(sb.delta, x % 3);
                    if nd != bfx::SD_DROP as u32 && !seen[sb.to as usize * 3 + nd as usize] {
                        seen.set(sb.to as usize * 3 + nd as usize, true);
                        stack.push(sb.to * 3 + nd);
                    }
                }
            }
        }
        return true;
    }

    fn bc_closure_keep(self: &Self, ow: &mut bfx::Owner, body: &ir::CoreBody, f: &bfx::BodyFacts, np: u32) u64 {
        let no = f.norigins as usize;
        let by_ptr = switch self.mod_ast_ref(body.owner.module).closure_fact_ref(body.owner.node) {
            Some(cf) => cf.mut_caps | cf.ref_caps,
            None => 0u64,
        };
        let mut keep: u64 = 0;
        let mut into = Vector::<bool>::new();
        into.resize_default(no);
        let mut stack = Vector::<u32>::new();
        for k in np..body.args {
            let lo = f.local_origin[(body.returns + k) as usize];
            let ty = body.local(body.returns + k).ty;
            if lo == bfx::BF_NONE || k - np < 64 && (by_ptr >> (k - np) as u64 & 1u64) != 0 || !ow.owns(
                body.owner,
                body.owner.module,
                ty,
            ) || !ow.observes(body.owner.module, ty) {
                continue;
            }
            keep = keep | bit_or_all(k - np);
            if !into[lo as usize] {
                into.set(lo as usize, true);
                stack.push(lo);
            }
        }
        if stack.len() == 0 {
            return keep;
        }
        bc_reach_backward(f, &mut into, &mut stack);
        for k in np..body.args {
            let l = (body.returns + k) as usize;
            let lo = f.local_origin[l];
            let uo = f.arg_universal[l];
            if lo != bfx::BF_NONE && into[lo as usize] || uo != bfx::BF_NONE && into[uo as usize] {
                keep = keep | bit_or_all(k - np);
            }
        }
        for i in 0..f.loans.len() {
            let ln = *f.loans.at(i);
            let b = body.place(ln.place).base;
            if b >= body.returns + np && b < body.returns + body.args && into[ln.origin as usize] {
                keep = keep | bit_or_all(b - body.returns - np);
            }
        }
        return keep;
    }

    fn bc_closure_param_lts(self: &Self, body: &ir::CoreBody, p: u32, out: &mut Vector<tok::Span>) bool {
        let a = self.mod_ast_ref(body.owner.module);
        let ps = a.ext(body.owner.node).closure.params;
        if p >= ps.len {
            return false;
        }
        let tyn = a.slot_type_node(a.list(ps)[p as usize]);
        if tyn == NODE_NONE {
            return false;
        }
        let tn = *a.at_const(tyn);
        if tn.has_lt_slot() && tc::span_is(self.source, self.tc_lt_name(tn.as_data.indirect_type.lifetime), "'static") {
            return true;
        }
        let mut all = Vector::<tok::Span>::new();
        self.tc_typenode_lifetimes(body.owner.module, tyn, &mut all, 0);
        for i in 0..all.len() {
            if !tc::span_is(self.source, all[i], "'static") {
                out.push(all[i]);
            }
        }
        return false;
    }

    fn bc_ir_conflict(
        self: &mut Self,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        er: &bln::BorrowErr,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        let active_lo = f.loans.at(er.loan as usize);
        let bsp = active_lo.span;
        let bmsg = if active_lo.kind == bfx::LK_SHARED {
            format("immutable borrow occurs here")
        } else if active_lo.kind == bfx::LK_MUT {
            format("mutable borrow occurs here")
        } else {
            format("borrow occurs here")
        };
        if er.acc == bln::ACC_DEAD {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_DANGLE,
                er.span,
                bsp,
                bmsg,
                format(
                    "borrowed value does not live long enough: it is destroyed at the end of this block while a reference to it is still stored",
                ),
            );
            return;
        }
        let mut issue = bfx::BF_NONE;
        for li in 0..f.loans.len() {
            let lo = f.loans.at(li);
            if lo.issued_at == er.point + 1 && lo.span.start == er.span.start && li as u32 != er.loan {
                issue = li as u32;
            }
            if er.acc == bfx::ACC_ACT && lo.activated_at == er.point && lo.span.start == er.span.start && li as u32 != er.loan {
                issue = li as u32;
            }
        }
        let mut autoref_mut = false;
        if issue == bfx::BF_NONE && er.acc == bfx::ACC_WRITE {
            for bi in 0..body.blocks_len() {
                let blk = body.block_ref(bi as u32);
                if f.block_base[bi] + blk.stmt_len * 2 == er.point && blk.term.kind == ir::TM_CALL {
                    autoref_mut = true;
                }
            }
        }
        if issue != bfx::BF_NONE || autoref_mut {
            let mut nk = bfx::LK_MUT;
            if issue != bfx::BF_NONE {
                nk = f.loans.at(issue as usize).kind;
            }
            if nk == bfx::LK_CAP {
                self.bc_ir_push_note(
                    out,
                    seen,
                    CAT_C_CAP,
                    er.span,
                    bsp,
                    bmsg,
                    format("cannot capture this value while it is borrowed"),
                );
                return;
            }
            let k1 = ast::pick(nk == bfx::LK_SHARED, "immutable", "mutable");
            let k2 = ast::pick(active_lo.kind == bfx::LK_SHARED, "immutable", "mutable");
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_ISSUE,
                er.span,
                bsp,
                bmsg,
                format("cannot borrow this value as {} while it is already borrowed as {}", k1, k2),
            );
            return;
        }
        if er.acc == bfx::ACC_READ {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_READ,
                er.span,
                bsp,
                bmsg,
                format("cannot use this value while it is mutably borrowed"),
            );
        } else if er.acc == bfx::ACC_MOVE {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_MOVE,
                er.span,
                bsp,
                bmsg,
                format("cannot move this value while it is borrowed"),
            );
        } else if er.acc == bfx::ACC_FREE {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_FREE,
                er.span,
                bsp,
                bmsg,
                format("cannot free a borrowed value: its owning binding frees it again at scope exit"),
            );
        } else if er.acc == bfx::ACC_CAP {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_CAP,
                er.span,
                bsp,
                bmsg,
                format("cannot capture this value while it is borrowed"),
            );
        } else {
            self.bc_ir_push_note(
                out,
                seen,
                CAT_C_ASSIGN,
                er.span,
                bsp,
                bmsg,
                format("cannot assign to this value while it is borrowed"),
            );
        }
    }

    fn bc_ir_escape(
        self: &mut Self,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        sv: &bln::Solver,
        er: &bln::BorrowErr,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        let lo = f.loans.at(er.loan as usize);
        let mut ret: u32 = bfx::BF_NONE;
        for r in 0..body.returns {
            if r as usize < f.local_origin.len() && f.local_origin[r as usize] != bfx::BF_NONE && sv.origin_reaches(
                lo.origin,
                f.local_origin[r as usize],
            ) {
                ret = r;
            }
        }
        if ret == bfx::BF_NONE {
            let msg = if sv.origin_reaches(lo.origin, 0) {
                format("borrowed value does not live long enough: this value must satisfy 'static")
            } else {
                format(
                    "borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive",
                )
            };
            self.bc_ir_push(out, seen, CAT_ESCAPE, er.span, msg);
            return;
        }
        let rty = body.local(ret).ty;
        let mut is_ref = false;
        if rty != TYPE_NONE {
            let k = self.type_at(rty).kind;
            is_ref = k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_POINTER;
        }
        if is_ref && !lo.pin {
            let base = body.place(lo.place).base;
            let mut what = "local variable";
            if body.local(base).storage == ir::LS_ARG {
                what = "function parameter";
                if body.owner.node != NODE_NONE && self.mod_ast_ref(body.owner.module).at_const(body.owner.node).kind == NodeKind::NODE_CLOSURE && base >= body.returns + self.mod_ast_ref(
                    body.owner.module,
                ).ext(body.owner.node).closure.params.len {
                    what = "closure capture (a closure holds its captures by copy; capture a reference instead)";
                }
            }
            self.bc_ir_push(
                out,
                seen,
                CAT_ESCAPE,
                er.span,
                format("returning a pointer/reference to a {}, which does not outlive the call", what),
            );
        } else {
            let what = ast::pick(is_ref, "a reference borrowed", "a value borrowing");
            self.bc_ir_push(
                out,
                seen,
                CAT_ESCAPE,
                er.span,
                format("returning {} from a local, which does not outlive the call", what),
            );
        }
    }

    pub(package) fn bc_ir_emit(self: &mut Self, res: &mut Vector<FlowErr>) {
        for i in 0..res.len() {
            let start = res.at(i).start;
            let len = res.at(i).len;
            let nstart = res.at(i).note_start;
            let nlen = res.at(i).note_len;
            let cat = res.at(i).cat;
            let msg = replace(&mut res[i].msg, String::new());
            let nmsg = replace(&mut res[i].note_msg, String::new());
            let di = self.errors.emit_ordered(cat_code(cat), self.err_wm, start, len, msg);
            if nmsg.len() != 0 {
                if nlen != 0 {
                    self.errors.note_span_at(di, tok::Span::new(nstart, nstart + nlen), nmsg);
                } else {
                    self.errors.note_at(di, nmsg);
                }
            }
            if cat == CAT_F_CONST {
                self.errors.note_at(
                    di,
                    format(
                        "a constant of an owning type is read or borrowed, never moved: the copy would free storage the constant still owns",
                    ),
                );
            }
            if cat == CAT_MOVED_PARAM {
                self.errors.note_at(
                    di,
                    format(
                        "a value of a type parameter moves on every use: add a 'Copy' bound to the parameter to copy it, or borrow it",
                    ),
                );
            }
            if cat == CAT_U_RET {
                self.errors.note_at(
                    di,
                    format(
                        "declare the relationship in the signature, e.g. add `'b: 'a` where the argument's lifetime must outlive the return",
                    ),
                );
            }
            if cat == CAT_U_STORE {
                self.errors.note_at(
                    di,
                    format(
                        "tie the lifetimes with a shared parameter, e.g. `fn f<'a>(dst: &mut Vector<&'a T>, src: &'a T)`",
                    ),
                );
            }
            if cat == CAT_C_ISSUE {
                self.errors.note_at(
                    di,
                    format(
                        "a value may have many '&' borrows or a single '&mut', not both; the earlier borrow must end first",
                    ),
                );
            }
        }
    }
}
