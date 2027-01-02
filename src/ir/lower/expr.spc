// Core IR lowering for expressions, calls, intrinsics, and closures.
import ir::lower::core as *;
import ir::lower::stmt as *;
import ir::lower::places_match as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import module::loader as loader;
import ir::core as ir;
import ir::interp as iri;
import pattern::pattern as pat;

extend Lowerer {
    pub(module) fn lower_expr(self: &mut Self, id: NodeId) ir::OperandId {
        return self.lower_expr_d(id, ir::IR_NONE);
    }

    pub(module) fn lower_into(self: &mut Self, id: NodeId, dest: ir::PlaceId, user: bool, sp: tok::Span) bool {
        let op = self.lower_expr_d(id, dest);
        if op == ir::IR_NONE {
            return false;
        }
        if op != WROTE {
            if user {
                self.mark_user_move(op);
            }
            let ty = self.t.places.at(dest as usize).ty;
            self.assign(dest, self.rv_use(op, ty), sp);
        }
        return true;
    }

    pub(module) fn value_temp(self: &mut Self, id: NodeId, user: bool, sp: tok::Span) ir::PlaceId {
        if self.plain_value(id) && self.nty(id) != TYPE_NONE {
            let pl = self.place_of_local(self.temp(self.nty(id), sp));
            if !self.lower_into(id, pl, user, sp) {
                return ir::IR_NONE;
            }
            return pl;
        }
        let op = self.lower_expr(id);
        if op == ir::IR_NONE {
            return ir::IR_NONE;
        }
        if user {
            self.mark_user_move(op);
        }
        return self.spill(op, sp);
    }

    pub(module) const fn built_def(self: &Self, pl: ir::PlaceId, s0: u32, b0: u32, blk0: ir::BlockId) ir::RvalueId {
        let b = &self.t;
        let x = b.places.at(pl as usize).base;
        if b.places.at(pl as usize).proj_len != 0 {
            return ir::IR_NONE;
        }
        let mut n: u32 = 0;
        let mut rid = ir::IR_NONE;
        for i in s0..b.statements.len() as u32 {
            let st = *b.statements.at(i as usize);
            if st.kind == ir::ST_ASSIGN && b.places.at(st.place as usize).base == x {
                n += 1;
                if i >= self.run_start && b.places.at(st.place as usize).proj_len == 0 {
                    rid = st.rvalue;
                }
            }
        }
        for i in b0..b.blocks.len() as u32 + 1 {
            let t = b.blocks.at(pick(i == b0, blk0, i - 1) as usize).term;
            for j in 0..pick(t.kind == ir::TM_CALL, t.dests_len, 0) {
                let d = b.dest_pool[(t.dests_start + j) as usize];
                if d != ir::IR_NONE && b.places.at(d as usize).base == x {
                    return ir::IR_NONE;
                }
            }
        }
        return pick(n == 1, rid, ir::IR_NONE);
    }

    pub(module) fn note_known(self: &mut Self, l: ir::LocalId, rid: ir::RvalueId) {
        self.known.insert(l, rid);
        self.known_keys.push(l);
    }

    pub(module) fn forget_known(self: &mut Self, mark: usize) {
        for i in mark..self.known_keys.len() {
            self.known.remove(&self.known_keys[i]);
        }
        self.known_keys.truncate(mark);
    }

    pub(module) fn place_variant(self: &Self, pl: ir::PlaceId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let b = &self.t;
        let mut path = Array::<u32, 8> {};
        let mut n: usize = 0;
        let mut at: usize = 0;
        let mut x = ir::IR_NONE;
        let mut next = pl;
        for _ in 0..16 {
            if next != ir::IR_NONE {
                let q = *b.places.at(next as usize);
                let m = q.proj_len as usize;
                if m + n - at > 8 {
                    return none;
                }
                let mut tmp = Array::<u32, 8> {};
                for i in 0..m {
                    tmp[i] = q.proj_start + i as u32;
                }
                for i in at..n {
                    tmp[m + i - at] = path[i];
                }
                path = tmp;
                n = m + n - at;
                at = 0;
                x = q.base;
                next = ir::IR_NONE;
            }
            let rid = switch self.known.get(&x) {
                Some(v) => *v,
                None => ir::IR_NONE,
            };
            if rid == ir::IR_NONE {
                return none;
            }
            let rv = *b.rvalues.at(rid as usize);
            if rv.kind == ir::RV_USE {
                let op = *b.operands.at(rv.a as usize);
                if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                    return none;
                }
                next = op.data;
                continue;
            }
            if rv.kind != ir::RV_AGGREGATE {
                return none;
            }
            if at == n {
                return pick(rv.c == ir::AGG_VARIANT, rv.item, none);
            }
            let mut pj = *b.projections.at(path[at] as usize);
            if pj.kind == ir::PJ_DOWNCAST {
                if rv.c != ir::AGG_VARIANT || rv.item.node != pj.sub || at + 1 == n {
                    return none;
                }
                at += 1;
                pj = *b.projections.at(path[at] as usize);
            } else if rv.c != ir::AGG_STRUCT && rv.c != ir::AGG_TUPLE {
                return none;
            }
            if pj.kind != ir::PJ_FIELD || pj.data == ir::PJ_UNION_FIELD {
                return none;
            }
            let k = if pj.data != ir::IR_NONE {
                pj.data as i64
            } else {
                self.member_pos(pick(rv.item.node != NODE_NONE, rv.item, self.nominal_of(rv.target)), pj.sub)
            };
            if k < 0 || k >= rv.b as i64 {
                return none;
            }
            let o = b.oper_pool[(rv.a + k as u32) as usize];
            if o == ir::IR_NONE {
                return none;
            }
            let mo = *b.operands.at(o as usize);
            if mo.kind != ir::OP_COPY && mo.kind != ir::OP_MOVE {
                return none;
            }
            at += 1;
            next = mo.data;
        }
        return none;
    }

    fn member_pos(self: &Self, d: DefId, sub: NodeId) i64 {
        if d.node == NODE_NONE || sub == NODE_NONE {
            return -1;
        }
        let da = self.p().module_ast_const(d.module);
        let nd = da.at_const(d.node);
        let ms = if nd.kind == NodeKind::NODE_VARIANT {
            nd.as_data.variant.payload
        } else if nd.kind == NodeKind::NODE_STRUCT {
            da.ext(d.node).aggregate.members
        } else {
            return -1;
        };
        for j in 0..ms.len {
            if da.list(ms)[j as usize] == sub {
                return j;
            }
        }
        return -1;
    }

    pub(module) fn plain_value(self: &Self, id: NodeId) bool {
        if self.f.coercion(id) != null || self.f.dyn_conv(id) != null || self.f.wide_lit(id) != null {
            return false;
        }
        let n = self.f.node(id);
        let star = n.kind == NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Star;
        return n.kind == NodeKind::NODE_MEMBER || star || self.f.derefs(id) == null;
    }

    fn lower_expr_d(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        if id == NODE_NONE || self.err.len() != 0 {
            return ir::IR_NONE;
        }
        {
            let mut aop = NODE_NONE;
            let mut pty = TYPE_NONE;
            let n = self.f.node(id);
            if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Ampersand {
                switch self.f.coercion_opt(id) {
                    Some(co) => {
                        if co.method.node == NODE_NONE && co.target != TYPE_NONE && self.f.ty(co.target).kind == TypeKind::TYPE_POINTER {
                            aop = n.as_data.unary.operand;
                            pty = co.target;
                        }
                    },
                    None => {},
                }
            }
            if aop != NODE_NONE {
                let sp = self.f.node(id).span;
                let apl = self.lower_place(aop);
                if apl == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                return self.addr_op(apl, self.nty(id), pty, sp, dest);
            }
        }
        let mut bdest = ir::IR_NONE;
        if dest != ir::IR_NONE && self.plain_value(id) && self.nty(id) == self.t.places.at(dest as usize).ty {
            bdest = dest;
        }
        let base = self.lower_expr_base(id, bdest);
        if base == ir::IR_NONE || base == WROTE {
            return base;
        }
        return self.apply_adjust_d(id, base, self.f.node(id).span, dest);
    }

    fn apply_adjust(self: &mut Self, id: NodeId, base: ir::OperandId, sp: tok::Span) ir::OperandId {
        return self.apply_adjust_d(id, base, sp, ir::IR_NONE);
    }

    fn apply_adjust_d(self: &mut Self, id: NodeId, base: ir::OperandId, sp: tok::Span, dest: ir::PlaceId) ir::OperandId {
        let mut op = base;
        {
            let nk = self.f.node(id).kind;
            let star = nk == NodeKind::NODE_UNARY && self.f.node(id).as_unary().op == tt::TokenType::Star;
            if nk != NodeKind::NODE_MEMBER && !star {
                switch self.f.derefs_opt(id) {
                    Some(du) => {
                        for s in 0..du.n {
                            let m = du.method[s as usize];
                            if m.node == NODE_NONE {
                                continue;
                            }
                            let rt = du.recv[s as usize];
                            let mut rt2 = self.deref_ret_ty(m, rt);
                            if rt2 == TYPE_NONE {
                                rt2 = rt;
                            }
                            let start = self.t.oper_pool.len() as u32;
                            self.t.oper_pool.push(op);
                            let rpl = self.emit_call_to(
                                m,
                                ir::IR_NONE,
                                start,
                                1,
                                0,
                                0,
                                TYPE_NONE,
                                TYPE_NONE,
                                rt2,
                                sp,
                                ir::IR_NONE,
                            );
                            self.maybe_cancel_check(id, m, false, 0, rpl, rt2, sp);
                            op = self.copy_op(rpl);
                        }
                    },
                    None => {},
                }
            }
        }
        let mut has_co = false;
        let mut cov = CoerceUse {};
        switch self.f.coercion_opt(id) {
            Some(c) => {
                has_co = true;
                cov = c;
            },
            None => {},
        }
        let dy = self.f.dyn_conv(id);
        {
            let ot = self.t.operands.at(op as usize).ty;
            if ot != TYPE_NONE && self.f.ty(ot).kind == TypeKind::TYPE_ARRAY {
                let mut vt = self.nty(id);
                if has_co && self.view_kind(cov.target) != 0 {
                    vt = cov.target;
                    has_co = false;
                }
                let fin = pick(!has_co && dy == null, dest, ir::IR_NONE);
                let vk = self.view_kind(vt);
                if vk != 0 {
                    op = self.view_of(op, id, vt, vk, sp, fin);
                } else if vt != TYPE_NONE && self.f.ty(vt).kind == TypeKind::TYPE_SIMD {
                    op = self.rv_out(fin, ir::rv(ir::RV_CAST, op, ir::CAST_SIMD_ARRAY, 0, vt), sp);
                }
                if op == WROTE {
                    return op;
                }
            }
        }
        if has_co && self.view_kind(cov.target) == 1 && self.view_kind(self.t.operands.at(op as usize).ty) == 2 {
            op = self.rv_out(pick(dy == null, dest, ir::IR_NONE), ir::rv(ir::RV_USE, op, 1, 0, cov.target), sp);
            if op == WROTE {
                return op;
            }
            has_co = false;
        }
        if has_co && self.f.wide_lit(id) != null {
            let target = cov.target;
            let wi = self.p().module_ast_const(self.body.module).wide_lit_of(id);
            return self.kop(ir::CK_WIDE, target, wi, sp);
        }
        if has_co && cov.method.node == NODE_NONE && self.f.ty(cov.target).has_pat() && self.f.node(id).kind == NodeKind::NODE_ASSIGNMENT {
            has_co = false;
        }
        if has_co && cov.method.node == NODE_NONE && self.f.ty(cov.target).has_pat() {
            let target = cov.target;
            self.lower_pat_check(op, target, sp);
            op = self.rv_out(pick(dy == null, dest, ir::IR_NONE), self.rv_use(op, target), sp);
            if op == WROTE {
                return op;
            }
            has_co = false;
        }
        if has_co {
            let target = cov.target;
            let method = cov.method;
            let ck: u8 = pick(method.node != NODE_NONE, ir::CAST_COERCE_FROM, ir::CAST_NUMERIC);
            op = self.rv_out(
                pick(dy == null, dest, ir::IR_NONE),
                ir::Rvalue { kind: ir::RV_CAST, a: op, b: ck, c: 0, target: target, item: method },
                sp,
            );
            if op == WROTE {
                return op;
            }
        }
        if dy != null {
            let d = unsafe &*dy;
            op = self.rv_out(dest, ir::rv(ir::RV_DYN, op, d.alloc, 0, d.dyn_ty), sp);
        }
        return op;
    }

    fn param_is_ptr(self: &mut Self, target: DefId, callee_op: ir::OperandId, i: u32) bool {
        if target.node != NODE_NONE {
            let ca = self.p().module_ast_const(target.module);
            let n = ca.at_const(target.node);
            if n.kind != NodeKind::NODE_FUNCTION || i >= ca.ext(target.node).function.params.len {
                return false;
            }
            let pn = ca.at_const(ca.list(ca.ext(target.node).function.params)[i as usize]).as_data.parameter.ty;
            return pn != NODE_NONE && ca.at_const(pn).kind == NodeKind::NODE_POINTER_TYPE;
        }
        if callee_op == ir::IR_NONE {
            return false;
        }
        let fy = *self.f.ty(self.t.operands.at(callee_op as usize).ty);
        let sa = self.p().module_ast_const(self.module);
        if !fy.fn_sig() || i >= sa.sig_len(&fy, false) {
            return false;
        }
        return self.f.ty(sa.sig_at(&fy, false, i)).kind == TypeKind::TYPE_POINTER;
    }

    fn lower_slot(self: &mut Self, e: NodeId, ptr: bool, sp: tok::Span) ir::OperandId {
        let op = self.lower_expr(e);
        if !ptr || op == ir::IR_NONE {
            return op;
        }
        let ot = self.t.operands.at(op as usize).ty;
        if ot == TYPE_NONE || self.f.ty(ot).kind != TypeKind::TYPE_REFERENCE {
            return op;
        }
        let y = *self.f.ty(ot);
        let q = pick(
            y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8,
            TypeQualifier::TYPE_QUAL_MUT as u8,
            TypeQualifier::TYPE_QUAL_CONST as u8,
        );
        let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
        let pt = sa.intern_type(Ty { kind: TYPE_POINTER, qualifier: q, as_data: TyAs { elem: y.as_data.elem } });
        let r = self.copy_op(self.rv_temp(ir::rv(ir::RV_CAST, op, self.cast_kind(ot, pt), 0, pt), sp));
        self.tp(ir::TP_CAST_ERASE, 0, e);
        return r;
    }

    fn view_of(self: &mut Self, op: ir::OperandId, key: NodeId, vt: TypeId, vk: u32, sp: tok::Span, dest: ir::PlaceId) ir::OperandId {
        let _ = self.own_temp(op, key);
        return self.rv_out(dest, ir::rv(ir::RV_USE, op, vk, 0, vt), sp);
    }

    fn arm_view(self: &mut Self, op: ir::OperandId, arm: NodeId, ty: TypeId, sp: tok::Span, dest: ir::PlaceId) ir::OperandId {
        let ot = self.t.operands.at(op as usize).ty;
        if ot == TYPE_NONE || self.f.ty(ot).kind != TypeKind::TYPE_ARRAY {
            return op;
        }
        let vk = self.view_kind(ty);
        if vk == 0 {
            return op;
        }
        return self.view_of(op, arm, ty, vk, sp, dest);
    }

    // Lower a single AST expression node `id` into a Core IR operand, optionally writing directly into `dest`.
    // Handles reflection `type_info().qualified_name` folding, `unsafe`/`move` wrapper peeling, `&x as *T`
    // address-of folding, discriminant casts, control-flow expressions, and aggregate/closure constructors.
    fn lower_expr_base(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        // Phase 1: fast-path `type_info<T>().qualified_name`, literals, quantifiers, `old(...)`, and place/value items.
        let k = self.f.node(id).kind;
        let sp = self.f.node(id).span;
        let ty = self.nty(id);
        if k == NodeKind::NODE_MEMBER && self.node_name_eq(self.f.node(id).as_data.member.member, "qualified_name") {
            let call = self.f.node(id).as_data.member.object;
            if self.f.node(call).kind == NodeKind::NODE_CALL && self.is_intrinsic_callee(
                self.f.node(call).as_data.call.callee,
                "type_info",
            ) {
                switch self.f.type_args_opt(call) {
                    Some(mu) => {
                        if mu.n != 0 {
                            return self.intrinsic_value(ir::IN_TYPE_NAME, mu.args[0], ty, sp, dest);
                        }
                    },
                    None => {},
                }
            }
        }
        if k == NodeKind::NODE_LITERAL {
            return self.lower_literal(id);
        }
        if k == NodeKind::NODE_FORALL || k == NodeKind::NODE_EXISTS {
            return self.lower_quantifier(id, dest);
        }
        if k == NodeKind::NODE_OLD {
            let o = self.local_of(id);
            if o == ir::IR_NONE {
                self.fail_at("old", id);
                return ir::IR_NONE;
            }
            return self.copy_op(self.place_of_local(o));
        }
        if k == NodeKind::NODE_IDENTIFIER || k == NodeKind::NODE_MEMBER || k == NodeKind::NODE_INDEX {
            let vi = self.value_item(id);
            if vi.node != NODE_NONE {
                return self.item_value(id, vi, ty, sp, dest);
            }
            let pl = self.lower_place(id);
            if pl == ir::IR_NONE {
                return ir::IR_NONE;
            }
            return self.copy_op(pl);
        }
        // Phase 2: lower unary/binary/assignment/call and checked/unchecked casts (folding `&place as *T` directly to `RV_ADDR`).
        if k == NodeKind::NODE_UNARY {
            let uop0 = self.f.node(id).as_unary().op;
            if uop0 == tt::TokenType::Unsafe || uop0 == tt::TokenType::Move {
                if uop0 == tt::TokenType::Unsafe {
                    self.note_unsafe(id);
                }
                let mut inner0 = self.f.node(id).as_data.unary.operand;
                loop {
                    let inn = self.f.node(inner0);
                    if inn.kind == NodeKind::NODE_UNARY && (inn.as_unary().op == tt::TokenType::Unsafe || inn.as_unary().op == tt::TokenType::Move) {
                        let outer = inner0;
                        inner0 = inn.as_data.unary.operand;
                        if inn.as_unary().op == tt::TokenType::Unsafe {
                            self.note_unsafe(outer);
                        }
                        continue;
                    }
                    break;
                }
                let ik = self.f.node(inner0).kind;
                let deref0 = ik == NodeKind::NODE_UNARY && self.f.node(inner0).as_unary().op == tt::TokenType::Star;
                if ik == NodeKind::NODE_IDENTIFIER || ik == NodeKind::NODE_MEMBER || ik == NodeKind::NODE_INDEX || deref0 {
                    let pl = self.lower_place(id);
                    if pl == ir::IR_NONE {
                        return ir::IR_NONE;
                    }
                    return self.copy_op(pl);
                }
            }
            return self.lower_unary(id, dest);
        }
        if k == NodeKind::NODE_BINARY {
            return self.lower_binary(id, dest);
        }
        if k == NodeKind::NODE_ASSIGNMENT {
            return self.lower_assignment(id);
        }
        if k == NodeKind::NODE_CALL {
            return self.lower_call(id, dest);
        }
        if k == NodeKind::NODE_CAST && self.f.node(id).as_cast().checked {
            return self.lower_checked_cast(id, ty, dest);
        }
        if k == NodeKind::NODE_CAST {
            let d = self.f.node(id).as_cast();
            let er9 = ty != TYPE_NONE && self.f.ty(ty).kind == TypeKind::TYPE_POINTER && self.nty(d.expression) != TYPE_NONE && self.f.ty(
                self.nty(d.expression),
            ).kind == TypeKind::TYPE_REFERENCE;
            if ty != TYPE_NONE && self.f.ty(ty).kind == TypeKind::TYPE_POINTER {
                let mut e = d.expression;
                loop {
                    let en = self.f.node(e);
                    if en.kind == NodeKind::NODE_UNARY && (en.as_unary().op == tt::TokenType::Move || en.as_unary().op == tt::TokenType::Unsafe) {
                        let outer = e;
                        e = en.as_data.unary.operand;
                        if en.as_unary().op == tt::TokenType::Unsafe {
                            self.note_unsafe(outer);
                        }
                    } else {
                        break;
                    }
                }
                let mut aop = NODE_NONE;
                {
                    let en = self.f.node(e);
                    if en.kind == NodeKind::NODE_UNARY && en.as_unary().op == tt::TokenType::Ampersand && self.f.coercion(
                        e,
                    ) == null {
                        aop = en.as_data.unary.operand;
                    }
                }
                if aop != NODE_NONE {
                    let apl = self.lower_place(aop);
                    if apl != ir::IR_NONE {
                        let a = self.addr_op(apl, self.nty(e), ty, sp, dest);
                        if er9 {
                            self.tp(ir::TP_CAST_ERASE, 0, d.expression);
                        }
                        return a;
                    }
                }
            }
            let op = self.lower_expr(d.expression);
            if op == ir::IR_NONE || self.f.dyn_conv(d.expression) != null {
                return op;
            }
            let mut cty = ty;
            if cty == TYPE_NONE && d.ty != NODE_NONE {
                let tk9 = self.f.node(d.ty).kind;
                if tk9 == NodeKind::NODE_TYPE_PATH || tk9 == NodeKind::NODE_IDENTIFIER {
                    let rd9 = self.f.res(d.ty);
                    let mut bb9: i32 = -1;
                    if rd9.node != NODE_NONE {
                        bb9 = self.p().builtin_of_decl(rd9.module, rd9.node);
                    } else if tk9 == NodeKind::NODE_IDENTIFIER {
                        bb9 = bt_of_name(self.src, self.f.node(d.ty).as_data.name.text);
                    } else {
                        let parts9 = self.f.node(d.ty).as_data.type_path.parts;
                        if parts9.len == 1 {
                            bb9 = bt_of_name(self.src, self.f.node(self.f.list(parts9)[0]).as_data.name.text);
                        }
                    }
                    if bb9 >= 0 {
                        cty = Ast::builtin((bb9 as u8) as BuiltinType);
                    }
                }
            }
            self.check_discriminant(op, cty, self.f.node(id).span);
            let ck = self.cast_kind(self.t.operands.at(op as usize).ty, cty);
            let r = self.rv_out(dest, ir::rv(ir::RV_CAST, op, ck, 0, cty), sp);
            if er9 {
                self.tp(ir::TP_CAST_ERASE, 0, d.expression);
            }
            return r;
        }
        // Phase 3: lower aggregate initializers, control-flow expressions (`if`/`match`/`while`/block), size/align, va, closures, and paths.
        if k == NodeKind::NODE_STRUCT_INITIALIZER {
            return self.lower_struct_init(id, dest);
        }
        if k == NodeKind::NODE_ARRAY_LITERAL || k == NodeKind::NODE_TUPLE {
            return self.lower_array_or_tuple(id, dest);
        }
        if k == NodeKind::NODE_RANGE {
            return self.lower_range(id, dest);
        }
        if k == NodeKind::NODE_IF {
            return self.lower_if_expr(id, dest);
        }
        if k == NodeKind::NODE_MATCH {
            let pl = self.out_place(dest, ty, sp);
            if !self.lower_match(id, pl) {
                return ir::IR_NONE;
            }
            return self.out_op(dest, pl);
        }
        if k == NodeKind::NODE_WHILE {
            let pl = self.out_place(dest, ty, sp);
            self.lower_loop_expr(id, pl);
            return self.out_op(dest, pl);
        }
        if k == NodeKind::NODE_BLOCK {
            let pl = self.out_place(dest, ty, sp);
            let outer = self.ext;
            self.ext = ExtCx { arm: id, val: self.value_tail(id), rf: NODE_NONE, depth: self.ext_depth_for(id) };
            self.lower_value_block(id, pl, false);
            self.ext = outer;
            return self.out_op(dest, pl);
        }
        if k == NodeKind::NODE_SIZEOF || k == NodeKind::NODE_ALIGNOF {
            let ik: u8 = pick(k == NodeKind::NODE_SIZEOF, ir::IN_SIZEOF, ir::IN_ALIGNOF);
            return self.intrinsic_value(ik, self.nty(self.f.node(id).as_data.single.value), ty, sp, dest);
        }
        if k == NodeKind::NODE_VA_EXPR {
            return self.lower_va(id, dest);
        }
        if k == NodeKind::NODE_CLOSURE {
            return self.lower_closure(id, dest);
        }
        if k == NodeKind::NODE_GENERIC_SPECIALIZATION {
            let d = self.f.node(id).as_data.specialization;
            return self.lower_expr_named(d.expression, id);
        }
        if k == NodeKind::NODE_TYPE_PATH {
            return self.lower_path_value(id, dest);
        }
        self.fail_at("expr-kind", id);
        return ir::IR_NONE;
    }

    fn lower_expr_named(self: &mut Self, inner: NodeId, outer: NodeId) ir::OperandId {
        let k = self.f.node(inner).kind;
        if k == NodeKind::NODE_IDENTIFIER || k == NodeKind::NODE_TYPE_PATH || k == NodeKind::NODE_MEMBER {
            let mut d = self.f.res(outer);
            if d.node == NODE_NONE {
                d = self.f.res(inner);
            }
            let ty = self.nty(outer);
            let sp = self.f.node(outer).span;
            if d.node != NODE_NONE {
                let ts = self.body.targ_pool.len() as u32;
                let tn = self.copy_targs(outer);
                return self.const_op(
                    ir::Constant { kind: ir::CK_ITEM, ty: ty, val: ir::targ_val(ts, tn), raw: sp, item: d },
                );
            }
        }
        return self.lower_expr(inner);
    }

    fn lower_literal(self: &mut Self, id: NodeId) ir::OperandId {
        let d = self.f.node(id).as_literal();
        let ty = self.nty(id);
        let w = self.f.wide_lit(id);
        if w != null {
            let wi = self.p().module_ast_const(self.body.module).wide_lit_of(id);
            return self.kop(ir::CK_WIDE, ty, wi, d.raw);
        }
        let t = d.token_type;
        if t == tt::TokenType::True {
            return self.kop(ir::CK_BOOL, ty, 1, d.raw);
        }
        if t == tt::TokenType::False {
            return self.kop(ir::CK_BOOL, ty, 0, d.raw);
        }
        if t == tt::TokenType::StringLiteral || t == tt::TokenType::MatchertextLiteral || t == tt::TokenType::RawStringLiteral || t == tt::TokenType::ByteStringLiteral {
            let segf: i64 = ast::pick(d.seg, 256, 0);
            return self.kop(ir::CK_STR, ty, t as i64 | segf, d.raw);
        }
        if t == tt::TokenType::FloatLiteral {
            return self.kop(ir::CK_FLOAT, ty, 0, d.raw);
        }
        if t == tt::TokenType::Null {
            return self.kop(ir::CK_INT, ty, 0, d.raw);
        }
        if t == tt::TokenType::CharacterLiteral || t == tt::TokenType::ByteCharacterLiteral {
            return self.kop(ir::CK_INT, ty, tok::char_literal_value(self.src, d.raw).unwrap_or(0), d.raw);
        }
        let c = ir::Constant {
            kind: ir::CK_INT,
            ty: ty,
            val: 0,
            raw: d.raw,
            item: DefId { module: 0, node: NODE_NONE },
        };
        let mut v: i64 = 0;
        let _ = c.int_value(self.src, &mut v);
        return self.kop(ir::CK_INT, ty, v, d.raw);
    }

    fn lower_unary(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        let d = self.f.node(id).as_unary();
        if d.op == tt::TokenType::Move || d.op == tt::TokenType::Unsafe {
            return self.lower_expr_d(d.operand, dest);
        }
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        if d.op == tt::TokenType::Ampersand && ty != TYPE_NONE && ty == self.nty(d.operand) {
            return self.lower_expr_d(d.operand, dest);
        }
        if d.op == tt::TokenType::Ampersand && ty != TYPE_NONE && self.f.ty(ty).kind == TypeKind::TYPE_REFERENCE && self.f.derefs(
            id,
        ) == null {
            let on = *self.f.node(d.operand);
            if on.kind == NodeKind::NODE_UNARY && on.as_unary().op == tt::TokenType::Star && self.f.derefs(d.operand) == null {
                let inner = on.as_data.unary.operand;
                let it = self.nty(inner);
                let ik = self.f.node(inner).kind;
                if it != TYPE_NONE && self.f.ty(it).kind == TypeKind::TYPE_POINTER && (ik == NodeKind::NODE_BINARY || ik == NodeKind::NODE_CALL) {
                    self.tp(ir::TP_REF, 0, id);
                    let pop = self.lower_expr(inner);
                    if pop == ir::IR_NONE {
                        return ir::IR_NONE;
                    }
                    return self.rv_out(dest, ir::rv(ir::RV_USE, pop, 0, 0, ty), sp);
                }
            }
        }
        if d.op == tt::TokenType::Ampersand || d.op == tt::TokenType::AmpersandAmpersand {
            let rf = self.ext.rf;
            if self.ext_on(id) {
                self.ext.rf = d.operand;
            }
            let pl = self.lower_place(d.operand);
            self.ext.rf = rf;
            if pl == ir::IR_NONE {
                return ir::IR_NONE;
            }
            if d.op == tt::TokenType::Ampersand {
                self.tp(ir::TP_REF, 0, id);
            }
            let mutable: u32 = ast::pick(d.qualifier == TypeQualifier::TYPE_QUAL_MUT, 1, 0);
            let mut rk = ir::RV_REF;
            if ty != TYPE_NONE && self.f.ty(ty).kind == TypeKind::TYPE_POINTER {
                rk = ir::RV_ADDR;
            }
            if rk == ir::RV_REF && ty != TYPE_NONE && self.f.ty(ty).kind == TypeKind::TYPE_REFERENCE && self.f.ty(ty).qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                self.note_mut_bind(d.operand);
            }
            let mut bty = ty;
            if ty != TYPE_NONE && self.f.derefs(id) != null {
                let q = if self.f.ty(ty).kind == TypeKind::TYPE_REFERENCE {
                    self.f.ty(ty).qualifier
                } else {
                    pick(mutable == 1, TypeQualifier::TYPE_QUAL_MUT as u8, TypeQualifier::TYPE_QUAL_NONE as u8)
                };
                let pty = self.t.places.at(pl as usize).ty;
                let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
                bty = sa.intern_type(Ty { kind: TYPE_REFERENCE, qualifier: q, as_data: TyAs { elem: pty } });
            }
            return self.rv_out(dest, ir::rv(rk, pl, mutable, 0, bty), sp);
        }
        if d.op == tt::TokenType::Star {
            let pl = self.lower_place(id);
            if pl == ir::IR_NONE {
                return ir::IR_NONE;
            }
            return self.copy_op(pl);
        }
        if d.op == tt::TokenType::Question {
            return self.lower_question(id, d.operand, dest);
        }
        if self.f.wide_lit(id) != null {
            let wi = self.p().module_ast_const(self.body.module).wide_lit_of(id);
            return self.kop(ir::CK_WIDE, ty, wi, sp);
        }
        let mut op = ir::IR_NONE;
        if d.op == tt::TokenType::Minus && self.f.node(d.operand).kind == NodeKind::NODE_LITERAL {
            let mut mag: u64 = 0;
            let lit_ok = lit_int_value(self.src, self.f.node(d.operand).as_data.literal.raw, &mut mag);
            op = self.lower_expr(d.operand);
            if op == ir::IR_NONE {
                return ir::IR_NONE;
            }
            if lit_ok {
                let o9 = *self.t.operands.at(op as usize);
                if o9.kind == ir::OP_CONST {
                    let c9 = *self.t.constants.at(o9.data as usize);
                    if c9.kind == ir::CK_INT {
                        let v9 = mag.wrapping_neg() as i64;
                        let mut ty9 = ty;
                        if (v9 < -2147483648 || v9 > 2147483647) && ty9 != TYPE_NONE {
                            let yv = *self.f.ty(ty9);
                            if yv.kind == TypeKind::TYPE_BUILTIN && (yv.builtin() == BuiltinType::BT_I32 || yv.builtin() == BuiltinType::BT_I16 || yv.builtin() == BuiltinType::BT_I8) {
                                ty9 = Ast::builtin(BuiltinType::BT_I64);
                            }
                        }
                        return self.kop(ir::CK_INT, ty9, v9, sp);
                    }
                }
            }
        }
        if op == ir::IR_NONE {
            op = self.lower_expr(d.operand);
            if op == ir::IR_NONE {
                return ir::IR_NONE;
            }
        }
        switch self.f.op_method(id) {
            Some(m) => {
                return self.lower_op_call_from(
                    id,
                    (m >> 32) as ModuleId,
                    (m & 0xFFFFFFFFu64) as NodeId,
                    op,
                    NODE_NONE,
                    ty,
                    false,
                    dest,
                );
            },
            None => {},
        }
        return self.rv_out(dest, ir::rv(ir::RV_UNARY, op, d.op as u32, 0, ty), sp);
    }

    fn lower_question(self: &mut Self, id: NodeId, operand: NodeId, dest: ir::PlaceId) ir::OperandId {
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        let vpl = self.value_temp(operand, true, sp);
        if vpl == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let mut ok_ord: i64 = -1;
        let vd = self.carrier_variant(self.t.places.at(vpl as usize).ty, "Some", "Ok", &mut ok_ord);
        if ok_ord < 0 {
            self.fail_at("question-carrier", id);
            return ir::IR_NONE;
        }
        let ut = Ast::builtin(BuiltinType::BT_U32);
        let dp = self.rv_temp(ir::rv(ir::RV_DISCRIMINANT, vpl, 0, 0, ut), sp);
        let oop = self.kop(ir::CK_INT, ut, ok_ord, sp);
        let eq = self.eq_test(dp, oop, sp);
        let start = self.t.oper_pool.len() as u32;
        self.t.oper_pool.push(eq);
        let cond = self.copy_op(
            self.rv_temp(ir::rv(ir::RV_INTRINSIC, start, 1, ir::IN_LIKELY, Ast::builtin(BuiltinType::BT_BOOL)), sp),
        );
        let ok_b = self.open_block();
        let err_b = self.open_block();
        self.branch_on(cond, ok_b, err_b, err_b, sp);
        if self.body.returns != 0 {
            let vty = self.t.places.at(vpl as usize).ty;
            let mut err_ord: i64 = -1;
            let evd = self.carrier_variant(vty, "None", "Err", &mut err_ord);
            let rt = self.t.locals.at(0).ty;
            let mut rerr: i64 = -1;
            let rev = self.carrier_variant(rt, "None", "Err", &mut rerr);
            if err_ord < 0 || rerr < 0 {
                self.fail_at("question-variants", id);
                return ir::IR_NONE;
            }
            let mut start = self.t.oper_pool.len() as u32;
            let mut n: u32 = 0;
            if self.has_payload(evd) && self.has_payload(rev) {
                let epl0 = self.place_project(
                    vpl,
                    ir::Projection { kind: ir::PJ_DOWNCAST, data: err_ord as u32, sub: evd.node, ty: vty },
                );
                let ety = self.proj_payload_ty(vty, err_ord, 0);
                let epl = self.place_project(
                    epl0,
                    ir::Projection { kind: ir::PJ_FIELD, data: 0, sub: NODE_NONE, ty: ety },
                );
                let mut eop = self.copy_op(epl);
                let conv = self.f.res(id);
                if conv.node != NODE_NONE {
                    let cty = self.proj_payload_ty(rt, rerr, 0);
                    let cstart = self.t.oper_pool.len() as u32;
                    self.t.oper_pool.push(eop);
                    eop = self.emit_call(conv, ir::IR_NONE, cstart, 1, 0, 0, TYPE_NONE, TYPE_NONE, cty, sp);
                    if eop == ir::IR_NONE {
                        return ir::IR_NONE;
                    }
                }
                start = self.t.oper_pool.len() as u32;
                self.t.oper_pool.push(eop);
                n = 1;
            }
            let rpl = self.place_of_local(0);
            self.assign(
                rpl,
                ir::Rvalue { kind: ir::RV_AGGREGATE, a: start, b: n, c: ir::AGG_VARIANT, target: rt, item: rev },
                sp,
            );
        }
        self.emit_defers_mode(0, 2);
        self.lower_ensures(sp);
        self.emit_deads_down_to(0);
        self.seal(ir::term0(ir::TM_RETURN, sp), ok_b);
        let ppl = self.place_project(
            vpl,
            ir::Projection {
                kind: ir::PJ_DOWNCAST,
                data: ok_ord as u32,
                sub: vd.node,
                ty: self.t.places.at(vpl as usize).ty,
            },
        );
        let fpl = self.place_project(ppl, ir::Projection { kind: ir::PJ_FIELD, data: 0, sub: NODE_NONE, ty: ty });
        return self.rv_out(dest, self.rv_use(self.copy_op(fpl), ty), sp);
    }

    const fn has_payload(self: &Self, vd: DefId) bool {
        return self.p().module_ast_const(vd.module).at_const(vd.node).as_data.variant.payload.len != 0;
    }

    pub(module) fn carrier_variant(self: &Self, t: TypeId, n1: str, n2: str, ord: &mut i64) DefId {
        return self.variant_named(self.nominal_of(t), n1, n2, ord);
    }

    pub(module) const fn nominal_of(self: &Self, t: TypeId) DefId {
        let y = *self.f.ty(t);
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.f.instance(y.as_data.inst);
            return DefId { module: it.module, node: it.decl };
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return DefId { module: y.module, node: y.as_data.decl };
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    pub(module) fn variant_named(self: &Self, e: DefId, n1: str, n2: str, ord: &mut i64) DefId {
        *ord = -1;
        if e.node == NODE_NONE {
            return e;
        }
        let a = self.p().module_ast_const(e.module);
        if a.at_const(e.node).kind != NodeKind::NODE_ENUM {
            return DefId { module: 0, node: NODE_NONE };
        }
        let src = self.p().source_of(e.module as usize);
        let ms = a.ext(e.node).aggregate.members;
        for j in 0..ms.len {
            let vn = a.list(ms)[j as usize];
            let nsp = a.at_const(a.at_const(vn).as_data.variant.name).as_data.name.text;
            let nm = src.slice(nsp.start as usize, nsp.end as usize);
            if nm == n1 || nm == n2 {
                *ord = j;
                return DefId { module: e.module, node: vn };
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    fn lower_binary(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        let mut spine = self.avget();
        let mut n = id;
        let mut up = dest;
        loop {
            let rpl = self.lower_binary_setup(n, up);
            spine.push(n);
            spine.push(rpl);
            spine.push(up);
            let l = self.f.node(n).as_data.binary.left;
            up = ir::IR_NONE;
            if rpl != ir::IR_NONE && self.short_circuit(l) && self.plain_value(l) && self.nty(l) == self.nty(n) {
                up = rpl;
            }
            n = l;
            if self.f.node(n).kind != NodeKind::NODE_BINARY {
                break;
            }
        }
        let mut op = self.lower_expr(n);
        let mut i = spine.len();
        while i > 0 && op != ir::IR_NONE {
            i -= 3;
            let b = spine[i];
            op = self.lower_binary_rest(b, spine[i + 1], op, spine[i + 2]);
            if b != id && op != ir::IR_NONE && op != WROTE {
                op = self.apply_adjust(b, op, self.f.node(b).span);
            }
        }
        self.avput(spine);
        return op;
    }

    const fn short_circuit(self: &Self, id: NodeId) bool {
        let n = self.f.node(id);
        return n.kind == NodeKind::NODE_BINARY && (n.as_binary().op == tt::TokenType::AmpersandAmpersand || n.as_binary().op == tt::TokenType::PipePipe || n.as_binary().op == tt::TokenType::Implies);
    }

    fn lower_binary_setup(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::PlaceId {
        if !self.short_circuit(id) {
            return ir::IR_NONE;
        }
        return self.out_place(dest, self.nty(id), self.f.node(id).span);
    }

    fn lower_binary_rest(self: &mut Self, id: NodeId, rpl: ir::PlaceId, lop: ir::OperandId, dest: ir::PlaceId) ir::OperandId {
        let d = self.f.node(id).as_binary();
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        if d.op == tt::TokenType::AmpersandAmpersand || d.op == tt::TokenType::PipePipe || d.op == tt::TokenType::Implies {
            let imp = d.op == tt::TokenType::Implies;
            if lop != WROTE {
                let rv = if imp {
                    ir::rv(ir::RV_UNARY, lop, tt::TokenType::Bang as u32, 0, ty)
                } else {
                    self.rv_use(lop, ty)
                };
                self.assign(rpl, rv, sp);
            } else if imp {
                let cur = self.copy_op(rpl);
                self.assign(rpl, ir::rv(ir::RV_UNARY, cur, tt::TokenType::Bang as u32, 0, ty), sp);
            }
            let rhs_b = self.open_block();
            let join = self.open_block();
            let cop = self.copy_op(rpl);
            if d.op == tt::TokenType::AmpersandAmpersand {
                self.branch_bool(cop, rhs_b, join, sp);
            } else {
                let mut tm = ir::term0(ir::TM_SWITCH, sp);
                tm.a = cop;
                tm.sw_start = self.t.switch_pool.len() as u32;
                self.t.switch_pool.push(0u64 << 32 | rhs_b as u64);
                tm.sw_len = 1;
                tm.t0 = join;
                self.seal(tm, rhs_b);
            }
            let rop = self.lower_expr(d.right);
            if rop == ir::IR_NONE {
                return ir::IR_NONE;
            }
            let rv2 = self.rv_use(rop, ty);
            self.assign(rpl, rv2, sp);
            self.seal(ir::goto_term(join, sp), join);
            return self.out_op(dest, rpl);
        }
        switch self.f.op_method(id) {
            Some(m) => {
                let eq = d.op == tt::TokenType::EqualEqual || d.op == tt::TokenType::BangEqual;
                let ord = d.op == tt::TokenType::LessThan || d.op == tt::TokenType::LessThanEqual || d.op == tt::TokenType::GreaterThan || d.op == tt::TokenType::GreaterThanEqual;
                if !eq && !ord {
                    return self.lower_op_call_from(
                        id,
                        (m >> 32) as ModuleId,
                        (m & 0xFFFFFFFFu64) as NodeId,
                        lop,
                        d.right,
                        ty,
                        false,
                        dest,
                    );
                }
                self.own_operand(lop, d.left);
                let it = Ast::builtin(BuiltinType::BT_I32);
                let r = self.lower_op_call_from(
                    id,
                    (m >> 32) as ModuleId,
                    (m & 0xFFFFFFFFu64) as NodeId,
                    lop,
                    d.right,
                    pick(eq, ty, it),
                    true,
                    pick(d.op == tt::TokenType::EqualEqual, dest, ir::IR_NONE),
                );
                if r == ir::IR_NONE || d.op == tt::TokenType::EqualEqual {
                    return r;
                }
                if eq {
                    return self.rv_out(dest, ir::rv(ir::RV_UNARY, r, tt::TokenType::Bang as u32, 0, ty), sp);
                }
                let zero = self.kop(ir::CK_INT, it, 0, sp);
                return self.rv_out(dest, ir::rv(ir::RV_BINARY, r, zero, d.op as u8, ty), sp);
            },
            None => {},
        }
        let rop = self.lower_expr(d.right);
        if rop == ir::IR_NONE {
            return ir::IR_NONE;
        }
        self.own_operand(lop, d.left);
        self.own_operand(rop, d.right);
        let mut rv = ir::rv(ir::RV_BINARY, lop, rop, d.op as u8, ty);
        if self.param_cmp(d.left, d.op) {
            rv.item = DefId { module: self.module, node: id };
        }
        return self.rv_out(dest, rv, sp);
    }

    fn param_cmp(self: &Self, left: NodeId, op: tt::TokenType) bool {
        let cmp = op == tt::TokenType::EqualEqual || op == tt::TokenType::BangEqual || op == tt::TokenType::LessThan || op == tt::TokenType::LessThanEqual || op == tt::TokenType::GreaterThan || op == tt::TokenType::GreaterThanEqual;
        let raw = self.f.node_type(left);
        if !cmp || raw == TYPE_NONE || raw == TYPE_ERROR {
            return false;
        }
        let rk = self.p().module_ast_const(self.module).type_at(raw).kind;
        return rk == TypeKind::TYPE_GENERIC || rk == TypeKind::TYPE_ASSOC;
    }

    pub(module) fn lower_op_call_from(
        self: &mut Self,
        id: NodeId,
        m: ModuleId,
        decl: NodeId,
        lop: ir::OperandId,
        rhs: NodeId,
        ty: TypeId,
        reads: bool,
        dest: ir::PlaceId,
    ) ir::OperandId {
        let sp = self.f.node(id).span;
        if self.is_intrinsic_fn(DefId { module: m, node: decl }) {
            let mut argv = self.avget();
            argv.push(lop);
            let rop = if rhs != NODE_NONE {
                self.lower_expr(rhs)
            } else {
                lop
            };
            if rop == ir::IR_NONE {
                return ir::IR_NONE;
            }
            if rhs != NODE_NONE {
                argv.push(rop);
            }
            let r = self.lower_intrinsic(DefId { module: m, node: decl }, &mut argv, ty, sp);
            self.avput(argv);
            return r;
        }
        let recv = self.op_recv(DefId { module: m, node: decl }, lop, sp);
        let mut rop = ir::IR_NONE;
        if rhs != NODE_NONE {
            rop = self.lower_expr(rhs);
            if rop == ir::IR_NONE {
                return ir::IR_NONE;
            }
            if reads {
                self.own_operand(rop, rhs);
            }
        }
        return self.lower_op_call_ops(id, m, decl, recv, rop, ty, dest);
    }

    pub(module) fn op_recv(self: &mut Self, md: DefId, lop: ir::OperandId, sp: tok::Span) ir::OperandId {
        if self.t.operands.at(lop as usize).kind == ir::OP_CONST && self.param_is_ref(md, 0) {
            return self.copy_op(self.spill(lop, sp));
        }
        return lop;
    }

    pub(module) fn lower_op_call_ops(
        self: &mut Self,
        id: NodeId,
        m: ModuleId,
        decl: NodeId,
        lop: ir::OperandId,
        rop_in: ir::OperandId,
        ty: TypeId,
        dest: ir::PlaceId,
    ) ir::OperandId {
        let sp = self.f.node(id).span;
        let mut argv = self.avget();
        argv.push(lop);
        if rop_in != ir::IR_NONE {
            let mut rop = rop_in;
            let ro = *self.t.operands.at(rop as usize);
            let by_val = ro.ty == TYPE_NONE || self.f.ty(ro.ty).kind != TypeKind::TYPE_REFERENCE;
            if by_val && self.param_is_ref(DefId { module: m, node: decl }, 1) {
                let pl = if ro.kind == ir::OP_CONST {
                    self.spill(rop, sp)
                } else {
                    ro.data
                };
                let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
                let rty = sa.intern_type(
                    Ty { kind: TYPE_REFERENCE, as_data: TyAs { elem: self.t.places.at(pl as usize).ty } },
                );
                rop = self.copy_op(self.rv_temp(ir::rv(ir::RV_REF, pl, 0, 0, rty), sp));
            }
            argv.push(rop);
        }
        let start = self.pool_ops(&argv);
        let n = argv.len() as u32;
        self.avput(argv);
        let bc = self.proj_subst_ty(self.f.bound_call(id));
        let ts = self.body.targ_pool.len() as u32;
        let tn = self.copy_targs(id);
        let rpl = self.emit_call_to(
            DefId { module: m, node: decl },
            ir::IR_NONE,
            start,
            n,
            ts,
            tn,
            bc,
            TYPE_NONE,
            ty,
            sp,
            dest,
        );
        if self.f.node(id).kind != NodeKind::NODE_ASSIGNMENT {
            self.maybe_cancel_check(id, DefId { module: m, node: decl }, false, 0, rpl, ty, sp);
        } else if !self.chk_has(id) || !self.chk_place_clean(self.f.node(id).as_data.binary.left) {
            self.poison_check_at(DefId { module: m, node: decl }, false, 0, rpl, ty, sp);
        }
        return self.out_op(dest, rpl);
    }

    const fn param_is_ref(self: &Self, f: DefId, i: u32) bool {
        let fa = self.p().module_ast_const(f.module);
        let fnn = fa.at_const(f.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || i >= fa.ext(f.node).function.params.len {
            return false;
        }
        let pn = fa.at_const(fa.list(fa.ext(f.node).function.params)[i as usize]);
        if pn.kind != NodeKind::NODE_PARAMETER || pn.as_data.parameter.ty == NODE_NONE {
            return false;
        }
        return fa.at_const(pn.as_data.parameter.ty).kind == NodeKind::NODE_REFERENCE_TYPE;
    }

    pub(module) fn copy_targs(self: &mut Self, node: NodeId) u32 {
        return switch self.f.type_args_opt(node) {
            Some(mu) => {
                for i in 0..mu.n {
                    if mu.args[i as usize] == TYPE_ERROR {
                        self.fail_at(ERR_TYPE_SLUG, node);
                    }
                    let ta = self.proj_subst_ty(mu.args[i as usize]);
                    self.body.targ_pool.push(ta);
                }
                mu.n
            },
            None => 0,
        };
    }

    pub(module) fn emit_call(
        self: &mut Self,
        callee: DefId,
        callee_op: ir::OperandId,
        start: u32,
        n: u32,
        targs_start: u32,
        targs_len: u32,
        iface: TypeId,
        recv: TypeId,
        ty: TypeId,
        sp: tok::Span,
    ) ir::OperandId {
        return self.copy_op(
            self.emit_call_to(callee, callee_op, start, n, targs_start, targs_len, iface, recv, ty, sp, ir::IR_NONE),
        );
    }

    pub(module) fn emit_call_to(
        self: &mut Self,
        callee: DefId,
        callee_op: ir::OperandId,
        start: u32,
        n: u32,
        targs_start: u32,
        targs_len: u32,
        iface: TypeId,
        recv: TypeId,
        ty: TypeId,
        sp: tok::Span,
        dest: ir::PlaceId,
    ) ir::PlaceId {
        let mut d = dest;
        if d != ir::IR_NONE && self.t.locals.at(self.t.places.at(d as usize).base as usize).storage == ir::LS_RET {
            d = ir::IR_NONE;
        }
        let dst = self.out_place(d, ty, sp);
        let dstart = self.t.dest_pool.len() as u32;
        self.t.dest_pool.push(dst);
        let mut tm = ir::term0(ir::TM_CALL, sp);
        tm.callee = callee;
        tm.a = callee_op;
        tm.args_start = start;
        tm.args_len = n;
        tm.dests_start = dstart;
        tm.dests_len = 1;
        tm.targs_start = targs_start;
        tm.targs_len = targs_len;
        tm.iface = iface;
        tm.recv = recv;
        tm.intr = self.call_intr(callee, start, n);
        let cont = self.open_block();
        tm.t0 = cont;
        self.seal(tm, cont);
        if ty != TYPE_NONE && self.f.ty(ty).kind == TypeKind::TYPE_NEVER {
            let dead = self.open_block();
            self.seal(ir::term0(ir::TM_UNREACHABLE, sp), dead);
        }
        return dst;
    }

    const fn call_intr(self: &Self, callee: DefId, start: u32, n: u32) u8 {
        if callee.node == NODE_NONE {
            return ir::CI_NONE;
        }
        let a = self.p().module_ast_const(callee.module);
        let nd = a.at_const(callee.node);
        if nd.kind != NodeKind::NODE_FUNCTION || !a.ext(callee.node).function.is_extern() {
            return ir::CI_NONE;
        }
        let nsp = switch a.attr_ref(callee.node, AttrKind::ATTR_IMPORT) {
            Some(at) => at.str_span,
            None => a.at_const(a.ext_name(callee.node)).as_data.name.text,
        };
        let src = self.p().source_of(callee.module as usize);
        let k = ir::ci_of_name(src.slice(nsp.start as usize, nsp.end as usize));
        if k == ir::CI_NONE || ir::ci_arity(k) != n {
            return ir::CI_NONE;
        }
        if k != ir::CI_FENCE {
            let op = *self.t.operands.at(self.t.oper_pool[start as usize] as usize);
            let pk = self.f.ty(op.ty).kind;
            if pk != TypeKind::TYPE_POINTER && pk != TypeKind::TYPE_REFERENCE {
                return ir::CI_NONE;
            }
        }
        return k;
    }

    // Lower an AST call expression `id` into Core IR, dispatching compile-time metadata/custom-attr queries,
    // tuple/variant constructors, constant folds, built-in intrinsics (`type_info`, `type_id`, `dyn_cast`,
    // `zeroed`, `dangling`, `assert`, `free`), receiver auto-deref/pinning, and direct or indirect `TM_CALL`.
    fn lower_call(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        // Phase 1: lower meta/custom-attr queries, tuple/variant constructors, literal pointers, and CTFE-folded calls.
        let d = self.f.node(id).as_data.call;
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        let ck = self.f.node(d.callee).kind;
        if ck == NodeKind::NODE_MEMBER {
            let op9 = self.lower_meta_call(id, ty, sp);
            if op9 != ir::IR_NONE {
                return op9;
            }
        }
        {
            let op_ca = self.lower_custom_attr_call(id, ty, sp, dest);
            if op_ca != ir::IR_NONE {
                return op_ca;
            }
        }
        {
            let vd = self.path_res(d.callee);
            let vk = self.decl_kind(vd);
            let is_tuple_ctor = vk == NodeKind::NODE_STRUCT && self.p().module_ast_const(vd.module).ext_agg(vd.node).is_tuple;
            if vd.node != NODE_NONE && (vk == NodeKind::NODE_VARIANT || is_tuple_ctor) {
                let mut argv = self.avget();
                for i in 0..d.args.len {
                    let op = self.lower_expr(self.f.list(d.args)[i as usize]);
                    if op == ir::IR_NONE {
                        return ir::IR_NONE;
                    }
                    self.mark_user_move(op);
                    argv.push(op);
                }
                let agg: u8 = pick(is_tuple_ctor, ir::AGG_TUPLE, ir::AGG_VARIANT);
                let r9 = self.finish_aggregate(agg, vd, &argv, ty, sp, dest);
                self.avput(argv);
                return r9;
            }
        }
        let ci = self.f.call_info(id);
        let mut target = DefId { module: 0, node: NODE_NONE };
        switch ci {
            Some(v) => {
                if ck != NodeKind::NODE_MEMBER || self.f.node(d.callee).as_member().path || (v & 0xFFu64) != 0 {
                    target = DefId { module: ci_module(v), node: ci_decl(v) };
                }
            },
            None => {},
        }
        if target.node != NODE_NONE && ck == NodeKind::NODE_IDENTIFIER {
            let rd0 = self.f.res(d.callee);
            if rd0.module == self.module && rd0.node != NODE_NONE && self.local_of(rd0.node) != ir::IR_NONE {
                target = DefId { module: 0, node: NODE_NONE };
            }
        }
        if target.node != NODE_NONE {
            let lp = self.literal_ptr(id, ty);
            if lp != ir::IR_NONE {
                return lp;
            }
            let fo = self.fold_call(id, target, ty, sp);
            if fo != ir::IR_NONE {
                return fo;
            }
        }
        // Phase 2: lower built-in compiler intrinsics (`type_info`, `type_id`, `dyn_cast`, `zeroed`, `dangling`), asserts, and `.free()`.
        if target.node == NODE_NONE && self.is_intrinsic_callee(d.callee, "type_info") {
            let mut bt9 = TYPE_NONE;
            switch self.f.type_args_opt(id) {
                Some(mu) => {
                    if mu.n != 0 {
                        bt9 = mu.args[0];
                    }
                },
                None => {},
            }
            return self.intrinsic_value(ir::IN_TYPE_INFO, bt9, ty, sp, dest);
        }
        if target.node == NODE_NONE && self.is_reflect_intrinsic_callee(d.callee, "type_id") {
            let mut bt9 = TYPE_NONE;
            switch self.f.type_args_opt(id) {
                Some(mu) => {
                    if mu.n != 0 {
                        bt9 = self.proj_subst_ty(mu.args[0]);
                    }
                },
                None => {},
            }
            return self.intrinsic_value(ir::IN_TYPE_ID, bt9, ty, sp, dest);
        }
        if target.node == NODE_NONE && self.is_intrinsic_callee(d.callee, "dyn_cast") && d.args.len == 1 {
            let av = self.lower_expr(self.f.list(d.args)[0]);
            if av == ir::IR_NONE {
                return ir::IR_NONE;
            }
            let oy = *self.f.ty(ty);
            if oy.kind != TypeKind::TYPE_INSTANCE {
                self.fail_at("dyn-cast-type", id);
                return ir::IR_NONE;
            }
            let oit = *self.f.instance(oy.as_data.inst);
            if oit.n == 0 {
                self.fail_at("dyn-cast-type", id);
                return ir::IR_NONE;
            }
            let rt9 = oit.args[0];
            let mut sord: i64 = -1;
            let svd = self.carrier_variant(ty, "Some", "Ok", &mut sord);
            let mut nord: i64 = -1;
            let nvd = self.carrier_variant(ty, "None", "None", &mut nord);
            if sord < 0 || nvd.node == NODE_NONE {
                self.fail_at("dyn-cast-carrier", id);
                return ir::IR_NONE;
            }
            let bt9 = Ast::builtin(BuiltinType::BT_BOOL);
            let fl = self.temp(bt9, sp);
            let mut argv = self.avget();
            argv.push(av);
            let fstart = self.pool_ops(&argv);
            self.avput(argv);
            self.assign(self.place_of_local(fl), ir::rv(ir::RV_INTRINSIC, fstart, 1, ir::IN_DYN_TID, rt9), sp);
            let rpl = self.out_place(dest, ty, sp);
            let some_b = self.open_block();
            let none_b = self.open_block();
            let join = self.open_block();
            let flc = self.copy_op(self.place_of_local(fl));
            self.branch_bool(flc, some_b, none_b, sp);
            let mut argd = self.avget();
            argd.push(av);
            let dstart = self.pool_ops(&argd);
            self.avput(argd);
            let dv = self.temp(rt9, sp);
            self.assign(self.place_of_local(dv), ir::rv(ir::RV_INTRINSIC, dstart, 1, ir::IN_DYN_DATA, rt9), sp);
            let mut sargs = self.avget();
            sargs.push(self.copy_op(self.place_of_local(dv)));
            let _ = self.finish_aggregate(ir::AGG_VARIANT, svd, &sargs, ty, sp, rpl);
            self.avput(sargs);
            self.seal(ir::goto_term(join, sp), none_b);
            let nargs = self.avget();
            let _ = self.finish_aggregate(ir::AGG_VARIANT, nvd, &nargs, ty, sp, rpl);
            self.avput(nargs);
            self.seal(ir::goto_term(join, sp), join);
            return self.out_op(dest, rpl);
        }
        if target.node == NODE_NONE && self.is_intrinsic_callee(d.callee, "zeroed") {
            return self.intrinsic_value(ir::IN_ZEROED, 0, ty, sp, dest);
        }
        if target.node == NODE_NONE && self.is_intrinsic_callee(d.callee, "dangling") {
            let mut bt9 = TYPE_NONE;
            switch self.f.type_args_opt(id) {
                Some(mu) => {
                    if mu.n != 0 {
                        bt9 = mu.args[0];
                    }
                },
                None => {},
            }
            return self.intrinsic_value(ir::IN_DANGLING, bt9, ty, sp, dest);
        }
        if d.args.len >= 1 {
            let mut adef = target;
            if adef.node == NODE_NONE && self.f.node(d.callee).kind == NodeKind::NODE_IDENTIFIER {
                adef = self.f.res(d.callee);
            }
            if adef.node != NODE_NONE {
                let ak = self.assert_kind(adef);
                if ak != 0 {
                    return self.lower_assert(id, ak, ty, sp, dest);
                }
            }
        }
        if target.node == NODE_NONE && self.f.a().is_free_call(id, self.src) {
            let obj = self.f.node(d.callee).as_data.member.object;
            let opl = self.lower_place(obj);
            if opl == ir::IR_NONE {
                return ir::IR_NONE;
            }
            self.tp(ir::TP_CALL, 1, id);
            let mut tm = ir::term0(ir::TM_DROP, sp);
            tm.a = opl;
            let cont = self.open_block();
            tm.t0 = cont;
            self.seal(tm, cont);
            return self.unit_op(ty, sp);
        }
        // Phase 3: lower method receiver (with auto-deref and double-ref peeling) or indirect callee expression and arguments.
        let mut argv = self.avget();
        let mut callee_op = ir::IR_NONE;
        if ck == NodeKind::NODE_MEMBER && !self.f.node(d.callee).as_member().path && target.node != NODE_NONE {
            let recv = self.f.node(d.callee).as_data.member.object;
            let du9 = self.f.derefs(self.f.node(d.callee).as_data.member.member);
            let mut rop = ir::IR_NONE;
            if du9 != null && unsafe (*du9).n > 0 {
                let mut base9 = self.lower_place(recv);
                if base9 == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                base9 = self.apply_place_derefs(base9, du9, recv, sp);
                if base9 == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                rop = self.copy_op(base9);
            } else {
                rop = self.lower_expr(recv);
            }
            if rop == ir::IR_NONE {
                return ir::IR_NONE;
            }
            if du9 == null || unsafe (*du9).n == 0 {
                let _ = self.own_temp(rop, recv);
            }
            let fa1 = self.p().module_ast_const(target.module);
            let tf1 = fa1.at_const(target.node);
            if tf1.kind == NodeKind::NODE_FUNCTION && fa1.ext(target.node).function.params.len >= 1 {
                let p1 = fa1.list(fa1.ext(target.node).function.params)[0];
                let pt1 = fa1.at_const(p1).as_data.parameter.ty;
                let mut ptk1 = NodeKind::NODE_NONE_KIND;
                if pt1 != NODE_NONE {
                    ptk1 = fa1.at_const(pt1).kind;
                }
                if ptk1 != NodeKind::NODE_POINTER_TYPE && ptk1 != NodeKind::NODE_REFERENCE_TYPE && self.f.derefs(
                    self.f.node(d.callee).as_data.member.member,
                ) == null {
                    self.mark_user_move(rop);
                }
                if ptk1 == NodeKind::NODE_REFERENCE_TYPE && self.t.operands.at(rop as usize).kind == ir::OP_CONST {
                    rop = self.copy_op(self.spill(rop, sp));
                }
                if ptk1 != NodeKind::NODE_POINTER_TYPE && (du9 == null || unsafe (*du9).n == 0) {
                    for _ in 0..8 {
                        let ry = *self.f.ty(self.t.operands.at(rop as usize).ty);
                        if ry.kind != TypeKind::TYPE_REFERENCE || self.f.ty(ry.as_data.elem).kind != TypeKind::TYPE_REFERENCE {
                            break;
                        }
                        let ro = *self.t.operands.at(rop as usize);
                        let rpl = if ro.kind == ir::OP_COPY || ro.kind == ir::OP_MOVE {
                            ro.data
                        } else {
                            self.spill(rop, sp)
                        };
                        rop = self.copy_op(
                            self.place_project(
                                rpl,
                                ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: ry.as_data.elem },
                            ),
                        );
                    }
                }
            }
            rop = self.pin_read(rop, recv, d.args, 0, target, 0);
            argv.push(rop);
        } else if target.node == NODE_NONE {
            callee_op = self.lower_expr(d.callee);
            if callee_op == ir::IR_NONE {
                return ir::IR_NONE;
            }
            for _ in 0..8 {
                let cy = *self.f.ty(self.t.operands.at(callee_op as usize).ty);
                if cy.kind != TypeKind::TYPE_REFERENCE || !self.ref_callable(cy.as_data.elem) {
                    break;
                }
                let pl = self.spill(callee_op, sp);
                callee_op = self.copy_op(
                    self.place_project(pl, ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: cy.as_data.elem }),
                );
            }
        } else {}
        self.tp(ir::TP_CALL_MARK, 0, id);
        let mut lst = false;
        if target.node != NODE_NONE && self.is_intrinsic_fn(target) {
            let ik = self.intrinsic_code(target);
            lst = ik >> 8 == ir::SI_SIMD && ir::simd_op(ik as u8).rule == ir::SR_INDEX;
        }
        for i in 0..d.args.len {
            let a = self.f.list(d.args)[i as usize];
            if lst && i + 1 == d.args.len {
                self.list_node = a;
                continue;
            }
            let mut op = self.lower_slot(a, self.param_is_ptr(target, callee_op, argv.len() as u32), sp);
            if op == ir::IR_NONE {
                return ir::IR_NONE;
            }
            self.mark_user_move(op);
            op = self.pin_read(op, a, d.args, i + 1, target, argv.len());
            argv.push(op);
        }
        self.tp(ir::TP_CALL, 0, id);
        // Phase 4: collect generic type arguments, lower `@intrinsic` callees, resolve interface/receiver impl type, and emit `TM_CALL`.
        let ts = self.body.targ_pool.len() as u32;
        let mut tn = self.copy_targs(id);
        if tn == 0 {
            tn = self.copy_targs(d.callee);
            if tn == 0 && self.f.node(d.callee).kind == NodeKind::NODE_MEMBER && self.f.node(d.callee).as_member().path && (target.node == NODE_NONE || self.p().module_ast_const(
                target.module,
            ).extend_arity(target.node) != 0) {
                let ob9 = self.f.node(d.callee).as_data.member.object;
                tn = self.copy_targs(ob9);
                if tn == 0 {
                    let mut rq9 = ob9;
                    if self.f.node(rq9).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
                        rq9 = self.f.node(rq9).as_data.specialization.expression;
                    }
                    let od9 = self.f.res(rq9);
                    let mut is_ty9 = false;
                    if od9.node != NODE_NONE {
                        let ok9 = self.decl_kind(od9);
                        is_ty9 = ok9 == NodeKind::NODE_STRUCT || ok9 == NodeKind::NODE_ENUM || ok9 == NodeKind::NODE_TYPE_ALIAS;
                    }
                    let oty9 = self.nty(ob9);
                    let mut it9 = TyInstance {};
                    if is_ty9 && oty9 != TYPE_NONE && self.f.targs_of(oty9, &mut it9) {
                        for k9 in 0..it9.n {
                            self.body.targ_pool.push(it9.args[k9 as usize]);
                        }
                        tn = it9.n;
                    }
                }
            }
        }
        if target.node != NODE_NONE && self.is_intrinsic_fn(target) {
            let ic = self.intrinsic_code(target);
            if (ic == (ir::SI_HINT << 8 | ir::IN_TYPE_ID as u32) || ic == (ir::SI_HINT << 8 | ir::IN_SIMD_NATIVE_LANES as u32)) && self.body.targ_pool.len() > ts as usize {
                let tt = self.body.targ_pool[ts as usize];
                self.body.targ_pool.truncate(ts as usize);
                self.avput(argv);
                return self.copy_op(self.rv_temp(ir::rv(ir::RV_INTRINSIC, ir::IR_NONE, tt, (ic & 0xFF) as u8, ty), sp));
            }
            self.body.targ_pool.truncate(ts as usize);
            let r = self.lower_intrinsic(target, &mut argv, ty, sp);
            self.avput(argv);
            return r;
        }
        let start = self.pool_ops(&argv);
        let n = argv.len() as u32;
        self.avput(argv);
        let bc = self.proj_subst_ty(self.f.bound_call(id));
        let mut impl9 = TYPE_NONE;
        let mut pm9 = NODE_NONE;
        if ck == NodeKind::NODE_GENERIC_SPECIALIZATION {
            let in9 = self.f.node(d.callee).as_data.specialization.expression;
            if self.f.node(in9).kind == NodeKind::NODE_MEMBER && self.f.node(in9).as_member().path {
                pm9 = in9;
                let q9 = self.nty(self.f.node(in9).as_data.member.object);
                if q9 != TYPE_NONE && (self.f.ty(q9).kind == TypeKind::TYPE_INSTANCE || self.f.ty(q9).is_vec()) {
                    impl9 = q9;
                }
            }
        } else if ck == NodeKind::NODE_MEMBER && self.f.node(d.callee).as_member().path {
            pm9 = d.callee;
            let fa9 = self.p().module_ast_const(target.module);
            if target.node != NODE_NONE && (fa9.extend_arity(target.node) > 0 && !self.p().self_first(target) || self.decl_kind(
                target,
            ) == NodeKind::NODE_FUNCTION && fa9.ext(target.node).function.generics.len != 0) {
                let q9 = self.nty(self.f.node(d.callee).as_data.member.object);
                if q9 != TYPE_NONE && (self.f.ty(q9).kind == TypeKind::TYPE_INSTANCE || self.f.ty(q9).is_vec()) {
                    impl9 = q9;
                }
            }
        }
        if impl9 == TYPE_NONE && pm9 != NODE_NONE && target.node != NODE_NONE && iface_of_member(
            self.p().module_ast_const(target.module),
            target.node,
        ) != NODE_NONE {
            let od9 = self.f.res(self.f.node(pm9).as_data.member.object);
            if od9.node != NODE_NONE && (self.decl_kind(od9) == NodeKind::NODE_GENERIC_PARAM || self.decl_kind(od9) == NodeKind::NODE_INTERFACE) {
                let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
                impl9 = sa.intern_type(Ty { kind: TYPE_GENERIC, module: od9.module, as_data: TyAs { decl: od9.node } });
            } else {
                impl9 = self.nty(self.f.node(pm9).as_data.member.object);
            }
        }
        let rpl = self.emit_call_to(target, callee_op, start, n, ts, tn, bc, impl9, ty, sp, dest);
        self.maybe_cancel_check(id, target, callee_op != ir::IR_NONE, n, rpl, ty, sp);
        return self.out_op(dest, rpl);
    }

    pub(module) fn chk_enabled(self: &mut Self) bool {
        if self.chk_on == 0 {
            self.chk_on = 1;
            let pk = self.p();
            let ow = self.body.owner;
            if pk.cancel_state == 1 && ow.node != NODE_NONE {
                let probe = pk.sugar_item(loader::SugarItem::SI_CANCEL_PROBE);
                let lbegin = pk.sugar_item(loader::SugarItem::SI_CANCEL_LBEGIN);
                let lend = pk.sugar_item(loader::SugarItem::SI_CANCEL_LEND);
                if probe.node != NODE_NONE && lbegin.node != NODE_NONE && lend.node != NODE_NONE {
                    let osp = pk.module_ast_const(ow.module).at_const(ow.node).span;
                    let opth = pk.modules.at(ow.module as usize).path.as_str();
                    if pk.co_on(ow.module, osp) && opth != "std::parallel::runtime" && opth != "__std::parallel::runtime" {
                        self.chk_on = 2;
                        let rt = pk.find("std::parallel::runtime");
                        if rt >= 0 {
                            let caw = pk.glob_lookup(rt as ModuleId, "cancel_after_wait", false);
                            self.chk_caw_m = caw.mid;
                            self.chk_caw_n = caw.node;
                        }
                    }
                }
            }
        }
        return self.chk_on == 2;
    }

    pub(module) fn maybe_cancel_check(
        self: &mut Self,
        id: NodeId,
        target: DefId,
        is_fn_value: bool,
        nargs: u32,
        res: ir::PlaceId,
        ty: TypeId,
        sp: tok::Span,
    ) {
        if !self.chk_has(id) {
            self.poison_check_at(target, is_fn_value, nargs, res, ty, sp);
            return;
        }
        self.cancel_check_at(target, is_fn_value, nargs, res, ty, sp);
    }

    fn chk_callee(self: &mut Self, target: DefId, is_fn_value: bool, nargs: u32, ret_ty: TypeId) bool {
        if self.in_defer != 0 {
            return false;
        }
        if !self.chk_enabled() {
            return false;
        }
        let pk = self.p();
        if is_fn_value {
            if !pk.cancel_fnv {
                return false;
            }
            if nargs >= 31 {
                return true;
            }
            let ar = nargs as u64;
            if ret_ty == Ast::builtin(BuiltinType::BT_VOID) {
                return (pk.cancel_fnv_mask & 1u64 << ar) != 0;
            }
            if ret_ty != TYPE_NONE && ret_ty != TYPE_ERROR {
                let rk = self.f.ty(ret_ty).kind;
                if rk != TypeKind::TYPE_GENERIC && rk != TypeKind::TYPE_ASSOC && rk != TypeKind::TYPE_FIELD_PROJECTION {
                    return (pk.cancel_fnv_mask & 1u64 << 32 + ar) != 0;
                }
            }
            return (pk.cancel_fnv_mask & (1u64 << ar | 1u64 << 32 + ar)) != 0;
        }
        if target.node == NODE_NONE {
            return false;
        }
        let ta = pk.module_ast_const(target.module);
        if ta.at_const(target.node).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        if !pk.cancel_on(target.module, ta.at_const(target.node).span) {
            return false;
        }
        return target.node != self.chk_caw_n || target.module != self.chk_caw_m;
    }

    fn poisoned(self: &Self, res: ir::PlaceId) bool {
        if res == ir::IR_NONE {
            return false;
        }
        let ty = self.t.places.at(res as usize).ty;
        if ty == TYPE_NONE {
            return false;
        }
        let k = self.f.ty(ty).kind;
        return k != TypeKind::TYPE_BUILTIN && k != TypeKind::TYPE_POINTER && k != TypeKind::TYPE_REFERENCE;
    }

    fn poison_take(self: &mut Self, res: ir::PlaceId, sp: tok::Span) {
        let ty = self.t.places.at(res as usize).ty;
        let t = self.temp(ty, sp);
        let op = self.copy_op(res);
        let pl = self.place_of_local(t);
        let rv = self.rv_use(op, ty);
        self.assign(pl, rv, sp);
        self.chk_poison.push(t);
    }

    pub(module) fn poison_check_at(
        self: &mut Self,
        target: DefId,
        is_fn_value: bool,
        nargs: u32,
        res: ir::PlaceId,
        ty: TypeId,
        sp: tok::Span,
    ) {
        if !self.chk_callee(target, is_fn_value, nargs, ty) {
            return;
        }
        let pk = self.p();
        let probe = pk.sugar_item(loader::SugarItem::SI_CANCEL_PROBE);
        let it = Ast::builtin(BuiltinType::BT_I32);
        let c0 = self.t.oper_pool.len() as u32;
        let cond = self.emit_call(probe, ir::IR_NONE, c0, 0, 0, 0, TYPE_NONE, TYPE_NONE, it, sp);
        let poison = self.poisoned(res);
        let poison_b = if poison {
            self.open_block()
        } else {
            ir::IR_NONE
        };
        let mut rl = ir::IR_NONE;
        if res != ir::IR_NONE {
            rl = self.t.places.at(res as usize).base;
        }
        let mark = self.scope_locals.len();
        for l in self.chk_lbase..self.t.locals.len() as u32 {
            let mut ld = *self.t.locals.at(l as usize);
            if l == rl || ld.storage != ir::LS_TEMP || !self.unregistered(&ld) || ld.ty == TYPE_NONE || self.chk_poison.contains(
                &l,
            ) {
                continue;
            }
            let k = self.f.ty(ld.ty).kind;
            if k == TypeKind::TYPE_BUILTIN || k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE {
                continue;
            }
            ld.decl = self.body.owner.node;
            self.t.locals.set(l as usize, ld);
            self.scope_locals.push(l);
        }
        let trivial_poison = self.defers.len() == 0 && !self.active_cancel_has_drop();
        let (exact_b, best_body, best_len) = if trivial_poison {
            (0xFFFFFFFFu32, 0xFFFFFFFFu32, 0usize)
        } else {
            self.find_cancel_ladder()
        };
        let ladder_b = if exact_b != 0xFFFFFFFFu32 {
            exact_b
        } else {
            self.open_block()
        };
        let cont_b = self.open_block();
        let mut t = ir::term0(ir::TM_SWITCH, sp);
        t.a = cond;
        t.sw_start = self.t.switch_pool.len() as u32;
        self.t.switch_pool.push(1u64 << 32 | ast::pick(poison, poison_b, ladder_b) as u64);
        t.sw_len = 1;
        t.t0 = cont_b;
        if poison {
            self.seal(t, poison_b);
            self.poison_take(res, sp);
            if exact_b != 0xFFFFFFFFu32 {
                self.seal(ir::goto_term(ladder_b, sp), cont_b);
            } else {
                self.seal(ir::goto_term(ladder_b, sp), ladder_b);
                if trivial_poison {
                    self.emit_trivial_poison_ret(cont_b, sp);
                } else {
                    self.cancel_ladder_chained(ladder_b, cont_b, best_body, best_len, sp);
                }
            }
        } else if exact_b != 0xFFFFFFFFu32 {
            self.seal(t, cont_b);
        } else {
            self.seal(t, ladder_b);
            if trivial_poison {
                self.emit_trivial_poison_ret(cont_b, sp);
            } else {
                self.cancel_ladder_chained(ladder_b, cont_b, best_body, best_len, sp);
            }
        }
        self.scope_locals.truncate(mark);
    }

    pub(module) fn cancel_check_at(
        self: &mut Self,
        target: DefId,
        is_fn_value: bool,
        nargs: u32,
        res: ir::PlaceId,
        ty: TypeId,
        sp: tok::Span,
    ) {
        if !self.chk_callee(target, is_fn_value, nargs, ty) {
            return;
        }
        let pk = self.p();
        let probe = pk.sugar_item(loader::SugarItem::SI_CANCEL_PROBE);
        let it = Ast::builtin(BuiltinType::BT_I32);
        let ut = Ast::builtin(BuiltinType::BT_VOID);
        let c0 = self.t.oper_pool.len() as u32;
        let cond = self.emit_call(probe, ir::IR_NONE, c0, 0, 0, 0, TYPE_NONE, TYPE_NONE, it, sp);
        let poison = self.poisoned(res);
        let real_b = self.open_block();
        let poison_b = if poison {
            self.open_block()
        } else {
            ir::IR_NONE
        };
        let (exact_b, best_body, best_len) = self.find_cancel_ladder();
        let ladder_b = if exact_b != 0xFFFFFFFFu32 {
            exact_b
        } else {
            self.open_block()
        };
        let cont_b = self.open_block();
        let mut t = ir::term0(ir::TM_SWITCH, sp);
        t.a = cond;
        t.sw_start = self.t.switch_pool.len() as u32;
        self.t.switch_pool.push(2u64 << 32 | real_b as u64);
        self.t.switch_pool.push(1u64 << 32 | ast::pick(poison, poison_b, ladder_b) as u64);
        t.sw_len = 2;
        t.t0 = cont_b;
        self.seal(t, real_b);
        if res != ir::IR_NONE && ty != TYPE_NONE && ty != ut {
            let rpl = res;
            let sl = self.t.add_local(self.local_decl(ty, ir::LS_INL, false, sp, NODE_NONE));
            self.stmt(
                ir::Statement { kind: ir::ST_STORAGE_LIVE, place: ir::IR_NONE, rvalue: ir::IR_NONE, a: sl, span: sp },
            );
            let op2 = self.copy_op(rpl);
            let pl = self.place_of_local(sl);
            let rv = self.rv_use(op2, ty);
            self.assign(pl, rv, sp);
            self.stmt(
                ir::Statement { kind: ir::ST_STORAGE_DEAD, place: ir::IR_NONE, rvalue: ir::IR_NONE, a: sl, span: sp },
            );
        }
        if poison {
            self.seal(ir::goto_term(ladder_b, sp), poison_b);
            self.poison_take(res, sp);
        }
        if exact_b != 0xFFFFFFFFu32 {
            self.seal(ir::goto_term(ladder_b, sp), cont_b);
        } else {
            self.seal(ir::goto_term(ladder_b, sp), ladder_b);
            self.cancel_ladder_chained(ladder_b, cont_b, best_body, best_len, sp);
        }
    }

    pub(module) fn chk_open(self: &mut Self, root: NodeId, stmt: bool) usize {
        let base = self.chk_base;
        self.chk_base = self.chk_nodes.len();
        self.chk_lbases.push(self.chk_lbase);
        if self.chk_lbases.len() == 1 {
            self.chk_lbase = self.t.locals.len() as u32;
        }
        if root == NODE_NONE || self.chk_mask != 0 || !self.chk_enabled() {
            return base;
        }
        self.chk_nodes.push(root);
        if self.chk_narrow {
            if !stmt || self.f.node(root).kind != NodeKind::NODE_CALL {
                let _ = self.chk_nodes.pop();
            }
            return base;
        }
        let mut i = self.chk_base;
        while i < self.chk_nodes.len() {
            let n = self.chk_nodes[i];
            i += 1;
            let nd = self.f.node(n);
            let k = nd.kind;
            if k == NodeKind::NODE_CALL {
                let c = nd.as_data.call.callee;
                if self.f.node(c).kind == NodeKind::NODE_MEMBER && !self.f.node(c).as_member().path {
                    self.chk_nodes.push(self.f.node(c).as_data.member.object);
                }
            } else if k == NodeKind::NODE_MEMBER {
                if !nd.as_member().path {
                    self.chk_nodes.push(nd.as_data.member.object);
                }
            } else if k == NodeKind::NODE_UNARY {
                self.chk_nodes.push(nd.as_data.unary.operand);
            } else if k == NodeKind::NODE_CAST {
                self.chk_nodes.push(nd.as_data.cast.expression);
            } else if k == NodeKind::NODE_BINARY {
                self.chk_nodes.push(nd.as_data.binary.left);
                let bo = nd.as_binary().op;
                if bo == tt::TokenType::AmpersandAmpersand || bo == tt::TokenType::PipePipe || bo == tt::TokenType::Implies {
                    self.chk_nodes.push(nd.as_data.binary.right);
                }
            } else if k == NodeKind::NODE_ASSIGNMENT {
                if self.f.op_method(n).is_none() && self.chk_place_clean(nd.as_data.binary.left) {
                    self.chk_nodes.push(nd.as_data.binary.right);
                }
            } else if k == NodeKind::NODE_MATCH {
                let md = nd.as_data.match_expr;
                self.chk_nodes.push(md.value);
                for a in 0..md.arms.len {
                    self.chk_nodes.push(self.f.node(self.f.list(md.arms)[a as usize]).as_data.match_arm.body);
                }
            } else if k == NodeKind::NODE_IF {
                let fd = nd.as_data.if_stmt;
                self.chk_nodes.push(fd.condition);
                self.chk_nodes.push(fd.then_branch);
                if fd.else_branch != NODE_NONE {
                    self.chk_nodes.push(fd.else_branch);
                }
            }
        }
        return base;
    }

    pub(module) fn chk_close(self: &mut Self, base: usize) {
        self.chk_nodes.truncate(self.chk_base);
        self.chk_base = base;
        self.chk_lbase = self.chk_lbases.pop().unwrap();
    }

    fn chk_split_let(self: &Self, left: NodeId) ir::LocalId {
        if self.f.node(left).kind != NodeKind::NODE_IDENTIFIER {
            return ir::IR_NONE;
        }
        let d = self.f.res(left);
        if d.node == NODE_NONE || d.module != self.module {
            return ir::IR_NONE;
        }
        let dn = self.p().module_ast_const(d.module).at_const(d.node);
        if dn.kind != NodeKind::NODE_LET || dn.as_data.let_stmt.value != NODE_NONE || dn.as_let().is_mutable {
            return ir::IR_NONE;
        }
        return self.local_of(d.node);
    }

    const fn chk_has(self: &Self, n: NodeId) bool {
        for i in self.chk_base..self.chk_nodes.len() {
            if self.chk_nodes[i] == n {
                return true;
            }
        }
        return false;
    }

    fn chk_place_clean(self: &Self, left: NodeId) bool {
        let mut n = left;
        loop {
            let nd = self.f.node(n);
            if nd.kind == NodeKind::NODE_IDENTIFIER {
                let d = self.f.res(n);
                if d.node == NODE_NONE || d.module != self.module {
                    return true;
                }
                let dn = self.p().module_ast_const(d.module).at_const(d.node);
                if dn.kind != NodeKind::NODE_LET || dn.as_data.let_stmt.value != NODE_NONE || !dn.as_let().is_mutable {
                    return true;
                }
                let l = self.local_of(d.node);
                if l == ir::IR_NONE {
                    return false;
                }
                let tk = self.f.ty(self.t.locals.at(l as usize).ty).kind;
                return tk == TypeKind::TYPE_BUILTIN || tk == TypeKind::TYPE_POINTER;
            }
            if nd.kind == NodeKind::NODE_MEMBER && !nd.as_member().path {
                n = nd.as_data.member.object;
            } else if nd.kind == NodeKind::NODE_UNARY && nd.as_unary().op == tt::TokenType::Star {
                n = nd.as_data.unary.operand;
            } else if nd.kind == NodeKind::NODE_INDEX {
                let ik = self.f.node(nd.as_data.index.index).kind;
                if ik != NodeKind::NODE_IDENTIFIER && ik != NodeKind::NODE_LITERAL {
                    return false;
                }
                n = nd.as_data.index.object;
            } else {
                return false;
            }
        }
    }

    fn active_cancel_has_drop(self: &Self) bool {
        for i in 0..self.scope_locals.len() {
            let l = self.scope_locals[i];
            if self.pending_lets.contains(&l) {
                continue;
            }
            let ty = self.t.locals.at(l as usize).ty;
            if ty == TYPE_NONE {
                continue;
            }
            let k = self.f.ty(ty).kind;
            if k != TypeKind::TYPE_BUILTIN && k != TypeKind::TYPE_POINTER && k != TypeKind::TYPE_REFERENCE {
                return true;
            }
        }
        return false;
    }

    // When `cancel_probe() == 1` (`(*co).unwound` is already 1) and no defers or destructible
    // locals are live, `cancel_ladder_begin()` + `cancel_ladder_end()` is a pure no-op.
    fn emit_trivial_poison_ret(self: &mut Self, next: ir::BlockId, sp: tok::Span) {
        let mut i = self.scope_locals.len();
        while i > 0 {
            i -= 1;
            let l = self.scope_locals[i];
            if self.pending_lets.contains(&l) {
                continue;
            }
            let lsp = self.t.locals.at(l as usize).span;
            self.stmt(
                ir::Statement { kind: ir::ST_STORAGE_DEAD, place: ir::IR_NONE, rvalue: ir::IR_NONE, a: l, span: lsp },
            );
        }
        let mut rt = ir::term0(ir::TM_RETURN, sp);
        rt.args_len = ir::RET_CANCEL;
        self.seal(rt, next);
    }

    fn active_cancel_locals(self: &Self) Vector<ir::LocalId> {
        let mut out = Vector::<ir::LocalId>::with_capacity(self.scope_locals.len());
        for i in 0..self.scope_locals.len() {
            let l = self.scope_locals[i];
            if !self.pending_lets.contains(&l) {
                out.push(l);
            }
        }
        return out;
    }

    pub(module) fn find_cancel_ladder(self: &Self) (ir::BlockId, ir::BlockId, usize) {
        let active = self.active_cancel_locals();
        let mut best_body: u32 = 0xFFFFFFFFu32;
        let mut best_len: usize = 0;
        for i in 0..self.cancel_ladders.len() {
            let e = self.cancel_ladders.at(i);
            if e.locals.eq(&active) && e.defers.eq(&self.defers) {
                return (e.entry_b, e.body_b, active.len());
            }
            let el = e.locals.len();
            if el <= active.len() && (best_body == 0xFFFFFFFFu32 || el > best_len) {
                let mut pref = true;
                for j in 0..el {
                    if e.locals[j] != active[j] {
                        pref = false;
                        break;
                    }
                }
                if pref {
                    best_body = e.body_b;
                    best_len = el;
                }
            }
        }
        return (0xFFFFFFFFu32, best_body, best_len);
    }

    pub(module) fn cancel_ladder_chained(
        self: &mut Self,
        entry_b: ir::BlockId,
        next: ir::BlockId,
        best_body: ir::BlockId,
        best_len: usize,
        sp: tok::Span,
    ) {
        let active = self.active_cancel_locals();
        let pk = self.p();
        let ut = Ast::builtin(BuiltinType::BT_VOID);
        let b0 = self.t.oper_pool.len() as u32;
        let _ = self.emit_call(
            pk.sugar_item(loader::SugarItem::SI_CANCEL_LBEGIN),
            ir::IR_NONE,
            b0,
            0,
            0,
            0,
            TYPE_NONE,
            TYPE_NONE,
            ut,
            sp,
        );
        self.emit_defers_mode(0, 2);
        if best_body != 0xFFFFFFFFu32 && best_len == active.len() {
            self.seal(ir::goto_term(best_body, sp), next);
            self.cancel_ladders.push(
                CancelLadder { entry_b: entry_b, body_b: best_body, locals: active, defers: self.defers.clone() },
            );
            return;
        }
        let body_b = self.open_block();
        self.seal(ir::goto_term(body_b, sp), body_b);
        let mut i = active.len();
        while i > best_len {
            i -= 1;
            let l = active[i];
            let lsp = self.t.locals.at(l as usize).span;
            self.stmt(
                ir::Statement { kind: ir::ST_STORAGE_DEAD, place: ir::IR_NONE, rvalue: ir::IR_NONE, a: l, span: lsp },
            );
        }
        if best_body != 0xFFFFFFFFu32 {
            self.seal(ir::goto_term(best_body, sp), next);
        } else if self.cancel_end_b != 0xFFFFFFFFu32 {
            self.seal(ir::goto_term(self.cancel_end_b, sp), next);
        } else {
            let end_b = self.open_block();
            self.cancel_end_b = end_b;
            self.seal(ir::goto_term(end_b, sp), end_b);
            let e0 = self.t.oper_pool.len() as u32;
            let _ = self.emit_call(
                pk.sugar_item(loader::SugarItem::SI_CANCEL_LEND),
                ir::IR_NONE,
                e0,
                0,
                0,
                0,
                TYPE_NONE,
                TYPE_NONE,
                ut,
                sp,
            );
            let mut rt = ir::term0(ir::TM_RETURN, sp);
            rt.args_len = ir::RET_CANCEL;
            self.seal(rt, next);
        }
        self.cancel_ladders.push(
            CancelLadder { entry_b: entry_b, body_b: body_b, locals: active, defers: self.defers.clone() },
        );
    }

    fn intrinsic_value(self: &mut Self, ik: u8, bv: TypeId, ty: TypeId, sp: tok::Span, dest: ir::PlaceId) ir::OperandId {
        return self.rv_out(dest, ir::rv(ir::RV_INTRINSIC, self.t.oper_pool.len() as u32, bv, ik, ty), sp);
    }

    const fn is_intrinsic_fn(self: &Self, f: DefId) bool {
        let n = self.p().module_ast_const(f.module).at_const(f.node);
        return n.kind == NodeKind::NODE_FUNCTION && self.p().module_ast_const(f.module).ext(f.node).function.is_intrinsic();
    }

    pub(module) fn op_place(self: &mut Self, op: ir::OperandId, sp: tok::Span) ir::PlaceId {
        let o = *self.t.operands.at(op as usize);
        if o.kind == ir::OP_COPY || o.kind == ir::OP_MOVE {
            return o.data;
        }
        return self.spill(op, sp);
    }

    fn lanes_op(self: &mut Self, vt: TypeId, sp: tok::Span) ir::OperandId {
        let ut = Ast::builtin(BuiltinType::BT_USIZE);
        let n = self.f.lanes(self.f.ty(vt));
        if n != 0 {
            return self.kop(ir::CK_INT, ut, n as i64, sp);
        }
        let ly = *self.f.ty(self.f.ty(vt).as_data.arr.len);
        if ly.kind == TypeKind::TYPE_GENERIC {
            return self.copy_op(
                self.place_of_local(self.item_local(DefId { module: ly.module, node: ly.as_data.decl }, ut, sp)),
            );
        }
        let a = self.intrinsic_value(ir::IN_SIZEOF, vt, ut, sp, ir::IR_NONE);
        let b = self.intrinsic_value(ir::IN_SIZEOF, self.f.ty(vt).as_data.arr.elem, ut, sp, ir::IR_NONE);
        return self.copy_op(self.rv_temp(ir::rv(ir::RV_BINARY, a, b, tt::TokenType::Slash as u8, ut), sp));
    }

    pub(module) fn lower_intrinsic(
        self: &mut Self,
        f: DefId,
        ops: &mut Vector<ir::OperandId>,
        ty: TypeId,
        sp: tok::Span,
    ) ir::OperandId {
        let k = self.intrinsic_code(f);
        if k == 0 {
            self.fail_at(UNKNOWN_INTRINSIC_SLUG, NODE_NONE);
            return ir::IR_NONE;
        }
        let fa = self.p().module_ast_const(f.module);
        let ps = fa.ext(f.node).function.params;
        for i in 0..ops.len() {
            let ot = self.t.operands.at(ops[i] as usize).ty;
            let pt = fa.at_const(fa.list(ps)[i]).as_data.parameter.ty;
            if self.f.ty(ot).kind == TypeKind::TYPE_REFERENCE && pt != NODE_NONE && fa.at_const(pt).kind == NodeKind::NODE_REFERENCE_TYPE {
                let pl = self.op_place(ops[i], sp);
                let d = self.place_project(
                    pl,
                    ir::Projection { kind: ir::PJ_DEREF, data: 0, sub: 0, ty: self.f.ty(ot).as_data.elem },
                );
                ops.set(i, self.copy_op(d));
            }
        }
        let c = k as u8;
        let kind = k >> 8;
        if kind == ir::SI_HINT {
            let n = ops.len() as u32;
            return self.copy_op(self.rv_temp(ir::rv(ir::RV_INTRINSIC, self.pool_ops(ops), n, c, ty), sp));
        }
        let shift = c == tt::TokenType::LeftShift as u8 || c == tt::TokenType::RightShift as u8;
        let vec = self.f.ty(ty).kind == TypeKind::TYPE_SIMD;
        for i in 0..pick(kind == ir::SI_BINARY && vec, 2usize, 0usize) {
            if self.f.ty(self.t.operands.at(ops[i] as usize).ty).kind != TypeKind::TYPE_SIMD && (i == 0 || !shift) {
                let arr = self.rv_temp(
                    ir::rv(ir::RV_REPEAT, ops[i], self.lanes_op(ty, sp), 0, self.vec_array_ty(ty)),
                    sp,
                );
                ops.set(
                    i,
                    self.copy_op(self.rv_temp(ir::rv(ir::RV_CAST, self.copy_op(arr), ir::CAST_SIMD_ARRAY, 0, ty), sp)),
                );
            }
        }
        if kind == ir::SI_BINARY || kind == ir::SI_UNARY || kind == ir::SI_CAST {
            self.body.has_unchecked = self.body.has_unchecked || kind == ir::SI_CAST && c == ir::CAST_UNCHECKED as u32;
            let rv = if kind == ir::SI_BINARY {
                ir::rv(ir::RV_BINARY, ops[0], ops[1], c, ty)
            } else {
                ir::rv(pick(kind == ir::SI_UNARY, ir::RV_UNARY, ir::RV_CAST), ops[0], c, 0, ty)
            };
            return self.copy_op(self.rv_temp(rv, sp));
        }
        if c == ir::SIMD_LOAD || c == ir::SIMD_STORE {
            let s = self.op_place(ops[0], sp);
            let lop = self.copy_op(self.len_temp(s, sp));
            let vt = if c == ir::SIMD_LOAD {
                ty
            } else {
                self.t.operands.at(ops[2] as usize).ty
            };
            let wop = self.lanes_op(vt, sp);
            let start = self.t.oper_pool.len() as u32;
            self.t.oper_pool.push(ops[1]);
            self.t.oper_pool.push(lop);
            self.t.oper_pool.push(wop);
            let mut g = ir::rv(ir::RV_INTRINSIC, start, 3, ir::IN_BOUNDS_GROUP, Ast::builtin(BuiltinType::BT_USIZE));
            g.item.node = ir::CHECK_VEC;
            ops.set(0, self.copy_op(s));
            ops.set(1, self.copy_op(self.rv_temp(g, sp)));
        } else if ir::simd_op(c).rule == ir::SR_MLOAD || ir::simd_op(c).rule == ir::SR_MSTORE {
            ops.set(0, self.copy_op(self.op_place(ops[0], sp)));
        }
        if ir::simd_op(c).rule == ir::SR_INDEX {
            let node = self.list_node;
            self.list_node = NODE_NONE;
            return self.index_op(c, node, ops, ty, sp);
        }
        return self.simd_op(c, ops, ty, ir::IR_NONE, sp);
    }

    fn intrinsic_code(self: &Self, f: DefId) u32 {
        let at = self.p().module_ast_const(f.module).attr_ref(f.node, AttrKind::ATTR_INTRINSIC);
        if at.is_none() {
            return 0;
        }
        let sp = at.unwrap().str_span;
        let src = self.p().source_of(f.module as usize);
        return ir::simd_intrinsic(src.slice(sp.start as usize, sp.end as usize));
    }

    fn simd_op(self: &mut Self, c: u8, ops: &Vector<ir::OperandId>, ty: TypeId, aux: u32, sp: tok::Span) ir::OperandId {
        let start = self.pool_ops(ops);
        let mut r = ir::rv(ir::RV_SIMD, start, ops.len() as u32, c, ty);
        r.item.node = aux;
        return self.copy_op(self.rv_temp(r, sp));
    }

    fn env_lanes(self: &Self, vt: TypeId) u64 {
        let n = self.f.lanes(self.f.ty(vt));
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if n != 0 || !self.env_resolve(self.f.ty(vt).as_data.arr.len, &mut rm, &mut rt) {
            return n;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        return pick(y.kind == TypeKind::TYPE_CONST, y.as_data.value as u64, 0u64);
    }

    fn index_op(self: &mut Self, c: u8, node: NodeId, ops: &mut Vector<ir::OperandId>, ty: TypeId, sp: tok::Span) ir::OperandId {
        if node == NODE_NONE {
            ops.truncate(ops.len() - 1);
        }
        let n = self.env_lanes(self.t.operands.at(ops[0] as usize).ty);
        let mut lst = Vector::<u64>::new();
        let mut st: u8 = 2;
        if node != NODE_NONE && self.p().cir != null {
            st = unsafe (*(self.p().cir as *mut iri::Interp)).eval_lanes(self.module, node, &self.env, &mut lst);
        }
        if node == NODE_NONE || self.env.len() == 0 && (st == 1 || st == 0 && n == 0) {
            self.body.has_lists = true;
            return self.simd_op(c, ops, ty, ir::IR_NONE, sp);
        }
        let m = self.env_lanes(ty);
        if st != 0 || n == 0 || m == 0 {
            if self.env.len() == 0 || n == 0 || m == 0 {
                self.fail_at("a vector index list that is not a constant", node);
                return ir::IR_NONE;
            }
            self.user_err = node;
            self.user_msg = pick(
                st == 2,
                "the index list cannot be evaluated: it traps",
                "the index list must be a compile-time constant",
            );
            lst.truncate(0);
            lst.resize_default(m as usize);
        }
        let aux = self.body.simd_aux.len() as u32;
        self.body.simd_aux.push(lst.len() as u32);
        for i in 0..lst.len() {
            let mut k = lst[i];
            if k >= n * ops.len() as u64 {
                self.user_err = node;
                self.user_msg = "the index list names a lane past the lanes of its operands";
                k = 0;
            }
            if i % 4 == 0 {
                self.body.simd_aux.push(0);
            }
            let w = self.body.simd_aux.len() - 1;
            self.body.simd_aux.set(w, self.body.simd_aux[w] | k as u32 << (i % 4 * 8) as u32);
        }
        return self.simd_op(c, ops, ty, aux, sp);
    }

    const fn assert_kind(self: &Self, t: DefId) u8 {
        let p = self.p();
        if !p.modules.at(t.module as usize).prelude {
            return 0;
        }
        let a = p.module_ast_const(t.module);
        let n = a.at_const(t.node);
        if n.kind != NodeKind::NODE_FUNCTION {
            return 0;
        }
        let sp2 = a.at_const(a.ext_name(t.node)).as_data.name.text;
        let nm = p.source_of(t.module as usize).slice(sp2.start as usize, sp2.end as usize);
        if nm == "assert" {
            return 1;
        }
        if nm == "assert_eq" {
            return 2;
        }
        if nm == "assert_ne" {
            return 3;
        }
        if nm == "assert_no_alloc" {
            return 4;
        }
        if nm == "assert_allocs" {
            return 5;
        }
        return 0;
    }

    fn lower_assert(self: &mut Self, id: NodeId, ak: u8, ty: TypeId, sp: tok::Span, dest: ir::PlaceId) ir::OperandId {
        let d = self.f.node(id).as_data.call;
        if ak == 4 || ak == 5 {
            let pk = self.p();
            let ac_hit = pk.prelude_lookup("alloc_count", false);
            let ad_hit = pk.prelude_lookup("alloc_delta", false);
            if ac_hit.node == NODE_NONE || ad_hit.node == NODE_NONE {
                self.fail_at("assert-alloc-fn", id);
                return ir::IR_NONE;
            }
            let ac_def = DefId { module: ac_hit.mid, node: ac_hit.node };
            let ad_def = DefId { module: ad_hit.mid, node: ad_hit.node };
            let u64_ty = Ast::builtin(BuiltinType::BT_U64);
            let mut max_op = ir::IR_NONE;
            let mut expr_node = NODE_NONE;
            let mut max_span = sp;
            if ak == 4 {
                max_op = self.kop(ir::CK_INT, u64_ty, 0, sp);
                expr_node = self.f.list(d.args)[0];
            } else {
                if d.args.len < 2 {
                    self.fail_at("assert-alloc-args", id);
                    return ir::IR_NONE;
                }
                let max_node = self.f.list(d.args)[0];
                max_span = self.f.node(max_node).span;
                max_op = self.lower_expr(max_node);
                if max_op == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                if self.t.operands.at(max_op as usize).ty != u64_ty {
                    max_op = self.copy_op(self.rv_temp(ir::rv(ir::RV_CAST, max_op, 0, 0, u64_ty), max_span));
                }
                expr_node = self.f.list(d.args)[1];
            }
            let before = self.emit_call(ac_def, ir::IR_NONE, 0, 0, 0, 0, TYPE_NONE, TYPE_NONE, u64_ty, sp);
            let is_unit = ty == TYPE_NONE || self.f.ty(ty).kind == TypeKind::TYPE_BUILTIN && self.f.ty(ty).builtin() == BuiltinType::BT_VOID || self.f.ty(
                ty,
            ).kind == TypeKind::TYPE_NEVER;
            let mut rpl = ir::IR_NONE;
            if is_unit {
                let v = self.lower_expr(expr_node);
                if v == ir::IR_NONE {
                    return ir::IR_NONE;
                }
            } else {
                rpl = self.out_place(dest, ty, sp);
                if !self.lower_into(expr_node, rpl, true, sp) {
                    return ir::IR_NONE;
                }
            }
            let mut av0 = self.avget();
            av0.push(before);
            let astart = self.pool_ops(&av0);
            self.avput(av0);
            let used = self.emit_call(ad_def, ir::IR_NONE, astart, 1, 0, 0, TYPE_NONE, TYPE_NONE, u64_ty, sp);
            let cond = self.bool_bin(used, max_op, tt::TokenType::LessThanEqual, sp);
            let mut tm = ir::term0(ir::TM_ASSERT, sp);
            tm.a = cond;
            self.pack_assert_cmp_args(&mut tm, used, max_op, self.f.node(expr_node).span, max_span, ak);
            let cont = self.open_block();
            tm.t0 = cont;
            self.seal(tm, cont);
            if is_unit {
                return self.unit_op(ty, sp);
            }
            return self.out_op(dest, rpl);
        }
        let a0 = self.f.list(d.args)[0];
        let mut cond = ir::IR_NONE;
        let mut msg = ir::IR_NONE;
        let mut lsave = ir::IR_NONE;
        let mut rsave = ir::IR_NONE;
        let mut tsp = self.f.node(a0).span;
        if ak == 1 {
            cond = self.lower_expr(a0);
            if d.args.len >= 2 {
                msg = self.lower_expr(self.f.list(d.args)[1]);
                if msg == ir::IR_NONE {
                    return ir::IR_NONE;
                }
            }
        } else {
            if d.args.len < 2 {
                self.fail_at("assert-args", id);
                return ir::IR_NONE;
            }
            let l = self.lower_expr(a0);
            let r = self.lower_expr(self.f.list(d.args)[1]);
            if l == ir::IR_NONE || r == ir::IR_NONE {
                return ir::IR_NONE;
            }
            self.own_operand(l, a0);
            self.own_operand(r, self.f.list(d.args)[1]);
            lsave = l;
            rsave = r;
            tsp = self.f.node(id).span;
            let tokv = pick(ak == 2, tt::TokenType::EqualEqual, tt::TokenType::BangEqual);
            cond = self.bool_bin(l, r, tokv, sp);
        }
        if cond == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let mut tm = ir::term0(ir::TM_ASSERT, tsp);
        tm.a = cond;
        if msg != ir::IR_NONE {
            let mut mv = self.avget();
            mv.push(msg);
            tm.args_start = self.pool_ops(&mv);
            tm.args_len = 1;
            self.avput(mv);
        }
        if ak != 1 {
            let a1n = self.f.list(d.args)[1];
            self.pack_assert_cmp_args(&mut tm, lsave, rsave, self.f.node(a0).span, self.f.node(a1n).span, ak);
        }
        let cont = self.open_block();
        tm.t0 = cont;
        self.seal(tm, cont);
        return self.unit_op(ty, sp);
    }

    fn pack_assert_cmp_args(
        self: &mut Self,
        tm: &mut ir::Terminator,
        lhs: ir::OperandId,
        rhs: ir::OperandId,
        lspan: tok::Span,
        rspan: tok::Span,
        ak: u32,
    ) {
        let no9 = DefId { module: 0, node: NODE_NONE };
        let bt9 = Ast::builtin(BuiltinType::BT_BOOL);
        let lsc = self.const_op(
            ir::Constant {
                kind: ir::CK_STR,
                ty: bt9,
                val: tt::TokenType::RawStringLiteral as i64,
                raw: lspan,
                item: no9,
            },
        );
        let rsc = self.const_op(
            ir::Constant {
                kind: ir::CK_STR,
                ty: bt9,
                val: tt::TokenType::RawStringLiteral as i64,
                raw: rspan,
                item: no9,
            },
        );
        self.t.operands.push(*self.t.operands.at(lhs as usize));
        self.t.operands.push(*self.t.operands.at(rhs as usize));
        let nops = self.t.operands.len() as u32;
        let mut av = self.avget();
        av.push(nops - 2);
        av.push(nops - 1);
        av.push(lsc);
        av.push(rsc);
        tm.args_start = self.pool_ops(&av);
        tm.args_len = 4;
        tm.sw_len = ak;
        self.avput(av);
    }

    fn check_discriminant(self: &mut Self, op: ir::OperandId, ty: TypeId, sp: tok::Span) {
        let src = self.t.operands.at(op as usize).ty;
        if ty == TYPE_NONE || src == TYPE_NONE || self.f.ty(ty).kind != TypeKind::TYPE_ENUM || self.f.ty(src).kind != TypeKind::TYPE_BUILTIN || bt_int_width(
            self.f.ty(src).builtin(),
            false,
        ) == 0 {
            return;
        }
        let pk = self.p();
        let y = *self.f.ty(ty);
        let a = pk.module_ast_const(y.module);
        if a.ext_agg(y.as_data.decl).is_extern || pk.cir == null {
            return;
        }
        let cev = unsafe &mut *(pk.cir as *mut iri::Interp);
        let ms = a.ext(y.as_data.decl).aggregate.members;
        let bits = bt_int_width(self.f.ty(src).builtin(), false);
        let signed = !bt_is_unsigned(self.f.ty(src).builtin());
        let smin: i64 = if !signed {
            0
        } else if bits >= 64 {
            i64::MIN
        } else {
            -(1i64 << bits - 1)
        };
        let smax: i64 = if bits >= 64 {
            i64::MAX
        } else if signed {
            (1i64 << bits - 1) - 1
        } else {
            (1i64 << bits) - 1
        };
        let mut vals = Vector::<i64>::with_capacity(ms.len as usize);
        let mut cur: i64 = -1;
        for k in 0..ms.len {
            if !cev.discr(y.module, a.list(ms)[k as usize], cur, &mut cur) {
                return;
            }
            if cur >= smin && cur <= smax {
                vals.push(cur);
            }
        }
        let mut cond = ir::IR_NONE;
        if vals.len() == 0 {
            cond = self.kop(ir::CK_BOOL, Ast::builtin(BuiltinType::BT_BOOL), 0, sp);
        } else {
            let mut lo = vals[0];
            let mut hi = vals[0];
            for v in vals.iter() {
                lo = lo.min(*v);
                hi = hi.max(*v);
            }
            if hi.wrapping_sub(lo) as u64 == (vals.len() - 1) as u64 {
                let kh = self.kop(ir::CK_INT, src, hi, sp);
                cond = self.bool_bin(op, kh, tt::TokenType::LessThanEqual, sp);
                if lo != 0 || signed {
                    let kl = self.kop(ir::CK_INT, src, lo, sp);
                    let ge = self.bool_bin(op, kl, tt::TokenType::GreaterThanEqual, sp);
                    cond = self.bool_bin(cond, ge, tt::TokenType::Ampersand, sp);
                }
            } else {
                for v in vals.iter() {
                    let kv = self.kop(ir::CK_INT, src, *v, sp);
                    let eq = self.bool_bin(op, kv, tt::TokenType::EqualEqual, sp);
                    cond = if cond == ir::IR_NONE {
                        eq
                    } else {
                        self.bool_bin(cond, eq, tt::TokenType::Pipe, sp)
                    };
                }
            }
        }
        let mut tm = ir::term0(ir::TM_ASSERT, sp);
        tm.a = cond;
        let cont = self.open_block();
        tm.t0 = cont;
        self.seal(tm, cont);
    }

    pub(module) const fn is_intrinsic_callee(self: &Self, callee: NodeId, name: str) bool {
        let mut c = callee;
        if self.f.node(c).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            c = self.f.node(c).as_data.specialization.expression;
        }
        if self.f.node(c).kind == NodeKind::NODE_MEMBER && self.f.node(c).as_member().path {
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
        if self.f.node(c).kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        if self.f.res(c).node != NODE_NONE {
            return false;
        }
        let s = self.f.node(c).as_data.name.text;
        return (s.end - s.start) as usize == name.len() && self.src.slice(s.start as usize, s.end as usize) == name;
    }

    pub(module) fn pool_ops(self: &mut Self, ops: &Vector<ir::OperandId>) u32 {
        let start = self.t.oper_pool.len() as u32;
        for i in 0..ops.len() {
            self.t.oper_pool.push(ops[i]);
        }
        return start;
    }

    fn lower_assignment(self: &mut Self, id: NodeId) ir::OperandId {
        let d = self.f.node(id).as_binary();
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        self.note_mut_bind(d.left);
        self.tp(ir::TP_ASSIGN_PRE, 0, id);
        switch self.f.op_method(id) {
            Some(m) => {
                let pl = self.lower_place(d.left);
                if pl == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                let lop = self.copy_op(pl);
                let lt = self.t.places.at(pl as usize).ty;
                let res = self.lower_op_call_from(
                    id,
                    (m >> 32) as ModuleId,
                    (m & 0xFFFFFFFFu64) as NodeId,
                    lop,
                    d.right,
                    lt,
                    false,
                    ir::IR_NONE,
                );
                if res == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                let rv = self.rv_use(res, lt);
                self.assign(pl, rv, sp);
                if self.chk_has(id) && self.chk_place_clean(d.left) {
                    self.cancel_check_at(
                        DefId { module: (m >> 32) as ModuleId, node: (m & 0xFFFFFFFFu64) as NodeId },
                        false,
                        0,
                        ir::IR_NONE,
                        TYPE_NONE,
                        sp,
                    );
                }
                self.tp(ir::TP_ASSIGN_POST, 0, id);
                return self.unit_op(ty, sp);
            },
            None => {},
        }
        let split = self.chk_split_let(d.left);
        if split != ir::IR_NONE {
            self.pending_lets.push(split);
        }
        let mut rop = self.lower_expr(d.right);
        if split != ir::IR_NONE {
            let _ = self.pending_lets.pop();
        }
        if rop == ir::IR_NONE {
            return ir::IR_NONE;
        }
        self.mark_user_move(rop);
        let ro = *self.t.operands.at(rop as usize);
        if (ro.kind == ir::OP_COPY || ro.kind == ir::OP_MOVE) && self.t.place_has_deref(ro.data) {
            rop = self.copy_op(self.spill(rop, sp));
        }
        let pl = self.lower_place(d.left);
        if pl == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let lt = self.t.places.at(pl as usize).ty;
        if d.op == tt::TokenType::Equal {
            let rv = self.rv_use(rop, lt);
            self.assign(pl, rv, sp);
        } else {
            let lop = self.copy_op(pl);
            if self.f.ty(lt).has_pat() {
                let bt = self.pat_base_ty(lt);
                let r = self.rv_temp(ir::rv(ir::RV_BINARY, lop, rop, compound_base_op(d.op) as u8, bt), sp);
                let rc = self.copy_op(r);
                self.lower_pat_check(rc, lt, sp);
                self.assign(pl, self.rv_use(self.copy_op(r), lt), sp);
            } else {
                self.assign(pl, ir::rv(ir::RV_BINARY, lop, rop, compound_base_op(d.op) as u8, lt), sp);
            }
        }
        self.tp(ir::TP_ASSIGN_POST, 0, id);
        return self.unit_op(ty, sp);
    }

    fn lower_struct_init(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        let d = self.f.node(id).as_data.struct_initializer;
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        let mut sd = self.f.res(id);
        if self.f.node(d.ty).kind == NodeKind::NODE_TYPE_PATH {
            let parts = self.f.node(d.ty).as_data.type_path.parts;
            if parts.len >= 2 {
                let vd9 = self.f.res(self.f.list(parts)[(parts.len - 1) as usize]);
                if vd9.node != NODE_NONE && self.decl_kind(vd9) == NodeKind::NODE_VARIANT {
                    sd = vd9;
                }
            }
        }
        if sd.node == NODE_NONE && ty != TYPE_NONE {
            let y = *self.f.ty(ty);
            if y.kind == TypeKind::TYPE_STRUCT {
                sd = DefId { module: y.module, node: y.as_data.decl };
            } else if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *self.f.instance(y.as_data.inst);
                sd = DefId { module: it.module, node: it.decl };
            }
        }
        let mut argv = self.avget();
        let is_var = sd.node != NODE_NONE && self.decl_kind(sd) == NodeKind::NODE_VARIANT;
        if sd.node != NODE_NONE {
            let da = self.p().module_ast_const(sd.module);
            let dsrc = self.p().source_of(sd.module as usize);
            let members = if is_var {
                da.at_const(sd.node).as_data.variant.payload
            } else {
                da.ext(sd.node).aggregate.members
            };
            for _i in 0..members.len {
                argv.push(ir::IR_NONE);
            }
            for i in 0..d.fields.len {
                let fi = self.f.list(d.fields)[i as usize];
                let fnm = self.f.node(self.f.node(fi).as_data.field_initializer.name).as_data.name.text;
                let ntxt = self.src.slice(fnm.start as usize, fnm.end as usize);
                let fv = self.f.node(fi).as_data.field_initializer.value;
                let mut idx: i64 = -1;
                for j in 0..members.len {
                    let fid = da.list(members)[j as usize];
                    let ms = da.at_const(da.at_const(fid).as_data.field.name).as_data.name.text;
                    if dsrc.slice(ms.start as usize, ms.end as usize) == ntxt {
                        idx = j;
                        break;
                    }
                }
                if idx < 0 {
                    self.fail_at("struct-field", id);
                    return ir::IR_NONE;
                }
                let fty = da.at_const(da.list(members)[idx as usize]).as_data.field.ty;
                let op = self.lower_slot(
                    fv,
                    fty != NODE_NONE && da.at_const(fty).kind == NodeKind::NODE_POINTER_TYPE,
                    sp,
                );
                if op == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                self.mark_user_move(op);
                argv.set(idx as usize, op);
            }
            if d.base != NODE_NONE && !is_var {
                let bpl = self.value_temp(d.base, true, self.f.node(d.base).span);
                if bpl == ir::IR_NONE {
                    self.avput(argv);
                    return ir::IR_NONE;
                }
                let bl = self.t.places.at(bpl as usize).base;
                let mut bld = *self.t.locals.at(bl as usize);
                bld.decl = id;
                self.t.locals.set(bl as usize, bld);
                self.scope_locals.push(bl);
                for j in 0..members.len {
                    if argv[j as usize] == ir::IR_NONE {
                        let fid = da.list(members)[j as usize];
                        let fty = self.proj_field_ty(ty, j);
                        let fpl = self.place_project(
                            bpl,
                            ir::Projection { kind: ir::PJ_FIELD, data: member_data(fid, j), sub: fid, ty: fty },
                        );
                        let fop = self.copy_op(fpl);
                        argv.set(j as usize, fop);
                    }
                }
            }
        } else {
            for i in 0..d.fields.len {
                let fi = self.f.list(d.fields)[i as usize];
                let op = self.lower_expr(self.f.node(fi).as_data.field_initializer.value);
                if op == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                self.mark_user_move(op);
                argv.push(op);
            }
        }
        if is_var {
            let rv9 = self.finish_aggregate(ir::AGG_VARIANT, sd, &argv, ty, sp, dest);
            self.avput(argv);
            return rv9;
        }
        let rs9 = self.finish_aggregate(ir::AGG_STRUCT, sd, &argv, ty, sp, dest);
        self.avput(argv);
        return rs9;
    }

    pub(module) fn finish_aggregate(
        self: &mut Self,
        agg: u8,
        item: DefId,
        ops: &Vector<ir::OperandId>,
        ty: TypeId,
        sp: tok::Span,
        dest: ir::PlaceId,
    ) ir::OperandId {
        let start = self.pool_ops(ops);
        let rv = ir::Rvalue { kind: ir::RV_AGGREGATE, a: start, b: ops.len() as u32, c: agg, target: ty, item: item };
        return self.rv_out(dest, rv, sp);
    }

    fn lower_array_or_tuple(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        let d = self.f.node(id).as_array_literal();
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        let k = self.f.node(id).kind;
        if k == NodeKind::NODE_ARRAY_LITERAL && d.repeat {
            let v = self.f.list(d.elements)[0];
            let c = self.f.list(d.elements)[1];
            let vop = self.lower_expr(v);
            if vop == ir::IR_NONE {
                return ir::IR_NONE;
            }
            let cop = self.lower_expr(c);
            if cop == ir::IR_NONE {
                return ir::IR_NONE;
            }
            if ty == TYPE_NONE || self.f.ty(ty).kind == TypeKind::TYPE_ARRAY {
                return self.rv_out(dest, ir::rv(ir::RV_REPEAT, vop, cop, 0, ty), sp);
            }
            if self.f.ty(ty).kind == TypeKind::TYPE_SIMD {
                let aty = self.vec_array_ty(ty);
                return self.copy_op(self.rv_temp(ir::rv(ir::RV_REPEAT, vop, cop, 0, aty), sp));
            }
            let mut n: i64 = -1;
            if self.p().cir != null {
                let cv = unsafe (&mut *(self.p().cir as *mut iri::Interp)).eval(self.module, c);
                if cv.kind == iri::IV_INT {
                    n = cv.i;
                }
            }
            if n < 0 {
                self.fail_at("array-repeat-count", id);
                return ir::IR_NONE;
            }
            let elem = self.f.instance(self.f.ty(ty).as_data.inst).args[0];
            let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
            let aty = sa.intern_type(
                Ty { kind: TYPE_ARRAY, as_data: TyAs { arr: TyArr { elem: elem, len: n as u32 } } },
            );
            return self.copy_op(self.rv_temp(ir::rv(ir::RV_REPEAT, vop, cop, 0, aty), sp));
        }
        let mut argv = self.avget();
        let mut cur: i64 = 0;
        let mut designated = false;
        let mut et = TYPE_NONE;
        if ty != TYPE_NONE && self.f.ty(ty).kind == TypeKind::TYPE_ARRAY {
            et = self.f.ty(ty).as_data.arr.elem;
        } else if self.slice_view(ty) {
            et = self.f.instance(self.f.ty(ty).as_data.inst).args[0];
        }
        for i in 0..d.elements.len {
            let mut e = self.f.list(d.elements)[i as usize];
            if self.f.node(e).kind == NodeKind::NODE_FIELD_INITIALIZER {
                let ie = self.f.node(e).as_data.field_initializer.name;
                let mut iv: i64 = -1;
                if self.p().cir != null {
                    let cev_a = unsafe &mut *(self.p().cir as *mut iri::Interp);
                    let cv_a = cev_a.eval(self.module, ie);
                    if cv_a.kind == iri::IV_INT {
                        iv = cv_a.i;
                    }
                }
                if iv < 0 {
                    self.fail_at("array-designator", id);
                    return ir::IR_NONE;
                }
                cur = iv;
                designated = true;
                e = self.f.node(e).as_data.field_initializer.value;
            }
            let mut st = et;
            if k == NodeKind::NODE_TUPLE && ty != TYPE_NONE && self.f.ty(ty).kind == TypeKind::TYPE_INSTANCE && i < self.f.instance(
                self.f.ty(ty).as_data.inst,
            ).n as u32 {
                st = self.f.instance(self.f.ty(ty).as_data.inst).args[i as usize];
            }
            let op = self.lower_slot(e, st != TYPE_NONE && self.f.ty(st).kind == TypeKind::TYPE_POINTER, sp);
            self.mark_user_move(op);
            if op == ir::IR_NONE {
                return ir::IR_NONE;
            }
            while argv.len() as i64 <= cur {
                argv.push(ir::IR_NONE);
            }
            argv.set(cur as usize, op);
            cur += 1;
        }
        let agg: u8 = pick(k == NodeKind::NODE_TUPLE, ir::AGG_TUPLE, ir::AGG_ARRAY);
        if designated && k == NodeKind::NODE_ARRAY_LITERAL && ty != TYPE_NONE {
            let y = *self.f.ty(ty);
            if y.kind == TypeKind::TYPE_ARRAY {
                while argv.len() as u64 < y.as_data.arr.len as u64 {
                    argv.push(ir::IR_NONE);
                }
            }
        }
        let mut aty = ty;
        if ty != TYPE_NONE && self.f.ty(ty).kind == TypeKind::TYPE_SIMD {
            aty = self.vec_array_ty(ty);
        } else if self.slice_view(ty) {
            let elem = self.f.instance(self.f.ty(ty).as_data.inst).args[0];
            let sa = unsafe &mut *self.p().module_ast_ptr(self.module);
            aty = sa.intern_type(
                Ty { kind: TYPE_ARRAY, as_data: TyAs { arr: TyArr { elem: elem, len: argv.len() as u32 } } },
            );
        }
        let ra9 = self.finish_aggregate(agg, DefId { module: 0, node: NODE_NONE }, &argv, aty, sp, dest);
        self.avput(argv);
        return ra9;
    }

    fn lower_range(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        let d = self.f.node(id).as_pattern_range();
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        let mut argv = self.avget();
        let mut sop = ir::IR_NONE;
        if d.start != NODE_NONE {
            sop = self.lower_expr(d.start);
            if sop == ir::IR_NONE {
                return ir::IR_NONE;
            }
        }
        let mut eop = ir::IR_NONE;
        if d.end != NODE_NONE {
            eop = self.lower_expr(d.end);
            if eop == ir::IR_NONE {
                return ir::IR_NONE;
            }
        }
        argv.push(sop);
        argv.push(eop);
        let bt = Ast::builtin(BuiltinType::BT_BOOL);
        let mut iv: i64 = 0;
        if d.inclusive {
            iv = 1;
        }
        argv.push(self.kop(ir::CK_BOOL, bt, iv, tok::Span { start: 0, end: 0 }));
        let rr9 = self.finish_aggregate(ir::AGG_STRUCT, DefId { module: 0, node: NODE_NONE }, &argv, ty, sp, dest);
        self.avput(argv);
        return rr9;
    }

    fn lower_if_expr(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        let sp = self.f.node(id).span;
        let pl = self.out_place(dest, self.nty(id), sp);
        let d = self.f.node(id).as_data.if_stmt;
        let mut kc = self.bc_cond(d.condition);
        if kc < 0 {
            kc = self.custom_attr_cond(d.condition);
        }
        if kc >= 0 {
            self.lower_arm(pick(kc == 1, d.then_branch, d.else_branch), pl, self.ext_depth_for(id));
        } else if !self.lower_if_arms(id, pl) {
            return ir::IR_NONE;
        }
        return self.out_op(dest, pl);
    }

    fn addr_op(self: &mut Self, apl: ir::PlaceId, rt: TypeId, pty: TypeId, sp: tok::Span, dest: ir::PlaceId) ir::OperandId {
        let mu: u32 = ast::pick(
            rt != TYPE_NONE && self.f.ty(rt).kind == TypeKind::TYPE_REFERENCE && self.f.ty(rt).qualifier == TypeQualifier::TYPE_QUAL_MUT as u8,
            1,
            0,
        );
        return self.rv_out(dest, ir::rv(ir::RV_ADDR, apl, mu, 0, pty), sp);
    }

    pub(module) fn lower_value_into(self: &mut Self, id: NodeId, dest: ir::PlaceId, depth: u32) {
        if id == NODE_NONE || self.err.len() != 0 {
            return;
        }
        let outer = self.ext;
        self.ext = ext_none();
        if depth != EXT_NONE {
            self.ext = ExtCx { arm: id, val: id, rf: NODE_NONE, depth: depth };
        }
        if self.f.node(id).kind == NodeKind::NODE_BLOCK {
            if depth != EXT_NONE {
                self.ext.val = self.value_tail(id);
            }
            self.lower_value_block(id, dest, true);
        } else {
            let ty = self.t.places.at(dest as usize).ty;
            let mut op = self.lower_expr_d(id, dest);
            if op != ir::IR_NONE && op != WROTE {
                op = self.arm_view(op, id, ty, self.f.node(id).span, dest);
            }
            if op != ir::IR_NONE && op != WROTE {
                self.mark_user_move(op);
                let rv = self.rv_use(op, ty);
                self.assign(dest, rv, self.f.node(id).span);
            }
        }
        self.ext = outer;
    }

    const fn value_tail(self: &Self, id: NodeId) NodeId {
        let stmts = self.f.node(id).as_data.block.statements;
        if stmts.len == 0 {
            return NODE_NONE;
        }
        let s = self.f.list(stmts)[(stmts.len - 1) as usize];
        return tail_value(self.f.node(s), s);
    }

    fn lower_value_block(self: &mut Self, id: NodeId, dest: ir::PlaceId, arm: bool) {
        let masked = !self.chk_has(id);
        if masked {
            self.chk_mask += 1;
        }
        self.lower_value_block_in(id, dest, arm);
        if masked {
            self.chk_mask -= 1;
        }
    }

    fn lower_value_block_in(self: &mut Self, id: NodeId, dest: ir::PlaceId, arm: bool) {
        self.tp(ir::TP_SCOPE_PUSH, 0, id);
        self.scope_enter();
        let stmts = self.f.node(id).as_data.block.statements;
        let ty = self.t.places.at(dest as usize).ty;
        let mut wrote = false;
        for i in 0..stmts.len {
            let s = self.f.list(stmts)[i as usize];
            let v = tail_value(self.f.node(s), s);
            if i == stmts.len - 1 && v != NODE_NONE {
                self.tp(ir::TP_MARK_PUSH, 0, s);
                let cb = self.chk_open(v, false);
                let tdest = pick(!arm || self.plain_value(id), dest, ir::IR_NONE);
                let mut op = self.lower_expr_d(v, tdest);
                if op != ir::IR_NONE && op != WROTE {
                    let vsp = self.f.node(v).span;
                    if arm {
                        op = self.apply_adjust_d(id, op, vsp, dest);
                    }
                    if op != WROTE {
                        op = self.arm_view(op, id, ty, vsp, dest);
                    }
                }
                self.chk_close(cb);
                self.tp(ir::TP_MARK_POP, 0, s);
                if op == ir::IR_NONE {
                    return;
                }
                if op != WROTE {
                    self.mark_user_move(op);
                    let rv = self.rv_use(op, ty);
                    self.assign(dest, rv, self.f.node(s).span);
                }
                wrote = true;
            } else {
                self.lower_stmt(s);
            }
            if self.err.len() != 0 {
                return;
            }
            self.tp(ir::TP_NLL, i, id);
        }
        if !wrote {
            let sp = self.f.node(id).span;
            let uop = self.unit_op(ty, sp);
            let rv = self.rv_use(uop, ty);
            self.assign(dest, rv, sp);
        }
        self.tp(ir::TP_SCOPE_POP, 0, id);
        self.scope_exit();
    }

    fn lower_loop_expr(self: &mut Self, id: NodeId, result: ir::PlaceId) {
        self.tape_mute += 1;
        let masked = !self.chk_has(id);
        if masked {
            self.chk_mask += 1;
        }
        let d = self.f.node(id).as_while();
        let sp = self.f.node(id).span;
        let head = self.open_block();
        let exit = self.open_block();
        self.seal(ir::goto_term(head, sp), head);
        self.lower_contracts(id, CT_INVARIANT, sp);
        self.lower_contracts(id, CT_DECREASES, sp);
        self.push_loop(d.label, exit, head, result, self.scope_locals.len(), self.defers.len());
        self.loop_safepoint(sp);
        self.lower_stmt(d.body);
        let _ = self.loops.pop();
        self.seal(ir::goto_term(head, sp), exit);
        if masked {
            self.chk_mask -= 1;
        }
        self.tape_mute -= 1;
    }

    pub(module) fn unrolled_body(self: &mut Self, body: NodeId, id: NodeId, muted: bool) {
        if muted {
            self.tape_mute += 1;
            self.lower_stmt(body);
            self.tape_mute -= 1;
        } else {
            self.tp(ir::TP_BODY_START, 1, id);
            self.lower_stmt(body);
            self.tp(ir::TP_BODY_END, 0, id);
        }
    }

    pub(module) fn for_open(self: &mut Self, id: NodeId) {
        self.tp(ir::TP_LOOP_PUSH, 1, id);
        self.tp(ir::TP_MARK_PUSH, 0, id);
    }

    pub(module) fn for_close(self: &mut Self, id: NodeId) {
        self.tp(ir::TP_MARK_POP, 0, id);
        self.tp(ir::TP_LOOP_POP, 0, id);
    }

    pub(module) fn for_binding(self: &mut Self, id: NodeId, binding: NodeId, ty: TypeId, mutable: bool, sp: tok::Span) ir::LocalId {
        let l = self.for_binding_decl(id, binding, ty, mutable, sp);
        self.user_local_live(l, sp);
        return l;
    }

    pub(module) fn for_binding_decl(
        self: &mut Self,
        id: NodeId,
        binding: NodeId,
        ty: TypeId,
        mutable: bool,
        sp: tok::Span,
    ) ir::LocalId {
        let single = binding != NODE_NONE && self.for_pattern(id) == NODE_NONE;
        let mut m = mutable;
        if single && self.f.node(binding).kind == NodeKind::NODE_PATTERN_NAME {
            m = m || self.f.node(self.f.node(binding).as_data.pattern.name).as_name().is_mutable;
        }
        let l = self.t.add_local(self.local_decl(ty, ir::LS_USER, m, sp, id));
        self.bind(id, l);
        if single {
            self.bind(binding, l);
        }
        return l;
    }

    const fn for_pattern(self: &Self, id: NodeId) NodeId {
        if self.f.node(id).kind != NodeKind::NODE_FOR {
            return NODE_NONE;
        }
        let b = self.f.ext(id).for_stmt.binding;
        let bn = self.f.node(b);
        if bn.kind == NodeKind::NODE_IDENTIFIER || bn.kind == NodeKind::NODE_PATTERN_NAME && bn.as_data.pattern.children.len == 0 {
            return NODE_NONE;
        }
        return b;
    }

    pub(module) fn iter_binding_live(self: &mut Self, l: ir::LocalId, sp: tok::Span) usize {
        let lbase = self.scope_locals.len();
        self.user_local_live(l, sp);
        return lbase;
    }

    pub(module) fn iter_binding_dead(self: &mut Self, lbase: usize) {
        self.emit_deads_down_to(lbase);
        self.scope_locals.truncate(lbase);
    }

    fn push_loop(
        self: &mut Self,
        label: tok::Span,
        brk: ir::BlockId,
        cont: ir::BlockId,
        result: ir::PlaceId,
        locals_depth: usize,
        brk_defers: usize,
    ) {
        self.loops.push(
            LoopCtx {
                label: label,
                brk: brk,
                cont: cont,
                defer_depth: self.defers.len(),
                brk_defer_depth: brk_defers,
                locals_depth: locals_depth,
                result: result,
            },
        );
    }

    pub(module) fn loop_body(
        self: &mut Self,
        label: tok::Span,
        brk: ir::BlockId,
        cont: ir::BlockId,
        ar: u32,
        body: NodeId,
        id: NodeId,
        sp: tok::Span,
        lbase: usize,
        brk_defers: usize,
        tick: bool,
    ) {
        self.push_loop(label, brk, cont, ir::IR_NONE, lbase, brk_defers);
        if tick {
            self.loop_safepoint(sp);
        }
        self.tp(ir::TP_BODY_START, ar, id);
        let pat = self.for_pattern(id);
        if pat != NODE_NONE {
            self.scope_enter();
            self.pattern_bind_total(pat, self.place_of_local(self.local_of(id)));
        }
        self.lower_stmt(body);
        if pat != NODE_NONE {
            self.scope_exit();
        }
        self.tp(ir::TP_BODY_END, 0, id);
        let _ = self.loops.pop();
    }

    fn lower_va(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        let d = self.f.node(id).as_data.va_op;
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        if d.op == VA_START || d.op == VA_END {
            let apl = self.lower_place(d.ap);
            if apl == ir::IR_NONE {
                return ir::IR_NONE;
            }
            let mut argv = self.avget();
            if d.op == VA_START && d.extra != NODE_NONE {
                let op = self.lower_expr(d.extra);
                if op == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                argv.push(op);
            }
            let start = self.pool_ops(&argv);
            let n = argv.len() as u32;
            self.avput(argv);
            let ik: u8 = pick(d.op == VA_START, ir::IN_VA_START, ir::IN_VA_END);
            self.assign(apl, ir::rv(ir::RV_INTRINSIC, start, n, ik, TYPE_NONE), sp);
            return self.unit_op(ty, sp);
        }
        let mut argv = self.avget();
        let op = self.lower_expr(d.ap);
        if op == ir::IR_NONE {
            return ir::IR_NONE;
        }
        argv.push(op);
        let start = self.pool_ops(&argv);
        let n = argv.len() as u32;
        self.avput(argv);
        return self.rv_out(dest, ir::rv(ir::RV_INTRINSIC, start, n, ir::IN_VA_ARG, ty), sp);
    }

    fn lower_closure(self: &mut Self, id: NodeId, dest: ir::PlaceId) ir::OperandId {
        let ty = self.nty(id);
        let sp = self.f.node(id).span;
        let caps = self.f.captures(id);
        let mut argv = self.avget();
        for i in 0..caps.len {
            let c = self.f.list(caps)[i as usize];
            let mut l = self.local_of(self.cap_decl(c));
            if l == ir::IR_NONE {
                l = self.local_of(c);
            }
            if l == ir::IR_NONE {
                continue;
            }
            let pl = self.place_of_local(l);
            let op = self.copy_op(pl);
            argv.push(op);
        }
        self.tp(ir::TP_CLOSURE, 0, id);
        self.closures.push(id);
        let fresh = self.pool_ops(&argv);
        let kept = argv.len() as u32;
        self.avput(argv);
        return self.rv_out(
            dest,
            ir::Rvalue {
                kind: ir::RV_CLOSURE,
                a: fresh,
                b: kept,
                c: 0,
                target: ty,
                item: DefId { module: self.module, node: id },
            },
            sp,
        );
    }

    pub(module) const fn cap_decl(self: &mut Self, c: NodeId) NodeId {
        let d = self.f.res(c);
        if d.module == self.module && d.node != NODE_NONE {
            return d.node;
        }
        return c;
    }

    pub(module) fn path_res(self: &Self, id: NodeId) DefId {
        let d = self.f.res(id);
        if d.node != NODE_NONE {
            return d;
        }
        let k = self.f.node(id).kind;
        if k == NodeKind::NODE_MEMBER {
            let md = self.f.node(id).as_member();
            let d2 = self.f.res(md.member);
            if d2.node != NODE_NONE {
                return d2;
            }
            return self.path_res(md.object);
        }
        if k == NodeKind::NODE_TYPE_PATH {
            let parts = self.f.node(id).as_data.type_path.parts;
            if parts.len != 0 {
                return self.f.res(self.f.list(parts)[(parts.len - 1) as usize]);
            }
        }
        if k == NodeKind::NODE_GENERIC_SPECIALIZATION {
            return self.path_res(self.f.node(id).as_data.specialization.expression);
        }
        return d;
    }
}
