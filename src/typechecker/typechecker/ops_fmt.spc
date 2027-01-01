// Unary/binary operators and operator overloads, compound assignment, indexing,
// and synthetic AST construction for format strings, interpolation, and asserts.
import typechecker::typechecker::core as *;
import typechecker::typechecker::const_eval as *;
import typechecker::typechecker::lifetimes as *;
import typechecker::typechecker::types as *;
import typechecker::typechecker::methods as *;
import typechecker::typechecker::satisfaction as *;
import typechecker::typechecker::obligations as *;
import typechecker::typechecker::compat as *;
import typechecker::typechecker::calls as *;
import typechecker::typechecker::exprs as *;
import typechecker::typechecker::stmts_pats as *;
import typechecker::typechecker::decls as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import module::loader as loader;
import utils::errors as diag;
import typechecker::render as *;
import utils::diag_codes as dc;

extend TypeChecker {
    // Typecheck a unary expression (`-`, `!`, `~`, `*`, `&`/`&mut`, `unsafe`, `?`).
    // Handles negated wide/signed integer literals before operand checking, tracks `unsafe` block
    // usage counts for `lint --unsafe`, checks `Deref`/`Try` operator conformances, and inserts
    // implicit borrow/deref records on `Ast`.
    pub(module) fn check_unary(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        let op = self.ast_ref().at_const(id).as_unary().op;
        let operand = self.ast_ref().at_const(id).as_data.unary.operand;
        let qual = self.ast_ref().at_const(id).as_unary().qualifier;
        // Negated integer literals check directly against wide/target types so `-128i8` does not overflow.
        if op == TokenType::Minus && self.ast_ref().at_const(operand).kind == NodeKind::NODE_LITERAL && self.ast_ref().at_const(
            operand,
        ).as_literal().token_type == TokenType::IntegerLiteral {
            let lr = self.ast_ref().at_const(operand).as_data.literal.raw;
            let mut ws: u32 = 0;
            let wt = self.tc_lit_wide_suffix(lr, &mut ws);
            if wt != TYPE_NONE {
                let mut wb: i64 = 0;
                if self.tc_wide_target(wt, &mut wb) == 2 && self.tc_wide_literal_at(operand, id, true, wt, ws, true) {
                    return self.ast_ref().type_of(id);
                }
            } else if self.tc_wide_literal(operand, id, true, expected) {
                return self.ast_ref().type_of(id);
            }
            let mut sfx = lr.end;
            let sb = ast_numeric_suffix(self.source, lr.start, lr.end, &mut sfx);
            let mut mag: u64 = 0;
            if sb != BuiltinType::BT_COUNT && bt_is_int(sb) && !bt_is_uint(sb) && self.lit_mag(operand, &mut mag) && mag == bt_int_max(
                sb,
                self.tc_ptr32(),
            ) + 1 {
                self.ast_mut().set_type(operand, Ast::builtin(sb));
                return Ast::builtin(sb);
            }
        }
        if op == TokenType::Ampersand {
            self.icx.addr_ctx = true;
        }
        let outer_depth = self.icx.unsafe_depth;
        let outer_unsafe_used = self.icx.unsafe_used;
        let outer_at = self.icx.unsafe_at;
        let outer_feat = self.icx.unsafe_feat;
        let mut prev_ub_id = NODE_NONE;
        let mut prev_ub_tot: u32 = 0;
        let mut prev_ub_used: u32 = 0;
        let mut track_ub = false;
        if op == TokenType::Unsafe {
            self.icx.unsafe_depth = outer_depth + 1;
            self.icx.unsafe_used = 0;
            if outer_depth == 0 {
                self.icx.unsafe_at = self.ast_ref().at_const(id).span.start + 1;
            }
            self.icx.unsafe_feat = 0;
            if outer_depth == 0 && self.lint && self.ast_ref().at_const(operand).kind == NodeKind::NODE_BLOCK {
                prev_ub_id = self.unsafe_blk_id;
                prev_ub_tot = self.unsafe_blk_total;
                prev_ub_used = self.unsafe_blk_used;
                self.unsafe_blk_id = operand;
                self.unsafe_blk_total = 0;
                self.unsafe_blk_used = 0;
                track_ub = true;
            }
        }
        let mut owant = pick(op == TokenType::Unsafe, expected, TYPE_NONE);
        if op == TokenType::Ampersand && expected != TYPE_NONE && (self.type_at(expected).kind == TypeKind::TYPE_REFERENCE || self.type_at(
            expected,
        ).kind == TypeKind::TYPE_POINTER) {
            owant = self.type_at(expected).as_data.elem;
        }
        let outer_write = self.icx.write_node;
        if op == TokenType::Ampersand && qual == TypeQualifier::TYPE_QUAL_MUT {
            self.icx.write_node = self.ast_ref().peel(operand, false);
        }
        let opnd = self.check_expr_w(operand, owant);
        self.icx.write_node = outer_write;
        if op == TokenType::Unsafe {
            let ub_tot = self.unsafe_blk_total;
            let ub_used = self.unsafe_blk_used;
            if track_ub {
                self.unsafe_blk_id = prev_ub_id;
                self.unsafe_blk_total = prev_ub_tot;
                self.unsafe_blk_used = prev_ub_used;
            }
            self.icx.unsafe_depth = outer_depth;
            let inner_used = self.icx.unsafe_used;
            let inner_feat = self.icx.unsafe_feat;
            let w = self.ast_ref().peel(operand, false);
            let wn = *self.ast_ref().at_const(w);
            let is_blk = self.ast_ref().at_const(operand).kind == NodeKind::NODE_BLOCK;
            let e0507_shape = is_blk || (wn.kind == NodeKind::NODE_MEMBER && !wn.as_member().path || wn.kind == NodeKind::NODE_INDEX || wn.kind == NodeKind::NODE_UNARY && wn.as_unary().op == TokenType::Star) && (self.tc_type_is_free(
                opnd,
            ) || !untyped(opnd) && self.type_at(opnd).kind == TypeKind::TYPE_GENERIC);
            let e0507_cand = inner_used == 0 && e0507_shape;
            let usp = self.ast_ref().at_const(id).span;
            let mut fe: u32 = 0;
            if (!is_blk || id == self.stmt_unsafe_blk) && usp.start as usize + 6 <= self.source.len() && self.source.slice(
                usp.start as usize,
                usp.start as usize + 6,
            ) == "unsafe" {
                fe = usp.start + 6;
                while fe as usize < self.source.len() && (self.source[fe as usize] == b' ' || self.source[fe as usize] == b'\t') {
                    fe = fe + 1;
                }
            }
            if outer_depth > 0 {
                if self.lint && !self.ast_ref().bc_cut_at(id, usp) {
                    if e0507_shape {
                        self.ast_mut().unsafe_lints.push(UnsafeLint { start: usp.start, fix_end: fe, nested: true });
                    } else {
                        self.errors.warn(
                            dc::REDUNDANT_NESTED_UNSAFE,
                            usp.start,
                            6,
                            format("unnecessary 'unsafe': already inside an unsafe context"),
                        );
                        if fe != 0 {
                            self.errors.fix(usp.start, fe, 0);
                        }
                    }
                }
                self.icx.unsafe_used = outer_unsafe_used + inner_used + e0507_cand as u32;
                self.icx.unsafe_feat = outer_feat + inner_feat;
                self.icx.unsafe_at = outer_at;
            } else {
                if self.lint && inner_used == 0 && !self.ast_ref().bc_cut_at(id, usp) {
                    if inner_feat != 0 || e0507_cand {
                        self.ast_mut().unsafe_lints.push(UnsafeLint { start: usp.start, fix_end: fe, nested: false });
                    } else {
                        self.errors.warn(
                            dc::UNNECESSARY_UNSAFE_NOTHING_INSIDE_REQUIRES,
                            usp.start,
                            6,
                            format("unnecessary 'unsafe': nothing inside requires it"),
                        );
                        if fe != 0 {
                            self.errors.fix(usp.start, fe, 0);
                        }
                    }
                } else if self.lint && track_ub && !self.ast_ref().bc_cut_at(id, usp) && (ub_tot >= 4 && ub_used == 1 || ub_tot >= 6 && ub_used * 3 <= ub_tot) {
                    self.errors.warn(
                        dc::WIDE_UNSAFE_BLOCK,
                        usp.start,
                        6,
                        format(
                            "wide 'unsafe' block: only {} of {} statements use unsafe; narrow 'unsafe' to the unsafe operations",
                            ub_used,
                            ub_tot,
                        ),
                    );
                }
                self.icx.unsafe_used = outer_unsafe_used;
                self.icx.unsafe_at = outer_at;
                self.icx.unsafe_feat = outer_feat;
            }
        }
        let sp = self.ast_ref().at_const(id).span;
        // Checked operand dispatch by operator (`-`, `!`, `~`, `*`, `&`, `?`).
        if op == TokenType::Minus {
            if !untyped(opnd) && self.type_at(opnd).kind == TypeKind::TYPE_SIMD {
                if !self.tc_lanes_are(opnd, "SimdSigned") {
                    let ty = self.type_str(opnd);
                    self.errors.emit_span(
                        dc::CANNOT_APPLY_UNARY_OPERATOR_TYPE_LANES,
                        sp,
                        format("cannot apply unary operator '-' to type '{}' (its lanes have no sign)", ty.as_str()),
                    );
                }
                return opnd;
            }
            let mut ov: TypeId = TYPE_NONE;
            if !untyped(opnd) && !self.is_numeric(opnd) && self.check_unary_overload(id, opnd, "neg", &mut ov) {
                return ov;
            }
            if !untyped(opnd) && !self.is_numeric(opnd) {
                self.errors.emit_span(
                    dc::UNARY_REQUIRES_NUMERIC_OPERAND,
                    sp,
                    format("unary '-' requires a numeric operand"),
                );
                return TYPE_ERROR;
            } else if !untyped(opnd) && bt_is_uint(self.bt_of(opnd)) {
                self.err_neg_unsigned(id, opnd);
            }
            return opnd;
        }
        if op == TokenType::Bang {
            let mut ov: TypeId = TYPE_NONE;
            if !untyped(opnd) && self.type_at(self.strip(opnd)).kind == TypeKind::TYPE_MASK && self.check_unary_overload(
                id,
                opnd,
                "bit_not",
                &mut ov,
            ) {
                return ov;
            }
            if !untyped(opnd) && !self.is_bool(opnd) {
                self.errors.emit_span(
                    dc::UNARY_REQUIRES_BOOL_OPERAND,
                    sp,
                    format("unary '!' requires a 'bool' operand"),
                );
            }
            return Ast::builtin(BuiltinType::BT_BOOL);
        }
        if op == TokenType::Tilde {
            let mut ov: TypeId = TYPE_NONE;
            if self.check_unary_overload(id, opnd, "bit_not", &mut ov) {
                return ov;
            }
            if !untyped(opnd) && !self.is_int(opnd) {
                self.errors.emit_span(
                    dc::UNARY_REQUIRES_INTEGER_OPERAND,
                    sp,
                    format("unary '~' requires an integer operand"),
                );
                return TYPE_ERROR;
            }
            return opnd;
        }
        if op == TokenType::Star {
            if self.lint && self.ast_ref().at_const(operand).kind == NodeKind::NODE_UNARY && self.ast_ref().at_const(
                operand,
            ).as_unary().op == TokenType::Ampersand {
                let usp = self.ast_ref().at_const(id).span;
                self.errors.warn_span(
                    dc::UNNECESSARY_EXPRESSION_CAN_USED_DIRECTLY,
                    usp,
                    format("unnecessary '*&': the expression can be used directly"),
                );
                self.tc_lint_pair_fix(
                    usp.start,
                    self.ast_ref().at_const(self.ast_ref().at_const(operand).as_data.unary.operand).span.start,
                );
            }
            if untyped(opnd) {
                return TYPE_NONE;
            }
            let ot = *self.type_at(opnd);
            if ot.kind == TypeKind::TYPE_POINTER || ot.kind == TypeKind::TYPE_REFERENCE {
                if ot.kind == TypeKind::TYPE_POINTER && self.tc_needs_unsafe() {
                    self.err_unsafe(sp, "dereferencing a raw pointer");
                }
                return ot.as_data.elem;
            }
            let mut dm = DefId { module: 0, node: NODE_NONE };
            let dt = self.tc_deref_step(self.strip(opnd), &mut dm, false);
            if dt != TYPE_NONE {
                self.tc_record_deref(id, self.strip(opnd), dm, dt);
                return dt;
            }
            self.errors.emit_span(dc::CANNOT_DEREFERENCE_NON_POINTER, sp, format("cannot dereference a non-pointer"));
            return TYPE_NONE;
        }
        if op == TokenType::Ampersand {
            let mut2 = qual == TypeQualifier::TYPE_QUAL_MUT;
            if mut2 {
                self.tc_note_capture_mut(operand);
            }
            if self.lint && !mut2 && self.ast_ref().at_const(operand).kind == NodeKind::NODE_UNARY && self.ast_ref().at_const(
                operand,
            ).as_unary().op == TokenType::Star {
                let inner = self.ast_ref().at_const(operand).as_data.unary.operand;
                let it = self.ast_ref().type_of(inner);
                if it != TYPE_NONE && self.type_at(it).kind == TypeKind::TYPE_REFERENCE && self.type_at(it).qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                    let usp = self.ast_ref().at_const(id).span;
                    self.errors.warn_span(
                        dc::UNNECESSARY_REFERENCE_CAN_USED_DIRECTLY,
                        usp,
                        format("unnecessary '&*': the reference can be used directly"),
                    );
                    self.tc_lint_pair_fix(usp.start, self.ast_ref().at_const(inner).span.start);
                }
            }
            let opw = self.ast_ref().peel(operand, false);
            let onk = self.ast_ref().at_const(opw).kind;
            if self.has_gen_syntax && self.tc_is_soa_virtual(opw) {
                let osp = self.ast_ref().at_const(opw).span;
                self.errors.emit_span(
                    dc::SOA_ADDRESS_OF_VIRTUAL_ELEMENT,
                    osp,
                    format(
                        "cannot take a reference to a virtual SoA element; take a reference to a field (e.g. '&s[i].field') instead",
                    ),
                );
                return TYPE_ERROR;
            }
            if mut2 && self.is_place(operand) && !self.is_assignable(operand) {
                let osp = self.ast_ref().at_const(operand).span;
                self.errors.emit_span(
                    dc::CANNOT_TAKE_MUT_IMMUTABLE_BINDING_BIND,
                    osp,
                    format("cannot take '&mut' of an immutable binding (bind it with 'mut')"),
                );
            }
            if self.tc_packed_misaligned(operand, 0) {
                self.err_packed_ref(self.ast_ref().at_const(operand).span);
            }
            if onk == NodeKind::NODE_INDEX && !untyped(opnd) && self.ast_ref().at_const(
                self.ast_ref().at_const(opw).as_data.index.index,
            ).kind == NodeKind::NODE_RANGE {
                return self.ast_ref().type_of(opw);
            }
            if self.has_gen_syntax && onk == NodeKind::NODE_MEMBER && !untyped(opnd) && self.ast_ref().soa_col_proj_idx(
                opw,
            ) >= 0 {
                return self.ast_ref().type_of(opw);
            }
            if !self.is_place(opw) && !untyped(opnd) && self.type_at(opnd).kind != TypeKind::TYPE_BUILTIN && (onk == NodeKind::NODE_CALL || onk == NodeKind::NODE_IF || onk == NodeKind::NODE_MATCH || onk == NodeKind::NODE_BLOCK || onk == NodeKind::NODE_BINARY || onk == NodeKind::NODE_ASSIGNMENT || onk == NodeKind::NODE_CAST) {
                let osp = self.ast_ref().at_const(opw).span;
                self.errors.emit_span(
                    dc::CANNOT_TAKE_ADDRESS_TEMPORARY_VALUE_BIND,
                    osp,
                    format("cannot take the address of a temporary value; bind it to a 'let' first"),
                );
            }
            return self.ast_mut().intern_type(
                Ty { kind: TYPE_REFERENCE, qualifier: qual as u8, as_data: TyAs { elem: opnd } },
            );
        }
        if op == TokenType::Question {
            if self.ghost_blk != 0 {
                self.errors.emit_span(
                    dc::GHOST_BLOCK_LEAVES,
                    sp,
                    format("an 'assert .. by' block cannot return: ghost code never runs"),
                );
            }
            if untyped(opnd) {
                return TYPE_NONE;
            }
            let os = self.strip(opnd);
            let mut oa = Tys8 {};
            let mut fa = Tys8 {};
            let nopt = self.prelude_instance_args_hit(os, self.ph_option, &mut oa[0], 2);
            let mut nres: i32 = -1;
            if nopt < 0 {
                nres = self.prelude_instance_args_hit(os, self.ph_result, &mut oa[0], 2);
            }
            if nopt < 0 && nres < 0 {
                self.errors.emit_span(
                    dc::REQUIRES_OPTION_RESULT_OPERAND,
                    sp,
                    format("'?' requires an Option or Result operand"),
                );
                self.errors.note(format("the operand must be an Option<T> or Result<T, E> value"));
                return TYPE_NONE;
            }
            let mut fnret: TypeId = TYPE_NONE;
            if self.icx.current_returns.len == 1 {
                let r0 = self.ast_ref().list(self.icx.current_returns)[0];
                fnret = self.resolve_type(self.ast_ref().slot_type_node(r0));
            }
            let mut frs = TYPE_NONE;
            if fnret != TYPE_NONE {
                frs = self.strip(fnret);
            }
            if nopt >= 0 {
                if self.prelude_instance_args_hit(frs, self.ph_option, &mut fa[0], 2) < 0 {
                    self.errors.emit_span(
                        dc::OPTION_REQUIRES_FUNCTION_RETURN_OPTION,
                        sp,
                        format("'?' on an Option requires the function to return an Option"),
                    );
                    self.errors.note(format("change the function return type or handle None explicitly"));
                }
                return oa[0];
            }
            if self.prelude_instance_args_hit(frs, self.ph_result, &mut fa[0], 2) < 0 {
                self.errors.emit_span(
                    dc::RESULT_REQUIRES_FUNCTION_RETURN_RESULT,
                    sp,
                    format("'?' on a Result requires the function to return a Result"),
                );
                self.errors.note(format("the function must return Result<_, E> with the same error type"));
            } else if oa[1] != fa[1] {
                let conv = self.tc_find_from_for(fa[1], oa[1]);
                if conv.node != NODE_NONE {
                    self.ast_mut().set_resolution_def(id, conv);
                } else {
                    let a1 = self.type_str(oa[1]);
                    let a2 = self.type_str(fa[1]);
                    self.errors.emit_span(
                        dc::ERROR_TYPE_DOES_NOT_MATCH_FUNCTION,
                        sp,
                        format(
                            "'?' error type '{}' does not match the function's error type '{}'",
                            a1.as_str(),
                            a2.as_str(),
                        ),
                    );
                }
            }
            return oa[0];
        }
        return opnd;
    }

    fn binary_numeric(
        self: &mut Self,
        id: NodeId,
        l0: TypeId,
        ln: NodeId,
        lk: u8,
        r0: TypeId,
        rn: NodeId,
        rk: u8,
        require_int: bool,
    ) TypeId {
        if untyped(l0) || untyped(r0) {
            return TYPE_NONE;
        }
        let mut l = l0;
        let mut r = r0;
        if self.type_at(r).kind == TypeKind::TYPE_NEVER {
            r = l;
        } else if self.type_at(l).kind == TypeKind::TYPE_NEVER {
            l = r;
        }
        let sp = self.ast_ref().at_const(id).span;
        let mut ok = self.is_numeric(l) && self.is_numeric(r);
        if require_int {
            ok = self.is_int(l) && self.is_int(r);
        }
        if !ok {
            let w = pick(require_int, "integer", "numeric");
            self.errors.emit_span(dc::OPERATOR_REQUIRES_OPERANDS, sp, format("operator requires {} operands", w));
            if self.type_at(self.strip(r)).kind == TypeKind::TYPE_SIMD {
                self.errors.note(format("the left operand is the vector type or its lane type"));
            }
            return TYPE_NONE;
        }
        if l == r {
            return l;
        }
        let la = pick(lk == 0 && self.tc_char_lit(ln), 3u8, lk);
        let ra = pick(rk == 0 && self.tc_char_lit(rn), 3u8, rk);
        if la != 0 && (ra == 0 || bt_widens(self.bt_of(l), self.bt_of(r))) {
            if !self.lit_adopt(ln, la, r) {
                self.err_mismatch(ln, r);
            }
            return r;
        }
        if ra != 0 {
            if !self.lit_adopt(rn, ra, l) {
                self.err_mismatch(rn, l);
            }
            return l;
        }
        if bt_widens(self.bt_of(l), self.bt_of(r)) {
            return r;
        }
        if bt_widens(self.bt_of(r), self.bt_of(l)) {
            return l;
        }
        self.err_mismatch(rn, l);
        return l;
    }

    fn check_ptr_arith(self: &mut Self, id: NodeId, l: TypeId, r: TypeId, handled: &mut bool) TypeId {
        *handled = false;
        if untyped(l) || untyped(r) {
            return TYPE_NONE;
        }
        let lp = self.type_at(l).kind == TypeKind::TYPE_POINTER;
        let rp = self.type_at(r).kind == TypeKind::TYPE_POINTER;
        if !lp && !rp {
            return TYPE_NONE;
        }
        *handled = true;
        let sp = self.ast_ref().at_const(id).span;
        if self.tc_needs_unsafe() {
            self.err_unsafe(sp, "raw pointer arithmetic");
        }
        let minus = self.ast_ref().at_const(id).as_binary().op == TokenType::Minus;
        if lp && rp {
            if minus && l == r {
                return Ast::builtin(BuiltinType::BT_ISIZE);
            }
            self.errors.emit_span(dc::INVALID_POINTER_ARITHMETIC, sp, format("invalid pointer arithmetic"));
            return TYPE_NONE;
        }
        if lp && self.is_int(r) {
            return l;
        }
        if rp && !minus && self.is_int(l) {
            return r;
        }
        self.errors.emit_span(
            dc::POINTER_ARITHMETIC_REQUIRES_INTEGER_OFFSET,
            sp,
            format("pointer arithmetic requires an integer offset"),
        );
        return TYPE_NONE;
    }

    fn tc_err_generic_op(self: &mut Self, id: NodeId, ty: TypeId, m: str, out: &mut TypeId) {
        let sp = self.ast_ref().at_const(id).span;
        let ts = self.type_str(ty);
        self.errors.emit_span(
            dc::TYPE_PARAMETER_HAS_NO_METHOD_OPERATOR,
            sp,
            format(
                "type parameter '{}' has no '{}' method for this operator (add a bound that provides it)",
                ts.as_str(),
                m,
            ),
        );
        *out = TYPE_NONE;
    }

    pub(module) fn tc_strip_refs(self: &Self, ty0: TypeId) TypeId {
        let mut t = ty0;
        while t != TYPE_NONE && self.type_at(t).kind == TypeKind::TYPE_REFERENCE {
            t = self.type_at(t).as_data.elem;
        }
        return t;
    }

    fn check_arith_overload(self: &mut Self, id: NodeId, l: TypeId, lk: u8, out: &mut TypeId) bool {
        let op = self.ast_ref().at_const(id).as_binary().op;
        let m = op.op_method();
        if m.len() == 0 {
            return false;
        }
        let ls = self.tc_strip_refs(l);
        if ls == TYPE_NONE || self.type_at(ls).kind == TypeKind::TYPE_POINTER {
            return false;
        }
        let lt = *self.type_at(ls);
        let right = self.ast_ref().at_const(id).as_data.binary.right;
        let rt0 = self.ast_ref().type_of(right);
        if rt0 != TYPE_NONE && self.type_at(rt0).kind == TypeKind::TYPE_NEVER {
            return false;
        }
        if lt.kind == TypeKind::TYPE_GENERIC {
            if !self.tc_bound_op_in(id, ls, m, right, true, out) && !self.tc_blanket_op(id, ls, m, right, out) && !self.tc_bound_op(
                id,
                ls,
                m,
                right,
                out,
            ) {
                self.tc_err_generic_op(id, ls, m, out);
            }
            return true;
        }
        if lt.kind == TypeKind::TYPE_BUILTIN {
            return self.tc_scalar_left_op(id, ls, lk, m, right, out);
        }
        if lt.kind != TypeKind::TYPE_STRUCT && lt.kind != TypeKind::TYPE_INSTANCE && !lt.is_vec() {
            return false;
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        *out = ls;
        if self.aggregate_decl(ls, &mut om, &mut od) {
            let mut md = self.find_method_cstr(om, od, m);
            if md.node != NODE_NONE && !self.tc_blanket_admits(md, ls) {
                md = DefId { module: 0, node: NODE_NONE };
            }
            if md.node != NODE_NONE {
                let mut rt = Tys8 {};
                let mut rl = Lits8 {};
                rt[0] = self.ast_ref().type_of(right);
                let rk = self.tc_lit_kind(right);
                if rk != 0 {
                    rt[0] = TYPE_NONE;
                    rl[0] = rk;
                }
                let mut tie = false;
                let osp = self.ast_ref().at_const(id).span;
                md = self.tc_pick_by_args(om, od, osp, m, ls, md, &rt[0], &rl[0], 1, true, &mut tie);
                self.ast_mut().op_method.insert(id, md.module as u64 << 32 | md.node as u64);
            }
            if md.node == NODE_NONE {
                md = self.find_default_method_cstr(om, od, m);
                if md.node != NODE_NONE {
                    self.ast_mut().op_method.insert(id, md.module as u64 << 32 | md.node as u64);
                }
            }
            if md.node == NODE_NONE {
                let sp = self.ast_ref().at_const(id).span;
                let ty = self.type_str(ls);
                self.errors.emit_span(
                    dc::HAS_NO_METHOD_OPERATOR,
                    sp,
                    format("'{}' has no '{}' method for this operator", ty.as_str(), m),
                );
                *out = TYPE_NONE;
            } else {
                self.tc_finish_op(id, ls, md, right, lt.kind == TypeKind::TYPE_SIMD, out);
            }
        }
        return true;
    }

    fn tc_finish_op(self: &mut Self, id: NodeId, ls: TypeId, md: DefId, right: NodeId, is_simd: bool, out: &mut TypeId) {
        if !self.method_extend_bounds_hold(ls, md) {
            self.err_method_extend_bounds(self.ast_ref().at_const(id).span, ls, md);
            *out = TYPE_NONE;
            return;
        }
        let mut ka = Tys8 {};
        let kn = self.tc_op_keyed_args(md, ls, right, &mut ka);
        self.tc_record_op_keyed(id, md, &mut ka, kn);
        if right != NODE_NONE {
            let p1 = self.tc_keyed_sub(md, &ka, kn, self.tc_method_param(ls, md, 1));
            if !self.operand_fits_param(p1, right) {
                self.err_mismatch(right, p1);
                let rt = self.ast_ref().type_of(right);
                if is_simd && rt != TYPE_NONE && self.type_at(rt).kind != TypeKind::TYPE_SIMD {
                    self.errors.note(format("the right operand is the vector type or its lane type"));
                }
            }
        }
        let ret = self.tc_keyed_sub(md, &ka, kn, self.tc_method_ret(ls, md));
        if ret != TYPE_NONE {
            *out = ret;
        }
    }

    fn tc_scalar_left_op(self: &mut Self, id: NodeId, ls: TypeId, lk: u8, m: str, right: NodeId, out: &mut TypeId) bool {
        let rs = self.tc_strip_refs(self.ast_ref().type_of(right));
        if untyped(rs) {
            return false;
        }
        let rt = *self.type_at(rs);
        if rt.kind == TypeKind::TYPE_BUILTIN || rt.kind == TypeKind::TYPE_POINTER || rt.kind == TypeKind::TYPE_GENERIC {
            return false;
        }
        let mut md = DefId { module: 0, node: NODE_NONE };
        let mut ty = ls;
        let mut hits: u32 = 0;
        for b in BuiltinType::BT_I8 as u8..BuiltinType::BT_F64 as u8 + 1 {
            let bt = b as BuiltinType;
            if lk == 0 && bt != self.bt_of(ls) || lk == 1 && !bt_is_int(bt) || lk == 2 && !bt_is_float(bt) {
                continue;
            }
            let c = self.tc_scalar_op_fit(bt, m, rs, right);
            if c.node != NODE_NONE {
                md = c;
                ty = Ast::builtin(bt);
                hits += 1;
            }
        }
        if hits == 0 {
            return false;
        }
        let sp = self.ast_ref().at_const(id).span;
        if hits > 1 {
            self.errors.emit_span(
                dc::LITERAL_S_TYPE_AMBIGUOUS_TYPES_PROVIDE,
                sp,
                format("the literal's type is ambiguous: {} types provide '{}' for this right operand", hits, m),
            );
            self.errors.note(format("give the literal a type suffix"));
            *out = TYPE_NONE;
            return true;
        }
        if lk != 0 {
            let _ = self.lit_adopt(self.ast_ref().at_const(id).as_data.binary.left, lk, ty);
        }
        if !self.method_extend_bounds_hold(ty, md) {
            self.err_method_extend_bounds(sp, ty, md);
            *out = TYPE_NONE;
            return true;
        }
        self.ast_mut().op_method.insert(id, md.module as u64 << 32 | md.node as u64);
        let mut ka = Tys8 {};
        let kn = self.tc_op_keyed_args(md, ty, self.ast_ref().at_const(id).as_data.binary.right, &mut ka);
        self.tc_record_op_keyed(id, md, &mut ka, kn);
        *out = self.tc_keyed_sub(md, &ka, kn, self.tc_method_ret(ty, md));
        return true;
    }

    fn tc_op_keyed_args(self: &mut Self, md: DefId, recv: TypeId, right: NodeId, ka: &mut Tys8) i32 {
        let ext = self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND);
        if ext == NODE_NONE || !self.tc_ext_keyed(md.module, ext) {
            return -1;
        }
        let kn = self.tc_ext_bind(md.module, ext, recv, ka);
        if kn < 0 || right == NODE_NONE {
            return kn;
        }
        let mut p1 = self.tc_method_param(recv, md, 1);
        let v = self.ast_ref().type_of(right);
        if p1 != TYPE_NONE && self.type_at(p1).kind == TypeKind::TYPE_REFERENCE && v != TYPE_NONE && self.type_at(v).kind != TypeKind::TYPE_REFERENCE {
            p1 = self.type_at(p1).as_data.elem;
        }
        let mut pa = Tys8 {};
        let mut va = Tys8 {};
        pa[0] = p1;
        va[0] = v;
        self.tc_solve_open(md.module, ext, ka, kn, pa.as_slice()[0..1], va.as_slice()[0..1]);
        return kn;
    }

    fn tc_keyed_sub(self: &mut Self, md: DefId, ka: &Tys8, kn: i32, t: TypeId) TypeId {
        if kn <= 0 || t == TYPE_NONE {
            return t;
        }
        let gens = self.mod_ast_ref(md.module).ext(self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND)).extend_def.generics;
        let mut ps = Defs8 {};
        let mut pa = Tys8 {};
        let mut n: i32 = 0;
        for i in 0..kn {
            if ka[i as usize] != TYPE_NONE {
                ps[n as usize] = DefId { module: md.module, node: self.mod_ast_ref(md.module).list(gens)[i as usize] };
                pa[n as usize] = ka[i as usize];
                n += 1;
            }
        }
        return self.subst_type(t, &ps[0], &pa[0], n);
    }

    fn tc_record_op_keyed(self: &mut Self, id: NodeId, md: DefId, ka: &mut Tys8, kn: i32) {
        if kn < 0 {
            return;
        }
        let gens = self.mod_ast_ref(md.module).ext(self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND)).extend_def.generics;
        for i in 0..kn {
            if ka[i as usize] == TYPE_NONE {
                self.err_unresolved_generic(
                    self.ast_ref().at_const(id).span,
                    md.module,
                    self.mod_ast_ref(md.module).list(gens)[i as usize],
                );
                ka[i as usize] = TYPE_ERROR;
            }
        }
        self.ast_mut().set_type_args(id, ka.as_slice()[0..kn as usize]);
    }

    pub(module) fn tc_blanket_method(self: &mut Self, recv: TypeId, name: str) DefId {
        return self.tc_blanket_iface_method(recv, DefId { module: 0, node: NODE_NONE }, name);
    }

    pub(module) fn tc_blanket_iface_method(self: &mut Self, recv: TypeId, iface: DefId, name: str) DefId {
        let _ = self.ext_begin(self.cur_module(), NODE_NONE);
        for i in 0..self.ext_blankets.len() {
            let h = self.ext_blankets[i];
            if iface.node != NODE_NONE {
                let hr = self.tc_ext_iface(h.m, h.node);
                if hr.module != iface.module || hr.node != iface.node {
                    continue;
                }
            }
            let md = self.tc_ext_method(DefId { module: h.m, node: h.node }, name);
            let mut ka = Tys8 {};
            if md.node != NODE_NONE && self.tc_ext_bind(h.m, h.node, recv, &mut ka) >= 0 {
                self.tc_mark_method_used(md);
                return md;
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    pub(module) fn tc_blanket_satisfies(self: &mut Self, ty: TypeId, iface: DefId, wa: []TypeId) bool {
        let _ = self.ext_begin(self.cur_module(), NODE_NONE);
        for i in 0..self.ext_blankets.len() {
            let h = self.ext_blankets[i];
            let hr = self.tc_ext_iface(h.m, h.node);
            if hr.module != iface.module || hr.node != iface.node {
                continue;
            }
            let mut ka = Tys8 {};
            let kn = self.tc_ext_bind(h.m, h.node, ty, &mut ka);
            if kn >= 0 && (wa.len() == 0 || self.tc_conf_args_match(h.m, h.node, iface, &mut ka, kn, ty, wa) && self.ext_bounds_hold(
                h.m,
                h.node,
                &ka,
                kn,
                0,
            )) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn tc_note_blanket_conf(self: &mut Self, iface: DefId) {
        if iface.node == NODE_NONE {
            return;
        }
        let _ = self.ext_begin(self.cur_module(), NODE_NONE);
        for i in 0..self.ext_blankets.len() {
            let h = self.ext_blankets[i];
            let hr = self.tc_ext_iface(h.m, h.node);
            if hr.module == iface.module && hr.node == iface.node {
                self.note_decl_site(
                    "a generic conformance to it requires these bounds",
                    DefId { module: h.m, node: h.node },
                );
                return;
            }
        }
    }

    pub(module) fn tc_blanket_named(self: &mut Self, name: str) DefId {
        let _ = self.ext_begin(self.cur_module(), NODE_NONE);
        for i in 0..self.ext_blankets.len() {
            let h = self.ext_blankets[i];
            let md = self.tc_ext_method(DefId { module: h.m, node: h.node }, name);
            if md.node != NODE_NONE {
                return md;
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    fn tc_blanket_op(self: &mut Self, id: NodeId, ls: TypeId, m: str, right: NodeId, out: &mut TypeId) bool {
        let _ = self.ext_begin(self.cur_module(), NODE_NONE);
        for i in 0..self.ext_blankets.len() {
            let h = self.ext_blankets[i];
            let md = self.tc_ext_method(DefId { module: h.m, node: h.node }, m);
            if md.node == NODE_NONE {
                continue;
            }
            let mut ka = Tys8 {};
            let kn = self.tc_op_keyed_args(md, ls, right, &mut ka);
            if kn < 0 {
                continue;
            }
            let p1 = self.tc_keyed_sub(md, &ka, kn, self.tc_method_param(ls, md, 1));
            let pe = if p1 != TYPE_NONE && self.type_at(p1).kind == TypeKind::TYPE_REFERENCE {
                self.type_at(p1).as_data.elem
            } else {
                p1
            };
            if right != NODE_NONE && (p1 == TYPE_NONE || !self.compatible_in(pe, right, true)) {
                continue;
            }
            self.tc_mark_method_used(md);
            self.ast_mut().op_method.insert(id, md.module as u64 << 32 | md.node as u64);
            self.tc_record_op_keyed(id, md, &mut ka, kn);
            *out = self.tc_keyed_sub(md, &ka, kn, self.tc_method_ret(ls, md));
            return true;
        }
        return false;
    }

    fn tc_scalar_op_fit(self: &mut Self, bt: BuiltinType, m: str, rs: TypeId, right: NodeId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let core = self.pkg().core_module;
        let decl = self.pkg().builtin_decl(bt);
        if decl == NODE_NONE {
            return none;
        }
        let ty = Ast::builtin(bt);
        let mut md = self.find_method_cstr(core, decl, m);
        if md.node == NODE_NONE {
            return none;
        }
        let mut rt = Tys8 {};
        let rl = Lits8 {};
        rt[0] = rs;
        let mut tie = false;
        md = self.tc_pick_by_args(core, decl, tok::Span::empty(), m, ty, md, &rt[0], &rl[0], 1, false, &mut tie);
        let mut ka = Tys8 {};
        let kn = self.tc_op_keyed_args(md, ty, right, &mut ka);
        let p1 = self.tc_keyed_sub(md, &ka, kn, self.tc_method_param(ty, md, 1));
        let pe = if p1 != TYPE_NONE && self.type_at(p1).kind == TypeKind::TYPE_REFERENCE {
            self.type_at(p1).as_data.elem
        } else {
            p1
        };
        if tie || p1 == TYPE_NONE || !self.compatible_in(pe, right, true) {
            return none;
        }
        return md;
    }

    pub(module) fn tc_bound_op(self: &mut Self, id: NodeId, ls: TypeId, m: str, right: NodeId, out: &mut TypeId) bool {
        return self.tc_bound_op_in(id, ls, m, right, false, out);
    }

    fn tc_bound_op_in(self: &mut Self, id: NodeId, ls: TypeId, m: str, right: NodeId, need_fit: bool, out: &mut TypeId) bool {
        let lt = *self.type_at(ls);
        let mut bs = BoundArr8 {};
        let nb = self.collect_param_bounds_full(lt.module, lt.as_data.decl, &mut bs);
        let mut md = DefId { module: 0, node: NODE_NONE };
        let mut disp = TYPE_NONE;
        let mut sp = Defs8 {};
        let mut sa = Tys8 {};
        let mut ns: i32 = 0;
        let mut fit_any = false;
        for b in 0..nb {
            let mb = self.find_interface_method(bs[b as usize].iface.module, bs[b as usize].iface.node, m, 0);
            if mb.node == NODE_NONE {
                continue;
            }
            let mi = DefId { module: mb.module, node: self.enclosing(mb.module, mb.node, NodeKind::NODE_INTERFACE) };
            let mut ga = Tys8 {};
            let gn = self.tc_super_args(
                bs[b as usize].iface,
                bs[b as usize].args.as_slice()[0..bs[b as usize].n as usize],
                ls,
                mi,
                &mut ga,
                0,
            );
            if gn < 0 || gn > 7 {
                continue;
            }
            let mut cp = Defs8 {};
            let mut ca = Tys8 {};
            cp[0] = mi;
            ca[0] = ls;
            let mut cn: i32 = 1;
            while cn - 1 < gn {
                let gid = self.tc_gen_slot(mi, (cn - 1) as u32);
                if gid == NODE_NONE {
                    break;
                }
                cp[cn as usize] = DefId { module: mi.module, node: gid };
                ca[cn as usize] = ga[(cn - 1) as usize];
                cn += 1;
            }
            let mut fits = right == NODE_NONE;
            if !fits {
                let ps = self.mod_ast_ref(mb.module).ext(mb.node).function.params;
                if ps.len > 1 {
                    let p1 = self.subst_type(
                        self.node_type_in(mb.module, self.mod_ast_ref(mb.module).list(ps)[1]),
                        &cp[0],
                        &ca[0],
                        cn,
                    );
                    let py = *self.type_at(p1);
                    fits = self.compatible_in(p1, right, true) || py.kind == TypeKind::TYPE_REFERENCE && self.compatible_in(
                        py.as_data.elem,
                        right,
                        true,
                    );
                }
            }
            if md.node == NODE_NONE || fits {
                md = mb;
                sp = cp;
                sa = ca;
                ns = cn;
                disp = pick(
                    gn > 0,
                    self.ast_mut().intern_dyn(
                        mi.module,
                        mi.node,
                        ga.as_slice()[0..gn as usize],
                        TypeQualifier::TYPE_QUAL_NONE as u8,
                    ),
                    TYPE_NONE,
                );
            }
            if fits {
                fit_any = true;
                break;
            }
        }
        if md.node == NODE_NONE || need_fit && !fit_any {
            return false;
        }
        self.ast_mut().op_method.insert(id, md.module as u64 << 32 | md.node as u64);
        if disp != TYPE_NONE {
            self.ast_mut().set_bound_call(id, disp);
        }
        if right != NODE_NONE && self.mod_ast_ref(md.module).ext(md.node).function.params.len > 1 {
            let p1 = self.subst_type(
                self.node_type_in(
                    md.module,
                    self.mod_ast_ref(md.module).list(self.mod_ast_ref(md.module).ext(md.node).function.params)[1],
                ),
                &sp[0],
                &sa[0],
                ns,
            );
            if !self.operand_fits_param(p1, right) {
                self.err_mismatch(right, p1);
            }
        }
        *out = Ast::builtin(BuiltinType::BT_VOID);
        if self.mod_ast_ref(md.module).ext(md.node).function.returns.len == 1 {
            *out = self.subst_type(
                self.node_type_in(
                    md.module,
                    self.mod_ast_ref(md.module).list(self.mod_ast_ref(md.module).ext(md.node).function.returns)[0],
                ),
                &sp[0],
                &sa[0],
                ns,
            );
        }
        return true;
    }

    fn check_unary_overload(self: &mut Self, id: NodeId, opnd: TypeId, name: str, out: &mut TypeId) bool {
        let os = self.tc_strip_refs(opnd);
        if os == TYPE_NONE {
            return false;
        }
        let ot = *self.type_at(os);
        if ot.kind == TypeKind::TYPE_GENERIC {
            if !self.tc_bound_op(id, os, name, NODE_NONE, out) {
                self.tc_err_generic_op(id, os, name, out);
            }
            return true;
        }
        if ot.kind != TypeKind::TYPE_STRUCT && ot.kind != TypeKind::TYPE_INSTANCE && !ot.is_vec() {
            return false;
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        *out = os;
        if self.aggregate_decl(os, &mut om, &mut od) {
            let md = self.tc_op_method_cstr(om, od, name);
            if md.node == NODE_NONE {
                let sp = self.ast_ref().at_const(id).span;
                let ty = self.type_str(os);
                self.errors.emit_span(
                    dc::TYPE_HAS_NO_METHOD_OPERATOR,
                    sp,
                    format("type '{}' has no '{}' method for this operator", ty.as_str(), name),
                );
                *out = TYPE_NONE;
                return true;
            }
            if !self.method_extend_bounds_hold(os, md) {
                self.err_method_extend_bounds(self.ast_ref().at_const(id).span, os, md);
                *out = TYPE_NONE;
                return true;
            }
            self.ast_mut().op_method.insert(id, md.module as u64 << 32 | md.node as u64);
            self.tc_finish_op(id, os, md, NODE_NONE, false, out);
        }
        return true;
    }

    pub(module) fn check_binary(self: &mut Self, id: NodeId, expected: TypeId) TypeId {
        let base = self.bin_spine.len();
        let mut n = id;
        while self.ast_ref().at_const(n).kind == NodeKind::NODE_BINARY {
            self.bin_spine.push(n);
            n = self.ast_ref().at_const(n).as_data.binary.left;
        }
        let mut k = self.tc_lit_kind(n);
        let mut top = self.bin_spine.len();
        while k != 0 && top > base {
            let bk = self.tc_lit_step(*self.bin_spine.at(top - 1), k);
            if bk == 0 {
                break;
            }
            k = bk;
            top -= 1;
        }
        let mut l = TYPE_NONE;
        let mut r0 = TYPE_NONE;
        let mut rdone = false;
        if top < self.bin_spine.len() {
            let unit = *self.bin_spine.at(top);
            while self.bin_spine.len() > top {
                let _ = self.bin_spine.pop();
            }
            if top == base {
                return self.tc_lit_arith(id, k, expected);
            }
            l = self.tc_lit_arith(unit, k, TYPE_NONE);
        } else if self.tc_bin_adopts(*self.bin_spine.at(top - 1), n) {
            r0 = self.check_expr(self.ast_ref().at_const(*self.bin_spine.at(top - 1)).as_data.binary.right);
            rdone = true;
            l = self.check_expr_w(n, pick(self.tc_num_builtin(r0), r0, TYPE_NONE));
        } else if self.tc_spine_takes(base, n, expected) {
            l = self.check_expr_w(n, expected);
            if k != 0 && self.lit_adopt(n, k, expected) {
                l = expected;
                k = 0;
            }
        } else {
            l = self.check_expr(n);
        }
        let mut lk = k;
        while self.bin_spine.len() > base {
            let b = self.bin_spine.pop().unwrap();
            l = self.check_binary_ops(b, l, lk, r0, rdone);
            rdone = false;
            lk = 0;
            self.ast_mut().set_type(b, l);
        }
        return l;
    }

    fn tc_bin_adopts(self: &mut Self, b: NodeId, ln: NodeId) bool {
        let bd = self.ast_ref().at_const(b).as_binary();
        if bd.op == TokenType::AmpersandAmpersand || bd.op == TokenType::PipePipe || bd.op == TokenType::Implies {
            return false;
        }
        return bd.left == ln && self.tc_lit_kind(bd.right) == 0 && self.tc_needs_want(ln, true);
    }

    fn tc_spine_takes(self: &mut Self, base: usize, n: NodeId, expected: TypeId) bool {
        if !self.tc_num_builtin(expected) || !self.tc_lits_adopt(n, TYPE_NONE, true) {
            return false;
        }
        for j in base..self.bin_spine.len() {
            let bd = self.ast_ref().at_const(*self.bin_spine.at(j)).as_binary();
            if lit_arith_op(bd.op) == 0 || self.tc_lit_kind(bd.right) == 0 && !self.tc_lits_adopt(
                bd.right,
                TYPE_NONE,
                true,
            ) {
                return false;
            }
        }
        return true;
    }

    fn tc_num_builtin(self: &mut Self, t: TypeId) bool {
        return t != TYPE_NONE && self.type_at(t).kind == TypeKind::TYPE_BUILTIN && self.is_numeric(t);
    }

    // Typecheck binary operators given already-checked left operand `l0` (`lk` literal kind) and
    // optionally pre-checked right operand `r0` (`rdone`). Propagates expected literal types across
    // operands, resolves built-in scalar/SIMD/pointer arithmetic and comparisons, and falls back to
    // user-defined operator interface methods (`Add`, `Eq`, `Ord`, etc.) in `Ast.op_method`.
    fn check_binary_ops(self: &mut Self, id: NodeId, l0: TypeId, lk: u8, r0: TypeId, rdone: bool) TypeId {
        let bd = self.ast_ref().at_const(id).as_binary();
        let mut l = self.tc_unpat(bd.left, l0);
        let ln = bd.left;
        let rn = bd.right;
        let op = bd.op;
        let logic = op == TokenType::AmpersandAmpersand || op == TokenType::PipePipe || op == TokenType::Implies;
        let rlk = pick(logic, 0u8, self.tc_lit_kind(rn));
        let rk = self.ast_ref().at_const(rn).kind;
        let mut rwant = TYPE_NONE;
        if (rk == NodeKind::NODE_LITERAL || rk == NodeKind::NODE_UNARY) && !logic {
            let mut wbits: i64 = 0;
            if self.tc_wide_target(l, &mut wbits) != 0 {
                rwant = l;
            }
        }
        if rwant == TYPE_NONE && l != TYPE_NONE && (rlk == 1 && self.is_int(l) || rlk == 2 && bt_is_float(self.bt_of(l))) {
            rwant = l;
        }
        let eq = op == TokenType::EqualEqual || op == TokenType::BangEqual;
        if eq && l != TYPE_NONE && self.tc_bare_generic_variant(rn) {
            rwant = self.strip(l);
        }
        let mut lv = false;
        let skip = logic && self.tc_fold_bool(ln, &mut lv) && lv == (op == TokenType::PipePipe);
        self.ct_dead += skip as u32;
        if rwant == TYPE_NONE && lk == 0 && !logic && self.tc_num_builtin(l) && (rk == NodeKind::NODE_IF || rk == NodeKind::NODE_MATCH || rk == NodeKind::NODE_BLOCK || self.tc_needs_want(
            rn,
            true,
        )) {
            rwant = l;
        }
        let r = self.tc_unpat(
            rn,
            if rdone {
                r0
            } else {
                self.check_expr_w(rn, rwant)
            },
        );
        if !logic && rlk == 0 && l != TYPE_NONE && r != l && self.tc_num_builtin(r) && self.tc_value_adopt(ln, r) {
            l = r;
        }
        self.ct_dead -= skip as u32;
        if eq {
            self.tc_profile_check(ln, rn);
            self.tc_profile_check(rn, ln);
        }
        let sp = self.ast_ref().at_const(id).span;
        if op == TokenType::Plus || op == TokenType::Minus {
            let mut ov: TypeId = TYPE_NONE;
            if self.check_arith_overload(id, l, lk, &mut ov) {
                return ov;
            }
            let mut handled = false;
            let pt = self.check_ptr_arith(id, l, r, &mut handled);
            if handled {
                return pt;
            }
            return self.binary_numeric(id, l, ln, lk, r, rn, rlk, false);
        }
        if op == TokenType::Star || op == TokenType::Slash || op == TokenType::Percent {
            let mut ov: TypeId = TYPE_NONE;
            if self.check_arith_overload(id, l, lk, &mut ov) {
                return ov;
            }
            return self.binary_numeric(id, l, ln, lk, r, rn, rlk, false);
        }
        if op == TokenType::Ampersand || op == TokenType::Pipe || op == TokenType::Caret || op == TokenType::LeftShift || op == TokenType::RightShift {
            let mut ov: TypeId = TYPE_NONE;
            if self.check_arith_overload(id, l, lk, &mut ov) {
                return ov;
            }
            return self.binary_numeric(id, l, ln, lk, r, rn, rlk, true);
        }
        if logic {
            if op == TokenType::Implies && self.ghost == 0 {
                self.errors.emit_span(dc::SPEC_SYNTAX_OUTSIDE_GHOST, sp, format("'==>' is valid only in ghost code"));
                self.errors.note(
                    format("ghost code: a 'spec fn', a 'lemma', a contract clause, an 'assert .. by' block"),
                );
            }
            let lb = untyped(l) || self.is_bool(l) || self.type_at(l).kind == TypeKind::TYPE_NEVER;
            let rb = untyped(r) || self.is_bool(r) || self.type_at(r).kind == TypeKind::TYPE_NEVER;
            if !lb || !rb {
                self.errors.emit_span(
                    dc::LOGICAL_OPERATOR_REQUIRES_BOOL_OPERANDS,
                    sp,
                    format("logical operator requires 'bool' operands"),
                );
            }
            return Ast::builtin(BuiltinType::BT_BOOL);
        }
        let ord = op == TokenType::LessThan || op == TokenType::LessThanEqual || op == TokenType::GreaterThan || op == TokenType::GreaterThanEqual;
        let lnn = self.ast_ref().at_const(ln);
        if lnn.kind == NodeKind::NODE_LITERAL && lnn.as_literal().token_type == TokenType::Null && r != TYPE_NONE {
            let mut rs = r;
            while self.type_at(rs).kind == TypeKind::TYPE_REFERENCE {
                rs = self.type_at(rs).as_data.elem;
            }
            let rk = self.type_at(rs).kind;
            if rk == TypeKind::TYPE_STRUCT || rk == TypeKind::TYPE_INSTANCE {
                let ty = self.type_str(rs);
                self.errors.emit_span(
                    dc::CANNOT_COMPARE_NULL_VALUE_NOT_POINTER,
                    sp,
                    format("cannot compare '{}' with 'null' (it is a value, not a pointer)", ty.as_str()),
                );
                return Ast::builtin(BuiltinType::BT_BOOL);
            }
        }
        let ls = self.tc_strip_refs(l);
        let rstrip = self.tc_strip_refs(r);
        let lptr = ls != TYPE_NONE && self.type_at(ls).kind == TypeKind::TYPE_POINTER;
        let rptr = rstrip != TYPE_NONE && self.type_at(rstrip).kind == TypeKind::TYPE_POINTER;
        if lptr != rptr && (lptr && r != rstrip || rptr && l != ls) {
            self.errors.emit_span(
                dc::CANNOT_COMPARE_RAW_POINTER_REFERENCE_POINTERS,
                sp,
                format(
                    "cannot compare a raw pointer with a reference (pointers compare by address, references by value)",
                ),
            );
            self.errors.note(
                format(
                    "cast the reference with 'as' to compare addresses, or dereference the pointer to compare values",
                ),
            );
            return Ast::builtin(BuiltinType::BT_BOOL);
        }
        if lptr {
            if l != TYPE_NONE && r != TYPE_NONE && l != r && !self.compatible(l, rn) && !self.compatible(r, ln) {
                self.err_mismatch(rn, l);
            }
            return Ast::builtin(BuiltinType::BT_BOOL);
        }
        let ls_enum = ls != TYPE_NONE && self.type_at(ls).kind == TypeKind::TYPE_ENUM;
        let mut native_enum = false;
        let lsk = pick(ls == TYPE_NONE, TypeKind::TYPE_ERROR, self.type_at(ls).kind);
        if self.ghost != 0 && eq && ls != TYPE_NONE && !untyped(ls) && (lsk == TypeKind::TYPE_ARRAY || lsk == TypeKind::TYPE_GENERIC || lsk == TypeKind::TYPE_STRUCT || lsk == TypeKind::TYPE_INSTANCE) && !self.tc_has_eq(
            ls,
        ) {
            if rstrip != TYPE_NONE && !untyped(rstrip) && ls != rstrip && !self.compatible(ls, rn) {
                self.err_mismatch(rn, ls);
            }
            if self.run_clause != 0 {
                self.tc_not_checkable(sp, "compares values of a type without 'eq'");
            }
            return Ast::builtin(BuiltinType::BT_BOOL);
        }
        if lsk == TypeKind::TYPE_SIMD || lsk == TypeKind::TYPE_ARRAY {
            let ty = self.type_str(ls);
            self.errors.emit_span(
                dc::DOES_NOT_IMPLEMENT_COMPARE,
                sp,
                format(
                    "`{}` does not implement `{}`; compare {}",
                    ty.as_str(),
                    pick(ord, "Ord", "Eq"),
                    pick(lsk == TypeKind::TYPE_SIMD, "lanes", "elements"),
                ),
            );
            return Ast::builtin(BuiltinType::BT_BOOL);
        }
        if ls != TYPE_NONE && (self.type_at(ls).kind == TypeKind::TYPE_STRUCT || self.type_at(ls).kind == TypeKind::TYPE_INSTANCE || ls_enum || self.type_at(
            ls,
        ).is_vec()) {
            let mut om: ModuleId = 0;
            let mut od = NODE_NONE;
            if self.aggregate_decl(ls, &mut om, &mut od) {
                let mm = pick(ord, "cmp", "eq");
                let rnn = self.ast_ref().at_const(rn);
                if !ls_enum && rnn.kind == NodeKind::NODE_LITERAL && rnn.as_literal().token_type == TokenType::Null {
                    let ty = self.type_str(ls);
                    self.errors.emit_span(
                        dc::CANNOT_COMPARE_NULL_VALUE_NOT_POINTER,
                        sp,
                        format("cannot compare '{}' with 'null' (it is a value, not a pointer)", ty.as_str()),
                    );
                    return Ast::builtin(BuiltinType::BT_BOOL);
                }
                let mut md = self.find_method_cstr(om, od, mm);
                if md.node == NODE_NONE {
                    md = self.find_default_method_cstr(om, od, mm);
                }
                if md.node == NODE_NONE && ls_enum {
                    native_enum = true;
                } else if md.node == NODE_NONE {
                    let ty = self.type_str(ls);
                    let iface = pick(ord, "Ord", "Eq");
                    self.errors.emit_span(
                        dc::HAS_NO_METHOD_OPERATOR_IMPLEMENT,
                        sp,
                        format("'{}' has no '{}' method for this operator (implement {})", ty.as_str(), mm, iface),
                    );
                    self.errors.note(format("operator overloads are resolved through interface-style methods"));
                } else if !self.tc_op_result_ok(ls, md, ord) {
                    let ty = self.type_str(ls);
                    self.errors.emit_span(
                        dc::HAS_NO_METHOD_OPERATOR_IMPLEMENT,
                        sp,
                        format(
                            "'{}' has no '{}' method for this operator (implement {}): its '{}' does not return '{}'",
                            ty.as_str(),
                            mm,
                            pick(ord, "Ord", "Eq"),
                            mm,
                            pick(ord, "i32", "bool"),
                        ),
                    );
                } else if !self.method_extend_bounds_hold(ls, md) {
                    self.err_method_extend_bounds(sp, ls, md);
                } else {
                    let p1 = self.tc_method_param(ls, md, 1);
                    if !self.operand_fits_param(p1, rn) {
                        self.err_mismatch(rn, p1);
                    }
                    if !self.type_at(ls).is_vec() {
                        self.ast_mut().op_method.insert(id, md.module as u64 << 32 | md.node as u64);
                        let mut ka = Tys8 {};
                        let kn = self.tc_op_keyed_args(md, ls, rn, &mut ka);
                        self.tc_record_op_keyed(id, md, &mut ka, kn);
                    }
                }
            }
            if !native_enum {
                return Ast::builtin(BuiltinType::BT_BOOL);
            }
        }
        if ls != TYPE_NONE && self.type_at(ls).kind == TypeKind::TYPE_GENERIC {
            let gy = *self.type_at(ls);
            let mm = pick(ord, "cmp", "eq");
            if !self.tc_param_bound_provides(gy.module, gy.as_data.decl, mm) {
                let iface = pick(ord, "Ord", "Eq");
                self.errors.emit_span(
                    dc::TYPE_PARAMETER_HAS_NO_METHOD_OPERATOR,
                    sp,
                    format("type parameter has no '{}' method for this operator (add a `{}` bound)", mm, iface),
                );
            }
            return Ast::builtin(BuiltinType::BT_BOOL);
        }
        if ls != TYPE_NONE && rstrip != TYPE_NONE && ls != rstrip && !self.compatible(ls, rn) && !self.compatible(
            rstrip,
            ln,
        ) {
            self.err_mismatch(rn, ls);
        }
        return Ast::builtin(BuiltinType::BT_BOOL);
    }

    fn tc_add_node(self: &mut Self, n: Node) NodeId {
        let nid = self.ast_mut().add(n);
        self.ast_mut().grow_sidetables();
        return nid;
    }
    pub(module) fn tc_ident(self: &mut Self, span: tok::Span) NodeId {
        return self.tc_add_node(
            Node {
                kind: NODE_IDENTIFIER,
                span: span,
                as_data: NodeAs { name: NameData { text: span, is_mutable: false } },
            },
        );
    }
    fn tc_local_use(self: &mut Self, span: tok::Span, letn: NodeId) NodeId {
        let u = self.tc_ident(span);
        let m = self.ast_ref().module;
        self.ast_mut().seed_resolution(u, DefId { module: m, node: letn });
        return u;
    }
    fn tc_ref_of(self: &mut Self, operand: NodeId, mutable: bool) NodeId {
        return self.tc_add_node(
            Node {
                kind: NODE_UNARY,
                span: self.ast_ref().at_const(operand).span,
                as_data: NodeAs {
                    unary: UnaryData {
                        op: Ampersand,
                        operand: operand,
                        qualifier: if mutable {
                            TYPE_QUAL_MUT
                        } else {
                            TYPE_QUAL_NONE
                        },
                    },
                },
            },
        );
    }
    fn tc_deref_of(self: &mut Self, operand: NodeId) NodeId {
        return self.tc_add_node(
            Node {
                kind: NODE_UNARY,
                span: self.ast_ref().at_const(operand).span,
                as_data: NodeAs { unary: UnaryData { op: Star, operand: operand, qualifier: TYPE_QUAL_NONE } },
            },
        );
    }
    fn tc_expr_stmt(self: &mut Self, value: NodeId, span: tok::Span) NodeId {
        return self.tc_add_node(
            Node {
                kind: NODE_EXPRESSION_STATEMENT,
                span: span,
                as_data: NodeAs { single: SingleData { value: value } },
            },
        );
    }
    fn tc_lit(self: &mut Self, from: u32, to: u32, tt2: TokenType, seg: bool) NodeId {
        return self.tc_add_node(
            Node {
                kind: NODE_LITERAL,
                span: tok::Span { start: from, end: to },
                as_data: NodeAs {
                    literal: LiteralData { raw: tok::Span { start: from, end: to }, token_type: tt2, seg: seg },
                },
            },
        );
    }
    fn fmt_open(self: &mut Self, kw: tok::Span, mutable: bool) NodeId {
        let newc = self.tc_shim_call("sugar_fmt_new", kw, null, 0);
        let letf = self.tc_add_node(
            Node {
                kind: NODE_LET,
                span: kw,
                as_data: NodeAs {
                    let_stmt: LetData { name: self.tc_ident(kw), ty: NODE_NONE, value: newc, is_mutable: mutable },
                },
            },
        );
        self.ast_mut().push(letf);
        return letf;
    }

    fn pw_open(self: &mut Self, kw: tok::Span, is_err: bool) NodeId {
        let newc = self.tc_shim_call(pick(is_err, "sugar_pw_new_err", "sugar_pw_new_out"), kw, null, 0);
        let letf = self.tc_add_node(
            Node {
                kind: NODE_LET,
                span: kw,
                as_data: NodeAs {
                    let_stmt: LetData { name: self.tc_ident(kw), ty: NODE_NONE, value: newc, is_mutable: true },
                },
            },
        );
        self.ast_mut().push(letf);
        return letf;
    }

    fn fmt_open_ref(self: &mut Self, kw: tok::Span, rref: NodeId) NodeId {
        let letf = self.tc_add_node(
            Node {
                kind: NODE_LET,
                span: kw,
                as_data: NodeAs {
                    let_stmt: LetData { name: self.tc_ident(kw), ty: NODE_NONE, value: rref, is_mutable: false },
                },
            },
        );
        self.ast_mut().push(letf);
        return letf;
    }

    fn fmt_close(self: &mut Self, id: NodeId, mark: u32, tail: NodeId) TypeId {
        if tail != NODE_NONE {
            self.ast_mut().push(tail);
        }
        let stmts = self.ast_mut().commit(mark);
        self.ast_mut().at(id).kind = NODE_BLOCK;
        self.ast_mut().at(id).as_data = NodeAs { block: BlockData { statements: stmts } };
        let nw = self.errors.warns.len();
        let nf = self.errors.fixes.len();
        let r = self.check_expr(id);
        self.errors.warns.truncate(nw);
        self.errors.fixes.truncate(nf);
        return r;
    }

    fn tc_shim_call(self: &mut Self, name: str, span: tok::Span, sa: *const NodeId, n: u32) NodeId {
        let h = self.pkg().prelude_lookup(name, false);
        let callee = self.tc_ident(span);
        self.ast_mut().seed_resolution(callee, DefId { module: h.mid, node: h.node });
        let mark = self.ast_ref().mark();
        for i in 0..n {
            self.ast_mut().push(unsafe sa[i as usize]);
        }
        let cargs = self.ast_mut().commit(mark);
        return self.tc_add_node(
            Node { kind: NODE_CALL, span: span, as_data: NodeAs { call: CallData { callee: callee, args: cargs } } },
        );
    }
    fn tc_fmt_call(self: &mut Self, shim: str, kw: tok::Span, first: NodeId, v: NodeId, extra: NodeId) NodeId {
        let mut sa = Nodes8 {};
        let mut n: u32 = 0;
        if first != NODE_NONE {
            sa[0] = first;
            n = 1;
        }
        if v != NODE_NONE {
            sa[n as usize] = v;
            n = n + 1;
        }
        if extra != NODE_NONE {
            sa[n as usize] = extra;
            n = n + 1;
        }
        return self.tc_shim_call(shim, kw, &sa[0], n);
    }
    fn tc_fmt_dst(self: &mut Self, letf: NodeId, kw: tok::Span, direct_ref: bool) NodeId {
        let u = self.tc_local_use(kw, letf);
        if direct_ref {
            return self.tc_ref_of(self.tc_deref_of(u), true);
        }
        return self.tc_ref_of(u, true);
    }
    fn tc_fmt_push(self: &mut Self, letf: NodeId, kw: tok::Span, shim: str, v: NodeId, extra: NodeId, direct_ref: bool) {
        let dst = self.tc_fmt_dst(letf, kw, direct_ref);
        let call = self.tc_fmt_call(shim, kw, dst, v, extra);
        let stmt = self.tc_expr_stmt(call, kw);
        self.ast_mut().push(stmt);
    }
    fn tc_pw_push(self: &mut Self, letf: NodeId, kw: tok::Span, shim: str, v: NodeId, extra: NodeId) {
        let wref = self.tc_ref_of(self.tc_local_use(kw, letf), true);
        let call = self.tc_fmt_call(shim, kw, wref, v, extra);
        let stmt = self.tc_expr_stmt(call, kw);
        self.ast_mut().push(stmt);
    }
    fn tc_fmt_arg_may_alias(self: &Self, id: NodeId, name: str, depth: u32) bool {
        if id == NODE_NONE {
            return false;
        }
        if depth > 64 {
            return true;
        }
        let n = *self.ast_ref().at_const(id);
        switch n.kind {
            NODE_IDENTIFIER => {
                let sp = n.as_data.name.text;
                return diag::span_str(self.source, sp.start, sp.end) == name;
            },
            NODE_UNARY => {
                let op = n.as_unary().op;
                if op == TokenType::Unsafe || op == TokenType::Star {
                    return true;
                }
                return self.tc_fmt_arg_may_alias(n.as_data.unary.operand, name, depth + 1);
            },
            NODE_CLOSURE => {
                return true;
            },
            NODE_MEMBER => {
                let md = n.as_member();
                return self.tc_fmt_arg_may_alias(md.member, name, depth + 1) || self.tc_fmt_arg_may_alias(
                    md.object,
                    name,
                    depth + 1,
                ) || self.tc_fmt_list_may_alias(md.targs, name, depth + 1);
            },
            NODE_CALL => {
                let cd = n.as_data.call;
                return self.tc_fmt_arg_may_alias(cd.callee, name, depth + 1) || self.tc_fmt_list_may_alias(
                    cd.args,
                    name,
                    depth + 1,
                );
            },
            NODE_BINARY | NODE_ASSIGNMENT => {
                let bd = n.as_binary();
                return self.tc_fmt_arg_may_alias(bd.left, name, depth + 1) || self.tc_fmt_arg_may_alias(
                    bd.right,
                    name,
                    depth + 1,
                );
            },
            NODE_INDEX => {
                let ix = n.as_data.index;
                return self.tc_fmt_arg_may_alias(ix.object, name, depth + 1) || self.tc_fmt_arg_may_alias(
                    ix.index,
                    name,
                    depth + 1,
                );
            },
            NODE_CAST => {
                return self.tc_fmt_arg_may_alias(n.as_data.cast.expression, name, depth + 1);
            },
            NODE_GENERIC_SPECIALIZATION => {
                return self.tc_fmt_arg_may_alias(n.as_data.specialization.expression, name, depth + 1);
            },
            NODE_RANGE => {
                let pr = n.as_pattern_range();
                return self.tc_fmt_arg_may_alias(pr.start, name, depth + 1) || self.tc_fmt_arg_may_alias(
                    pr.end,
                    name,
                    depth + 1,
                );
            },
            NODE_BLOCK | NODE_INTERP | NODE_SELECT => {
                return self.tc_fmt_list_may_alias(n.as_data.block.statements, name, depth + 1);
            },
            NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_OLD | NODE_LAUNCH => {
                return self.tc_fmt_arg_may_alias(n.as_data.single.value, name, depth + 1);
            },
            NODE_LET => {
                return self.tc_fmt_arg_may_alias(n.as_data.let_stmt.value, name, depth + 1);
            },
            NODE_IF => {
                let fi = n.as_data.if_stmt;
                return self.tc_fmt_arg_may_alias(fi.condition, name, depth + 1) || self.tc_fmt_arg_may_alias(
                    fi.then_branch,
                    name,
                    depth + 1,
                ) || self.tc_fmt_arg_may_alias(fi.else_branch, name, depth + 1);
            },
            NODE_MATCH => {
                let mx = n.as_data.match_expr;
                return self.tc_fmt_arg_may_alias(mx.value, name, depth + 1) || self.tc_fmt_list_may_alias(
                    mx.arms,
                    name,
                    depth + 1,
                );
            },
            NODE_MATCH_ARM => {
                let ma = n.as_data.match_arm;
                return self.tc_fmt_arg_may_alias(ma.guard, name, depth + 1) || self.tc_fmt_arg_may_alias(
                    ma.body,
                    name,
                    depth + 1,
                );
            },
            NODE_ARRAY_LITERAL | NODE_TUPLE => {
                return self.tc_fmt_list_may_alias(n.as_data.array_literal.elements, name, depth + 1);
            },
            NODE_STRUCT_INITIALIZER => {
                let si = n.as_data.struct_initializer;
                return self.tc_fmt_list_may_alias(si.fields, name, depth + 1) || si.base != NODE_NONE && self.tc_fmt_arg_may_alias(
                    si.base,
                    name,
                    depth + 1,
                );
            },
            NODE_FIELD_INITIALIZER => {
                return self.tc_fmt_arg_may_alias(n.as_data.field_initializer.value, name, depth + 1);
            },
            NODE_LITERAL => {
                return false;
            },
            _ => {
                return true;
            },
        }
    }
    fn tc_fmt_list_may_alias(self: &Self, list: NodeList, name: str, depth: u32) bool {
        let items = self.ast_ref().list(list);
        for i in 0..items.len() {
            if self.tc_fmt_arg_may_alias(items[i], name, depth + 1) {
                return true;
            }
        }
        return false;
    }
    fn tc_fmt_into_direct(self: &Self, recv: NodeId, args: NodeList) bool {
        let rty = self.ast_ref().type_of(recv);
        if untyped(rty) {
            return false;
        }
        let rk = self.type_at(rty).kind;
        if rk == TypeKind::TYPE_POINTER {
            return false;
        }
        if rk == TypeKind::TYPE_REFERENCE && self.type_at(self.type_at(rty).as_data.elem).kind == TypeKind::TYPE_REFERENCE {
            return false;
        }
        let mut cur = recv;
        while cur != NODE_NONE && self.ast_ref().at_const(cur).kind == NodeKind::NODE_MEMBER && !self.ast_ref().at_const(
            cur,
        ).as_member().path {
            cur = self.ast_ref().at_const(cur).as_member().object;
        }
        if cur == NODE_NONE || self.ast_ref().at_const(cur).kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let rd = self.ast_ref().resolution_def(cur);
        if rd.module != self.cur_module() || rd.node == NODE_NONE {
            return false;
        }
        let dk = self.ast_ref().at_const(rd.node).kind;
        if dk != NodeKind::NODE_LET && dk != NodeKind::NODE_PARAMETER && dk != NodeKind::NODE_PATTERN_NAME && dk != NodeKind::NODE_FOR {
            return false;
        }
        let sp = self.ast_ref().at_const(cur).as_data.name.text;
        let rname = diag::span_str(self.source, sp.start, sp.end);
        for i in 1..args.len {
            let aid = self.ast_ref().list(args)[i as usize];
            if self.tc_fmt_arg_may_alias(aid, rname, 0) {
                return false;
            }
        }
        return true;
    }

    // Validate one `format`/`print`/`println` placeholder argument `argid` against its parsed format
    // specifier (`sty`, precision, width, fill, align) and confirm `Format` conformance when required.
    fn tc_fmt_arg(
        self: &mut Self,
        letf: NodeId,
        kw: tok::Span,
        argid: NodeId,
        sty: u8,
        prec_s: u32,
        prec_e: u32,
        width_s: u32,
        width_e: u32,
        fill_s: u32,
        fill_e: u32,
        align: u8,
        mt: bool,
        pw: bool,
        direct_ref: bool,
    ) bool {
        let at = self.ast_ref().type_of(argid);
        let y = *self.type_at(at);
        let asp = self.ast_ref().at_const(argid).span;
        let b = if y.kind == TypeKind::TYPE_BUILTIN {
            y.builtin()
        } else {
            BuiltinType::BT_COUNT
        };
        let prec_seen = prec_e > prec_s;
        if prec_seen && !(b == BuiltinType::BT_F32 || b == BuiltinType::BT_F64) {
            self.errors.emit_span(
                dc::PRECISION_REQUIRES_FLOAT_ARGUMENT,
                asp,
                format("{}", "`{:.N}` precision requires a float argument"),
            );
            return false;
        }
        let signed = b as u8 >= BuiltinType::BT_I8 as u8 && b as u8 <= BuiltinType::BT_ISIZE as u8;
        let unsig = b as u8 >= BuiltinType::BT_U8 as u8 && b as u8 <= BuiltinType::BT_USIZE as u8;
        let mut shim: str = "";
        let mut varg = argid;
        let mut extra = NODE_NONE;
        if sty != 0 as u8 {
            if sty == b'b' {
                if b == BuiltinType::BT_I8 || b == BuiltinType::BT_U8 {
                    shim = "sugar_fmt_bin8_in";
                } else if b == BuiltinType::BT_I16 || b == BuiltinType::BT_U16 {
                    shim = "sugar_fmt_bin16_in";
                } else if b == BuiltinType::BT_I32 || b == BuiltinType::BT_U32 {
                    shim = "sugar_fmt_bin32_in";
                } else if b == BuiltinType::BT_I64 {
                    shim = "sugar_fmt_bin64i_in";
                } else if b == BuiltinType::BT_U64 {
                    shim = "sugar_fmt_bin64u_in";
                } else if b == BuiltinType::BT_ISIZE {
                    shim = "sugar_fmt_bin_is_in";
                } else if b == BuiltinType::BT_USIZE {
                    shim = "sugar_fmt_bin_us_in";
                } else if b == BuiltinType::BT_CHAR {
                    shim = "sugar_fmt_bin_c_in";
                }
            } else if b == BuiltinType::BT_ISIZE {
                shim = pick(sty == b'X', "sugar_fmt_hex_is_up_in", "sugar_fmt_hex_is_in");
            } else if b == BuiltinType::BT_USIZE {
                shim = pick(sty == b'X', "sugar_fmt_hex_us_up_in", "sugar_fmt_hex_us_in");
            } else if signed {
                shim = pick(sty == b'X', "sugar_fmt_hex_i_up_in", "sugar_fmt_hex_i_in");
            } else if unsig {
                shim = pick(sty == b'X', "sugar_fmt_hex_u_up_in", "sugar_fmt_hex_u_in");
            } else if b == BuiltinType::BT_CHAR {
                shim = pick(sty == b'X', "sugar_fmt_hex_c_up_in", "sugar_fmt_hex_c_in");
            }
            if shim.len() == 0 {
                self.errors.emit_span(
                    dc::FORMATS_REQUIRE_INTEGER_ARGUMENT,
                    asp,
                    format("{}", "`{:x}`/`{:X}`/`{:b}` formats require an integer argument"),
                );
                return false;
            }
        } else if prec_seen {
            shim = "sugar_fmt_f64_prec_in";
            extra = self.tc_lit(prec_s, prec_e, TokenType::IntegerLiteral, false);
        } else if b != BuiltinType::BT_COUNT {
            shim = if b == BuiltinType::BT_BOOL {
                "sugar_fmt_bool_in"
            } else if b == BuiltinType::BT_CHAR {
                "sugar_fmt_char_in"
            } else if b == BuiltinType::BT_ISIZE {
                "sugar_fmt_isize_in"
            } else if b == BuiltinType::BT_USIZE {
                "sugar_fmt_usize_in"
            } else if signed {
                "sugar_fmt_i64_in"
            } else if unsig {
                "sugar_fmt_u64_in"
            } else if b == BuiltinType::BT_F32 || b == BuiltinType::BT_F64 {
                "sugar_fmt_f64_in"
            } else {
                ""
            };
            if shim.len() == 0 {
                return self.tc_fmt_unformattable(asp);
            }
        } else if at == self.prelude_str_type() {
            shim = "sugar_fmt_str_in";
        } else {
            let mut vt = at;
            let mut rd: u32 = 0;
            while self.type_at(vt).kind == TypeKind::TYPE_REFERENCE {
                vt = self.type_at(vt).as_data.elem;
                rd = rd + 1;
            }
            let vy = *self.type_at(vt);
            if rd == 0 && vy.kind == TypeKind::TYPE_INSTANCE {
                let ii = *self.ast_ref().instance(vy.as_data.inst);
                let sh = self.ph_string;
                let gh = self.ph_global;
                if ii.decl == sh.node && ii.module == sh.mid && ii.n == 1 && ii.args[0] == self.named_type_of(
                    gh.mid,
                    gh.node,
                ) {
                    if self.is_place(argid) {
                        shim = "sugar_fmt_string_in";
                        varg = self.tc_ref_of(argid, false);
                    } else {
                        shim = "sugar_fmt_owned_in";
                    }
                }
            }
            if shim.len() == 0 {
                if vy.kind == TypeKind::TYPE_STRUCT || vy.kind == TypeKind::TYPE_ENUM || vy.kind == TypeKind::TYPE_INSTANCE || vy.kind == TypeKind::TYPE_GENERIC {
                    if rd == 0 && !self.is_place(argid) {
                        shim = "sugar_fmt_val_owned_in";
                    } else {
                        shim = "sugar_fmt_val_in";
                        if rd == 0 {
                            varg = self.tc_ref_of(argid, false);
                        } else {
                            let mut k: u32 = 1;
                            while k < rd {
                                varg = self.tc_deref_of(varg);
                                k = k + 1;
                            }
                        }
                    }
                } else {
                    return self.tc_fmt_unformattable(asp);
                }
            }
        }
        if width_e > width_s {
            let aidx: u8 = if align == b'<' {
                0
            } else if align == b'^' {
                2
            } else if align == b'>' || self.is_numeric(at) {
                1
            } else {
                0
            };
            let wlit = self.tc_lit(width_s, width_e, TokenType::IntegerLiteral, false);
            let flit = self.tc_lit(fill_s, fill_e, TokenType::RawStringLiteral, true);
            if pw {
                let mut dshim: str = "";
                if shim == "sugar_fmt_str_in" {
                    dshim = if aidx == 0 {
                        "sugar_pw_pad_str_l"
                    } else if aidx == 2 {
                        "sugar_pw_pad_str_c"
                    } else {
                        "sugar_pw_pad_str_r"
                    };
                } else if shim == "sugar_fmt_string_in" {
                    dshim = if aidx == 0 {
                        "sugar_pw_pad_string_l"
                    } else if aidx == 2 {
                        "sugar_pw_pad_string_c"
                    } else {
                        "sugar_pw_pad_string_r"
                    };
                } else if shim == "sugar_fmt_owned_in" {
                    dshim = if aidx == 0 {
                        "sugar_pw_pad_owned_l"
                    } else if aidx == 2 {
                        "sugar_pw_pad_owned_c"
                    } else {
                        "sugar_pw_pad_owned_r"
                    };
                } else if shim == "sugar_fmt_val_in" {
                    dshim = if aidx == 0 {
                        "sugar_pw_pad_val_l"
                    } else if aidx == 2 {
                        "sugar_pw_pad_val_c"
                    } else {
                        "sugar_pw_pad_val_r"
                    };
                } else if shim == "sugar_fmt_val_owned_in" {
                    dshim = if aidx == 0 {
                        "sugar_pw_pad_val_owned_l"
                    } else if aidx == 2 {
                        "sugar_pw_pad_val_owned_c"
                    } else {
                        "sugar_pw_pad_val_owned_r"
                    };
                }
                if dshim.len() != 0 {
                    let mut pa = Nodes8 {};
                    pa[0] = self.tc_ref_of(self.tc_local_use(kw, letf), true);
                    pa[1] = varg;
                    pa[2] = wlit;
                    pa[3] = flit;
                    let pc = self.tc_shim_call(dshim, kw, &pa[0], 4);
                    let stmt = self.tc_expr_stmt(pc, kw);
                    self.ast_mut().push(stmt);
                } else if shim == "sugar_fmt_f64_prec_in" {
                    let pshim = if aidx == 0 {
                        "sugar_pw_pad_f64_prec_l"
                    } else if aidx == 2 {
                        "sugar_pw_pad_f64_prec_c"
                    } else {
                        "sugar_pw_pad_f64_prec_r"
                    };
                    let mut pa = Nodes8 {};
                    pa[0] = self.tc_ref_of(self.tc_local_use(kw, letf), true);
                    pa[1] = varg;
                    pa[2] = extra;
                    pa[3] = wlit;
                    pa[4] = flit;
                    let pc = self.tc_shim_call(pshim, kw, &pa[0], 5);
                    let stmt = self.tc_expr_stmt(pc, kw);
                    self.ast_mut().push(stmt);
                } else {
                    let mref = self.tc_ref_of(self.tc_local_use(kw, letf), true);
                    let mlet = self.tc_fmt_let(
                        kw,
                        self.tc_fmt_call("sugar_pw_pad_mark", kw, mref, NODE_NONE, NODE_NONE),
                    );
                    self.tc_pw_push(letf, kw, Self::tc_pw_shim_name(shim), varg, extra);
                    let pshim = if aidx == 0 {
                        "sugar_pw_pad_l_at"
                    } else if aidx == 2 {
                        "sugar_pw_pad_c_at"
                    } else {
                        "sugar_pw_pad_r_at"
                    };
                    let mut pa = Nodes8 {};
                    pa[0] = self.tc_ref_of(self.tc_local_use(kw, letf), true);
                    pa[1] = self.tc_local_use(kw, mlet);
                    pa[2] = wlit;
                    pa[3] = flit;
                    let pc = self.tc_shim_call(pshim, kw, &pa[0], 4);
                    let stmt = self.tc_expr_stmt(pc, kw);
                    self.ast_mut().push(stmt);
                }
            } else if shim == "sugar_fmt_str_in" {
                let pshim = if aidx == 0 {
                    "sugar_fmt_pad_str_l_in"
                } else if aidx == 2 {
                    "sugar_fmt_pad_str_c_in"
                } else {
                    "sugar_fmt_pad_str_r_in"
                };
                let mut pa = Nodes8 {};
                pa[0] = self.tc_fmt_dst(letf, kw, direct_ref);
                pa[1] = varg;
                pa[2] = wlit;
                pa[3] = flit;
                let pc = self.tc_shim_call(pshim, kw, &pa[0], 4);
                let stmt = self.tc_expr_stmt(pc, kw);
                self.ast_mut().push(stmt);
            } else {
                let mref = self.tc_fmt_dst(letf, kw, direct_ref);
                let mlet = self.tc_fmt_let(kw, self.tc_fmt_call("sugar_fmt_mark", kw, mref, NODE_NONE, NODE_NONE));
                self.tc_fmt_push(letf, kw, shim, varg, extra, direct_ref);
                let pshim = if aidx == 0 {
                    "sugar_fmt_pad_l_at"
                } else if aidx == 2 {
                    "sugar_fmt_pad_c_at"
                } else {
                    "sugar_fmt_pad_r_at"
                };
                let mut pa = Nodes8 {};
                pa[0] = self.tc_fmt_dst(letf, kw, direct_ref);
                pa[1] = self.tc_local_use(kw, mlet);
                pa[2] = wlit;
                pa[3] = flit;
                let pc = self.tc_shim_call(pshim, kw, &pa[0], 4);
                let stmt = self.tc_expr_stmt(pc, kw);
                self.ast_mut().push(stmt);
            }
        } else if pw {
            self.tc_pw_push(letf, kw, Self::tc_pw_shim_name(shim), varg, extra);
        } else if mt && (shim == "sugar_fmt_str_in" || shim == "sugar_fmt_char_in" || shim == "sugar_fmt_string_in" || shim == "sugar_fmt_owned_in" || shim == "sugar_fmt_val_in" || shim == "sugar_fmt_val_owned_in") {
            let plet = self.fmt_open(kw, true);
            self.tc_fmt_push(plet, kw, shim, varg, extra, false);
            let mut pa = Nodes8 {};
            pa[0] = self.tc_fmt_dst(letf, kw, direct_ref);
            pa[1] = self.tc_local_use(kw, plet);
            let pc = self.tc_shim_call("sugar_mt_splice_in", kw, &pa[0], 2);
            let stmt = self.tc_expr_stmt(pc, kw);
            self.ast_mut().push(stmt);
        } else {
            self.tc_fmt_push(letf, kw, shim, varg, extra, direct_ref);
        }
        return true;
    }

    const fn tc_pw_shim_name(shim: str) str {
        if shim == "sugar_fmt_str_in" {
            return "sugar_pw_str";
        }
        if shim == "sugar_fmt_string_in" {
            return "sugar_pw_string";
        }
        if shim == "sugar_fmt_owned_in" {
            return "sugar_pw_owned";
        }
        if shim == "sugar_fmt_i64_in" {
            return "sugar_pw_i64";
        }
        if shim == "sugar_fmt_u64_in" {
            return "sugar_pw_u64";
        }
        if shim == "sugar_fmt_isize_in" {
            return "sugar_pw_isize";
        }
        if shim == "sugar_fmt_usize_in" {
            return "sugar_pw_usize";
        }
        if shim == "sugar_fmt_f64_in" {
            return "sugar_pw_f64";
        }
        if shim == "sugar_fmt_f64_prec_in" {
            return "sugar_pw_f64_prec";
        }
        if shim == "sugar_fmt_bool_in" {
            return "sugar_pw_bool";
        }
        if shim == "sugar_fmt_char_in" {
            return "sugar_pw_char";
        }
        if shim == "sugar_fmt_hex_i_in" {
            return "sugar_pw_hex_i";
        }
        if shim == "sugar_fmt_hex_i_up_in" {
            return "sugar_pw_hex_i_up";
        }
        if shim == "sugar_fmt_hex_u_in" {
            return "sugar_pw_hex_u";
        }
        if shim == "sugar_fmt_hex_u_up_in" {
            return "sugar_pw_hex_u_up";
        }
        if shim == "sugar_fmt_hex_c_in" {
            return "sugar_pw_hex_c";
        }
        if shim == "sugar_fmt_hex_c_up_in" {
            return "sugar_pw_hex_c_up";
        }
        if shim == "sugar_fmt_hex_is_in" {
            return "sugar_pw_hex_is";
        }
        if shim == "sugar_fmt_hex_is_up_in" {
            return "sugar_pw_hex_is_up";
        }
        if shim == "sugar_fmt_hex_us_in" {
            return "sugar_pw_hex_us";
        }
        if shim == "sugar_fmt_hex_us_up_in" {
            return "sugar_pw_hex_us_up";
        }
        if shim == "sugar_fmt_bin8_in" {
            return "sugar_pw_bin8";
        }
        if shim == "sugar_fmt_bin16_in" {
            return "sugar_pw_bin16";
        }
        if shim == "sugar_fmt_bin32_in" {
            return "sugar_pw_bin32";
        }
        if shim == "sugar_fmt_bin64i_in" {
            return "sugar_pw_bin64i";
        }
        if shim == "sugar_fmt_bin64u_in" {
            return "sugar_pw_bin64u";
        }
        if shim == "sugar_fmt_bin_c_in" {
            return "sugar_pw_bin_c";
        }
        if shim == "sugar_fmt_bin_is_in" {
            return "sugar_pw_bin_is";
        }
        if shim == "sugar_fmt_bin_us_in" {
            return "sugar_pw_bin_us";
        }
        if shim == "sugar_fmt_val_owned_in" {
            return "sugar_pw_val_owned";
        }
        return "sugar_pw_val";
    }

    fn tc_fmt_let(self: &mut Self, kw: tok::Span, val: NodeId) NodeId {
        let l = self.tc_add_node(
            Node {
                kind: NODE_LET,
                span: kw,
                as_data: NodeAs {
                    let_stmt: LetData { name: self.tc_ident(kw), ty: NODE_NONE, value: val, is_mutable: false },
                },
            },
        );
        self.ast_mut().push(l);
        return l;
    }

    fn tc_fmt_unformattable(self: &mut Self, asp: tok::Span) bool {
        self.errors.emit_span(
            dc::ARGUMENT_NOT_DIRECTLY_FORMATTABLE_CALL_FMT,
            asp,
            format("{}", "argument is not directly formattable (call its .fmt())"),
        );
        self.errors.note(format("implement Format for this type or pass a value that already formats directly"));
        return false;
    }

    // Typecheck a built-in string formatting call (`format`, `print`, `println`, `eprint`, `eprintln`,
    // `panic`), parsing the compile-time format string literal and validating every `{...}` hole
    // against positional arguments via `tc_fmt_arg`.
    pub(module) fn tc_check_format_p(self: &mut Self, id: NodeId, pkind: u32) TypeId {
        let sh = self.ph_string;
        let gh = self.ph_global;
        let mut sa = Tys8 {};
        sa[0] = self.named_type_of(gh.mid, gh.node);
        let sret = self.ast_mut().intern_instance(sh.mid, sh.node, sa.as_slice()[0..1]);
        self.ast_mut().set_type(id, sret);
        let sp = self.ast_ref().at_const(id).span;
        let args = self.ast_ref().at_const(id).as_data.call.args;
        let mut is_raw = false;
        let mut ok_lit = false;
        if args.len > 0 {
            let a0 = self.ast_ref().list(args)[0];
            if self.ast_ref().at_const(a0).kind == NodeKind::NODE_LITERAL {
                let t0 = self.ast_ref().at_const(a0).as_literal().token_type;
                is_raw = t0 == TokenType::MatchertextLiteral;
                ok_lit = t0 == TokenType::StringLiteral || is_raw;
            }
        }
        if !ok_lit {
            self.errors.emit_span(
                dc::FORMAT_STRING_MUST_STRING_LITERAL,
                sp,
                format("format string must be a string literal"),
            );
            self.errors.note(format("format strings are parsed at compile time so placeholders can be checked"));
            return sret;
        }
        let ne0 = self.errors.errors.len();
        for i in 1..args.len {
            if untyped(self.check_expr(self.ast_ref().list(args)[i as usize])) {
                return sret;
            }
        }
        if self.errors.errors.len() != ne0 {
            return sret;
        }
        let a0 = self.ast_ref().list(args)[0];
        let rawsp = self.ast_ref().at_const(a0).as_data.literal.raw;
        let src = self.source;
        let content = if is_raw {
            tc_mt_content(src, rawsp)
        } else {
            tok::Span { start: rawsp.start + 1, end: rawsp.end - 1 }
        };
        let mut kw = self.ast_ref().at_const(self.ast_ref().at_const(id).as_data.call.callee).span;
        if pkind == 5 {
            let mm = self.ast_ref().at_const(self.ast_ref().at_const(id).as_data.call.callee).as_data.member.member;
            kw = self.ast_ref().at_const(mm).span;
        }
        let seg_tt = pick(is_raw, TokenType::RawStringLiteral, TokenType::StringLiteral);
        let mark = self.ast_ref().mark();
        let endc = content.end;
        // Fast path for zero-argument literal print/println/eprint/eprintln: bypass `String`
        // formatting buffer construction when the format string has no `{...}` placeholders.
        if args.len == 1 && pkind >= 1 && pkind <= 4 {
            let mut has_ph = false;
            let mut has_nul = false;
            let mut si = content.start;
            while si < endc {
                let c = src[si as usize];
                if !is_raw && c == b'\\' && si + 1 < endc {
                    let nx = src[(si + 1) as usize];
                    if nx == b'0' {
                        has_nul = true;
                    } else if nx == b'x' && si + 3 < endc && src[(si + 2) as usize] == b'0' && src[(si + 3) as usize] == b'0' {
                        has_nul = true;
                    } else if nx == b'u' && si + 2 < endc && src[(si + 2) as usize] == b'{' {
                        let mut k = si + 3;
                        let mut all_zero = k < endc && src[k as usize] != b'}';
                        while k < endc && src[k as usize] != b'}' {
                            if src[k as usize] != b'0' {
                                all_zero = false;
                            }
                            k = k + 1;
                        }
                        if all_zero {
                            has_nul = true;
                        }
                    }
                    si = si + 2;
                    continue;
                }
                if c == 0 {
                    has_nul = true;
                }
                if (c == b'{' || c == b'}') && si + 1 < endc && src[(si + 1) as usize] == c {
                    si = si + 2;
                    continue;
                }
                if c == b'{' {
                    let mut j = si + 1;
                    if j < endc && src[j as usize] == b':' {
                        j = j + 1;
                        if j + 1 < endc && (src[(j + 1) as usize] == b'<' || src[(j + 1) as usize] == b'>' || src[(j + 1) as usize] == b'^') && src[j as usize] != b'}' {
                            j = j + 2;
                        } else if j < endc && (src[j as usize] == b'<' || src[j as usize] == b'>' || src[j as usize] == b'^') {
                            j = j + 1;
                        }
                        if j < endc && src[j as usize] == b'0' {
                            j = j + 1;
                        }
                        while j < endc && src[j as usize] >= b'0' && src[j as usize] <= b'9' {
                            j = j + 1;
                        }
                        if j < endc && src[j as usize] == b'.' {
                            j = j + 1;
                            while j < endc && src[j as usize] >= b'0' && src[j as usize] <= b'9' {
                                j = j + 1;
                            }
                        }
                        if j < endc && (src[j as usize] == b'x' || src[j as usize] == b'X' || src[j as usize] == b'b') {
                            j = j + 1;
                        }
                    }
                    if j < endc && src[j as usize] == b'}' {
                        has_ph = true;
                        break;
                    }
                }
                si = si + 1;
            }
            if !has_ph {
                let sl = self.tc_lit(content.start, endc, seg_tt, true);
                let mut shim_lit: str = "sugar_print_str";
                if pkind == 2 {
                    shim_lit = pick(has_nul, "sugar_println_str", "sugar_println_cstr");
                } else if pkind == 3 {
                    shim_lit = "sugar_eprint_str";
                } else if pkind == 4 {
                    shim_lit = "sugar_eprintln_str";
                }
                let mut sa_lit = Nodes8 {};
                sa_lit[0] = sl;
                let pcall = self.tc_shim_call(shim_lit, kw, &sa_lit[0], 1);
                return self.fmt_close(id, mark, self.tc_expr_stmt(pcall, kw));
            }
        }
        let use_pw = pkind >= 1 && pkind <= 4;
        let mut direct_ref = false;
        let letf = if use_pw {
            self.pw_open(kw, pkind == 3 || pkind == 4)
        } else if pkind == 5 {
            let recv = self.ast_ref().at_const(self.ast_ref().at_const(id).as_data.call.callee).as_data.member.object;
            if self.tc_fmt_into_direct(recv, args) {
                direct_ref = true;
                let rvt = self.type_at(self.ast_ref().type_of(recv)).kind;
                let rref = if rvt == TypeKind::TYPE_REFERENCE {
                    self.tc_ref_of(self.tc_deref_of(recv), true)
                } else {
                    self.tc_add_node(
                        Node {
                            kind: NODE_UNARY,
                            span: kw,
                            as_data: NodeAs {
                                unary: UnaryData { op: Ampersand, operand: recv, qualifier: TYPE_QUAL_MUT },
                            },
                        },
                    )
                };
                self.fmt_open_ref(kw, rref)
            } else {
                self.fmt_open(kw, content.start < content.end)
            }
        } else {
            self.fmt_open(kw, content.start < content.end)
        };
        let mut i = content.start;
        let mut seg = i;
        let mut ai: u32 = 1;
        let mut bad = false;
        while i < endc {
            let c = src[i as usize];
            if (c == b'{' || c == b'}') && i + 1 < endc && src[(i + 1) as usize] == c {
                i = i + 2;
                continue;
            }
            if c == b'{' {
                let mut fill_s = i;
                let mut fill_e = i;
                let mut align: u8 = 0;
                let mut width_s = i;
                let mut width_e = i;
                let mut prec_s = i;
                let mut prec_e = i;
                let mut sty: u8 = 0;
                let mut j = i + 1;
                if j < endc && src[j as usize] == b':' {
                    j = j + 1;
                    if j + 1 < endc && (src[(j + 1) as usize] == b'<' || src[(j + 1) as usize] == b'>' || src[(j + 1) as usize] == b'^') && src[j as usize] != b'}' {
                        fill_s = j;
                        fill_e = j + 1;
                        align = src[(j + 1) as usize];
                        j = j + 2;
                    } else if j < endc && (src[j as usize] == b'<' || src[j as usize] == b'>' || src[j as usize] == b'^') {
                        align = src[j as usize];
                        j = j + 1;
                    }
                    if j < endc && src[j as usize] == b'0' && fill_e == fill_s {
                        fill_s = j;
                        fill_e = j + 1;
                        j = j + 1;
                    }
                    width_s = j;
                    while j < endc && src[j as usize] >= b'0' && src[j as usize] <= b'9' {
                        j = j + 1;
                    }
                    width_e = j;
                    if j < endc && src[j as usize] == b'.' {
                        j = j + 1;
                        prec_s = j;
                        while j < endc && src[j as usize] >= b'0' && src[j as usize] <= b'9' {
                            j = j + 1;
                        }
                        prec_e = j;
                    }
                    if j < endc && (src[j as usize] == b'x' || src[j as usize] == b'X' || src[j as usize] == b'b') {
                        sty = src[j as usize];
                        j = j + 1;
                    }
                }
                if j < endc && src[j as usize] == b'}' {
                    if i > seg {
                        let sl = self.tc_lit(seg, i, seg_tt, true);
                        if use_pw {
                            self.tc_pw_push(letf, kw, "sugar_pw_str", sl, NODE_NONE);
                        } else {
                            self.tc_fmt_push(letf, kw, "sugar_fmt_lit_in", sl, NODE_NONE, direct_ref);
                        }
                    }
                    if ai >= args.len {
                        self.errors.emit_span(
                            dc::MORE_PLACEHOLDERS_THAN_ARGUMENTS,
                            sp,
                            format("{}", "more `{}` placeholders than arguments"),
                        );
                        self.errors.note(
                            format(
                                "{}",
                                "add an argument for each placeholder or escape literal braces as '{{' and '}}'",
                            ),
                        );
                        bad = true;
                        break;
                    }
                    let argid = self.ast_ref().list(args)[ai as usize];
                    if !self.tc_fmt_arg(
                        letf,
                        kw,
                        argid,
                        sty,
                        prec_s,
                        prec_e,
                        width_s,
                        width_e,
                        fill_s,
                        fill_e,
                        align,
                        false,
                        use_pw,
                        direct_ref,
                    ) {
                        bad = true;
                        break;
                    }
                    ai = ai + 1;
                    i = j + 1;
                    seg = i;
                    continue;
                }
            }
            i = i + 1;
        }
        if !bad && ai < args.len {
            self.errors.emit_span(
                dc::MORE_ARGUMENTS_THAN_PLACEHOLDERS,
                sp,
                format("{}", "more arguments than `{}` placeholders"),
            );
            self.errors.note(format("{}", "remove the extra argument or add a matching '{}' placeholder"));
            bad = true;
        }
        if bad {
            self.ast_mut().commit(mark);
            return sret;
        }
        if endc > seg {
            let sl = self.tc_lit(seg, endc, seg_tt, true);
            if use_pw {
                self.tc_pw_push(letf, kw, "sugar_pw_str", sl, NODE_NONE);
            } else {
                self.tc_fmt_push(letf, kw, "sugar_fmt_lit_in", sl, NODE_NONE, direct_ref);
            }
        }
        let mut tail = NODE_NONE;
        if pkind == 0 {
            tail = self.tc_expr_stmt(self.tc_local_use(kw, letf), kw);
        } else if pkind == 5 {
            if !direct_ref {
                let recv = self.ast_ref().at_const(self.ast_ref().at_const(id).as_data.call.callee).as_data.member.object;
                let rvt = self.type_at(self.ast_ref().type_of(recv)).kind;
                let mut rref = recv;
                if rvt != TypeKind::TYPE_REFERENCE && rvt != TypeKind::TYPE_POINTER {
                    rref = self.tc_add_node(
                        Node {
                            kind: NODE_UNARY,
                            span: kw,
                            as_data: NodeAs {
                                unary: UnaryData { op: Ampersand, operand: recv, qualifier: TYPE_QUAL_MUT },
                            },
                        },
                    );
                }
                let mut sa2 = Nodes8 {};
                sa2[0] = rref;
                sa2[1] = self.tc_local_use(kw, letf);
                let pcall = self.tc_shim_call("sugar_format_into", kw, &sa2[0], 2);
                tail = self.tc_expr_stmt(pcall, kw);
            }
        } else {
            let shim2 = pick(pkind == 2 || pkind == 4, "sugar_pw_finish_ln", "sugar_pw_finish");
            let mut sa2 = Nodes8 {};
            sa2[0] = self.tc_ref_of(self.tc_local_use(kw, letf), true);
            let pcall = self.tc_shim_call(shim2, kw, &sa2[0], 1);
            tail = self.tc_expr_stmt(pcall, kw);
        }
        return self.fmt_close(id, mark, tail);
    }

    pub(module) fn tc_check_interp(self: &mut Self, id: NodeId) TypeId {
        let sh = self.ph_string;
        let gh = self.ph_global;
        let mut sa = Tys8 {};
        sa[0] = self.named_type_of(gh.mid, gh.node);
        let sret = self.ast_mut().intern_instance(sh.mid, sh.node, sa.as_slice()[0..1]);
        self.ast_mut().set_type(id, sret);
        let kids = self.ast_ref().at_const(id).as_data.block.statements;
        let sp0 = self.ast_ref().at_const(id).span;
        let kw = tok::Span { start: sp0.start, end: sp0.start + 1 };
        let ne0 = self.errors.errors.len();
        for i in 0..kids.len {
            let kid = self.ast_ref().list(kids)[i as usize];
            let kn = self.ast_ref().at_const(kid);
            if kn.kind == NodeKind::NODE_LITERAL && kn.as_literal().seg {
                continue;
            }
            if untyped(self.check_expr(kid)) {
                return sret;
            }
        }
        if self.errors.errors.len() != ne0 {
            return sret;
        }
        let mark = self.ast_ref().mark();
        let letf = self.fmt_open(kw, true);
        let mut bad = false;
        for i in 0..kids.len {
            let kid = self.ast_ref().list(kids)[i as usize];
            let kn = self.ast_ref().at_const(kid);
            if kn.kind == NodeKind::NODE_LITERAL && kn.as_literal().seg {
                self.tc_fmt_push(letf, kw, "sugar_fmt_lit_in", kid, NODE_NONE, false);
            } else if !self.tc_fmt_arg(letf, kw, kid, 0, 0, 0, 0, 0, 0, 0, 0, true, false, false) {
                bad = true;
                break;
            }
        }
        if bad {
            self.ast_mut().commit(mark);
            return sret;
        }
        let tail = self.tc_expr_stmt(self.tc_local_use(kw, letf), kw);
        return self.fmt_close(id, mark, tail);
    }

    pub(module) fn tc_check_assert(self: &mut Self, id: NodeId, kind: i32, want: TypeId) TypeId {
        let args = self.ast_ref().at_const(id).as_data.call.args;
        let sp = self.ast_ref().at_const(id).span;
        if kind == 4 {
            if args.len != 1 {
                self.errors.emit_span(
                    dc::ASSERT_TAKES_CONDITION_OPTIONAL_STR_MESSAGE,
                    sp,
                    format("'assert_no_alloc' takes exactly one argument"),
                );
                for i in 0..args.len {
                    self.check_expr(self.ast_ref().list(args)[i as usize]);
                }
                return Ast::builtin(BuiltinType::BT_VOID);
            }
            let en = self.ast_ref().list(args)[0];
            let et = self.check_expr_w(en, want);
            if !untyped(want) && !untyped(et) && et != want && self.compatible(want, en) {
                return want;
            }
            return et;
        }
        if kind == 5 {
            if args.len != 2 {
                self.errors.emit_span(
                    dc::TAKES_EXACTLY_TWO_ARGUMENTS,
                    sp,
                    format("'assert_allocs' takes exactly two arguments"),
                );
                for i in 0..args.len {
                    self.check_expr(self.ast_ref().list(args)[i as usize]);
                }
                return Ast::builtin(BuiltinType::BT_VOID);
            }
            let max_node = self.ast_ref().list(args)[0];
            let u64_ty = Ast::builtin(BuiltinType::BT_U64);
            let mt = self.check_expr_w(max_node, u64_ty);
            if !untyped(mt) {
                let mbase = self.strip(mt);
                let my = *self.type_at(mbase);
                let is_usize = my.kind == TypeKind::TYPE_BUILTIN && my.builtin() == BuiltinType::BT_USIZE;
                if !is_usize && !self.compatible(u64_ty, max_node) {
                    self.err_mismatch(max_node, u64_ty);
                }
            }
            let en = self.ast_ref().list(args)[1];
            let et = self.check_expr_w(en, want);
            if !untyped(want) && !untyped(et) && et != want && self.compatible(want, en) {
                return want;
            }
            return et;
        }
        if kind == 1 {
            if args.len < 1 || args.len > 2 {
                self.errors.emit_span(
                    dc::ASSERT_TAKES_CONDITION_OPTIONAL_STR_MESSAGE,
                    sp,
                    format("'assert' takes a condition and an optional str message"),
                );
                for i in 0..args.len {
                    self.check_expr(self.ast_ref().list(args)[i as usize]);
                }
                return Ast::builtin(BuiltinType::BT_VOID);
            }
            let ct = self.check_expr(self.ast_ref().list(args)[0]);
            if !untyped(ct) && !self.is_bool(ct) {
                self.errors.emit_span(dc::ASSERT_CONDITION_MUST_BOOL, sp, format("'assert' condition must be 'bool'"));
            }
            if args.len == 2 {
                let mt = self.check_expr(self.ast_ref().list(args)[1]);
                if !untyped(mt) && self.strip(mt) != self.prelude_str_type() {
                    self.errors.emit_span(dc::ASSERT_MESSAGE_MUST_STR, sp, format("'assert' message must be a 'str'"));
                }
            }
            return Ast::builtin(BuiltinType::BT_VOID);
        }
        let nm = pick(kind == 3, "assert_ne", "assert_eq");
        if args.len != 2 {
            self.errors.emit_span(dc::TAKES_EXACTLY_TWO_ARGUMENTS, sp, format("'{}' takes exactly two arguments", nm));
            for i in 0..args.len {
                self.check_expr(self.ast_ref().list(args)[i as usize]);
            }
            return Ast::builtin(BuiltinType::BT_VOID);
        }
        let lt = self.check_expr(self.ast_ref().list(args)[0]);
        let rt = self.check_expr_w(self.ast_ref().list(args)[1], lt);
        if untyped(lt) || untyped(rt) {
            return Ast::builtin(BuiltinType::BT_VOID);
        }
        if lt != rt && !self.compatible(lt, self.ast_ref().list(args)[1]) && !self.compatible(
            rt,
            self.ast_ref().list(args)[0],
        ) {
            self.err_mismatch(self.ast_ref().list(args)[1], lt);
        }
        let base = self.strip(lt);
        let y = *self.type_at(base);
        let mut comparable = y.kind == TypeKind::TYPE_BUILTIN && y.builtin() != BuiltinType::BT_VOID && y.builtin() != BuiltinType::BT_VALIST;
        if base == self.prelude_str_type() {
            comparable = true;
        }
        if !comparable && (y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_ENUM) {
            let mut om: ModuleId = 0;
            let mut od = NODE_NONE;
            if self.aggregate_decl(base, &mut om, &mut od) {
                let mut md = self.find_method_cstr(om, od, "eq");
                if md.node == NODE_NONE {
                    md = self.find_default_method_cstr(om, od, "eq");
                }
                if md.node != NODE_NONE && !self.method_extend_bounds_hold(base, md) {
                    self.err_method_extend_bounds(sp, base, md);
                    return Ast::builtin(BuiltinType::BT_VOID);
                }
                comparable = md.node != NODE_NONE;
                if !comparable && self.is_plain_enum(base) {
                    comparable = true;
                }
                if comparable {
                    self.find_method_cstr(om, od, "as_str");
                }
            }
        }
        if !comparable {
            let ty = self.type_str(lt);
            self.errors.emit_span(
                dc::CANNOT_COMPARE_VALUES_TYPE,
                sp,
                format("'{}' cannot compare values of type '{}'", nm, ty.as_str()),
            );
            self.errors.note(format("implement 'Eq' (an 'eq' method) for the type, or compare a field/element instead"));
        }
        return Ast::builtin(BuiltinType::BT_VOID);
    }

    fn tc_agg_has_method(self: &mut Self, ls: TypeId, m: str) bool {
        let k = self.type_at(ls).kind;
        if k != TypeKind::TYPE_STRUCT && k != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        return self.aggregate_decl(ls, &mut om, &mut od) && self.find_method_cstr(om, od, m).node != NODE_NONE;
    }

    fn compound_param_type(self: &mut Self, op: TokenType, l: TypeId) TypeId {
        let m = op.op_method();
        if m.len() == 0 || l == TYPE_NONE {
            return TYPE_NONE;
        }
        let ls = self.tc_strip_refs(l);
        let k = self.type_at(ls).kind;
        if k != TypeKind::TYPE_STRUCT && k != TypeKind::TYPE_INSTANCE {
            return TYPE_NONE;
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        if !self.aggregate_decl(ls, &mut om, &mut od) {
            return TYPE_NONE;
        }
        let md = self.find_method_cstr(om, od, m);
        if md.node == NODE_NONE {
            return TYPE_NONE;
        }
        let p1 = self.tc_method_param(ls, md, 1);
        if p1 == TYPE_NONE || self.type_at(p1).kind == TypeKind::TYPE_REFERENCE {
            return TYPE_NONE;
        }
        return p1;
    }

    pub(module) fn check_assignment(self: &mut Self, id: NodeId) TypeId {
        let bd = self.ast_ref().at_const(id).as_binary();
        let outer_write = self.icx.write_node;
        let outer_store = self.icx.store_node;
        self.icx.write_node = self.ast_ref().peel(bd.left, false);
        self.icx.store_node = pick(bd.op.op_method().len() == 0, self.icx.write_node, NODE_NONE);
        let l = self.check_expr(bd.left);
        self.icx.write_node = outer_write;
        self.icx.store_node = outer_store;
        self.tc_note_capture_mut(bd.left);
        let ls = self.strip(l);
        let m = bd.op.op_method();
        if m.len() != 0 && ls != TYPE_NONE && self.type_at(ls).kind == TypeKind::TYPE_GENERIC {
            self.check_expr(bd.right);
            let mut res = TYPE_NONE;
            if !self.is_assignable(bd.left) {
                let sp = self.ast_ref().at_const(bd.left).span;
                self.errors.emit_span(dc::CANNOT_ASSIGN_EXPRESSION, sp, format("cannot assign to this expression"));
            } else if !self.tc_bound_op(id, ls, m, bd.right, &mut res) {
                let sp = self.ast_ref().at_const(id).span;
                let ty = self.type_str(ls);
                self.errors.emit_span(
                    dc::TYPE_PARAMETER_HAS_NO_METHOD_OPERATOR,
                    sp,
                    format(
                        "type parameter '{}' has no '{}' method for this operator (add a bound that provides it)",
                        ty.as_str(),
                        m,
                    ),
                );
            } else if res != ls && res != TYPE_ERROR {
                let sp = self.ast_ref().at_const(id).span;
                let rb = self.type_str(res);
                let tb = self.type_str(ls);
                self.errors.emit_span(
                    dc::MISMATCHED_TYPES_OPERATOR_S_RESULT_NOT,
                    sp,
                    format("mismatched types: the operator's result '{}' is not '{}'", rb.as_str(), tb.as_str()),
                );
                self.errors.note(format("bind the result in the bound: 'Output = {}'", tb.as_str()));
            }
            return l;
        }
        if m.len() != 0 && ls != TYPE_NONE && self.type_at(ls).is_vec() {
            self.check_expr(bd.right);
            let mut out = TYPE_NONE;
            let _ = self.check_arith_overload(id, l, 0, &mut out);
            if !self.is_assignable(bd.left) {
                self.errors.emit_span(
                    dc::CANNOT_ASSIGN_EXPRESSION,
                    self.ast_ref().at_const(bd.left).span,
                    format("cannot assign to this expression"),
                );
            }
            return l;
        }
        if m.len() != 0 && ls != TYPE_NONE && self.tc_agg_has_method(ls, m) {
            self.check_expr(bd.right);
            let mut out = TYPE_NONE;
            let _ = self.check_arith_overload(id, l, 0, &mut out);
            if !self.is_assignable(bd.left) {
                self.errors.emit_span(
                    dc::CANNOT_ASSIGN_EXPRESSION,
                    self.ast_ref().at_const(bd.left).span,
                    format("cannot assign to this expression"),
                );
            } else if out != TYPE_NONE && self.strip(out) != ls {
                let rb = self.type_str(out);
                let tb = self.type_str(ls);
                self.errors.emit_span(
                    dc::MISMATCHED_TYPES_OPERATOR_S_RESULT_NOT,
                    self.ast_ref().at_const(id).span,
                    format("mismatched types: the operator's result '{}' is not '{}'", rb.as_str(), tb.as_str()),
                );
            }
            return l;
        }
        let mut lw = l;
        if bd.op != TokenType::Equal && l != TYPE_NONE && l != TYPE_ERROR && self.type_at(l).has_pat() {
            lw = self.ast_mut().pat_base(l);
            self.ast_mut().set_coerce(id, l, DefId { module: 0, node: NODE_NONE });
        }
        let pt = self.compound_param_type(bd.op, lw);
        let fm = self.lt_env.len();
        self.tc_frame_target(bd.left, bd.right);
        self.check_expr_w(bd.right, pick(pt != TYPE_NONE, pt, lw));
        if !self.is_assignable(bd.left) {
            let sp = self.ast_ref().at_const(bd.left).span;
            self.errors.emit_span(dc::CANNOT_ASSIGN_EXPRESSION, sp, format("cannot assign to this expression"));
        } else if pt != TYPE_NONE {
            if !self.operand_fits_param(pt, bd.right) {
                self.err_mismatch(bd.right, pt);
            }
        } else if !self.compatible(lw, bd.right) {
            let fi = self.tc_frame_of(bd.right);
            if fi >= 0 {
                self.err_mismatch_ann(bd.right, lw, self.lt_env.at(fi as usize).m, self.lt_env.at(fi as usize).node);
            } else {
                self.err_mismatch(bd.right, lw);
            }
        }
        self.lt_env.truncate(fm);
        return l;
    }

    fn tc_frame_target(self: &mut Self, target: NodeId, v: NodeId) {
        if !self.tc_frame_value(target, 0) {
            return;
        }
        let i = self.lt_env.len() - 1;
        let mut f = *self.lt_env.at(i);
        f.expr = self.ast_ref().peel(v, false);
        self.lt_env.set(i, f);
    }

    pub(module) fn tc_record_index_method(self: &mut Self, id: NodeId, recv: TypeId, md: DefId, index_n: NodeId) {
        self.ast_mut().op_method.insert(id, md.module as u64 << 32 | md.node as u64);
        let mut ka = Tys8 {};
        let kn = self.tc_op_keyed_args(md, recv, index_n, &mut ka);
        self.tc_record_op_keyed(id, md, &mut ka, kn);
    }

    // Typecheck subscript or slice indexing `object[index]` (`id`; `addr_ctx` indicates `&`/`&mut`
    // address-of context). Handles built-in arrays/slices/pointers/str/SIMD/SoA indexing, range
    // slicing (`a[lo..hi]`), and user-defined `Index`/`IndexMut`/`RangeIndex` operator conformances.
    pub(module) fn check_index(self: &mut Self, id: NodeId, addr_ctx: bool) TypeId {
        let obj_n = self.ast_ref().at_const(id).as_data.index.object;
        let index_n = self.ast_ref().at_const(id).as_data.index.index;
        self.icx.addr_ctx = addr_ctx;
        let mut obj = self.check_expr(obj_n);
        if self.type_at(obj).kind == TypeKind::TYPE_REFERENCE {
            let mut p = obj;
            let mut y = *self.type_at(p);
            while y.kind == TypeKind::TYPE_REFERENCE {
                p = y.as_data.elem;
                y = *self.type_at(p);
            }
            obj = p;
        }
        let ot = *self.type_at(obj);
        let idxn_kind = self.ast_ref().at_const(index_n).kind;
        if idxn_kind == NodeKind::NODE_RANGE {
            let mut elem = TYPE_NONE;
            let mut user_result = TYPE_NONE;
            let mut user_call = false;
            if ot.kind == TypeKind::TYPE_ARRAY || ot.kind == TypeKind::TYPE_POINTER {
                if ot.kind == TypeKind::TYPE_POINTER && self.tc_needs_unsafe() {
                    self.err_unsafe(self.ast_ref().at_const(obj_n).span, "slicing a raw pointer");
                }
                elem = ot.as_data.elem;
            } else if ot.kind == TypeKind::TYPE_STRUCT || ot.kind == TypeKind::TYPE_INSTANCE {
                let mut om: ModuleId = 0;
                let mut od = NODE_NONE;
                let sp = self.ast_ref().at_const(obj_n).span;
                if self.aggregate_decl(self.strip(obj), &mut om, &mut od) {
                    let md = self.find_method_cstr(om, od, "index_range");
                    if md.node == NODE_NONE {
                        let ty = self.type_str(self.strip(obj));
                        self.errors.emit_span(
                            dc::HAS_NO_INDEX_RANGE_METHOD,
                            sp,
                            format("'{}' has no 'index_range' method for '[..]'", ty.as_str()),
                        );
                    } else if !self.method_extend_bounds_hold(self.strip(obj), md) {
                        self.err_method_extend_bounds(sp, self.strip(obj), md);
                    } else {
                        let recv = self.strip(obj);
                        let ut = Ast::builtin(BuiltinType::BT_USIZE);
                        let mut ln = DefId { module: 0, node: NODE_NONE };
                        if self.ast_ref().at_const(index_n).as_data.pattern_range.end == NODE_NONE {
                            ln = self.find_method_cstr(om, od, "len");
                            if ln.node == NODE_NONE || !self.tc_takes_self(ln) || !self.method_extend_bounds_hold(
                                recv,
                                ln,
                            ) || self.tc_method_ret(recv, ln) != ut {
                                let ty = self.type_str(recv);
                                self.errors.emit_span(
                                    dc::OPEN_ENDED_RANGE_INDEX_NEEDS_LEN,
                                    sp,
                                    format(
                                        "an open-ended range index needs a 'len' method returning 'usize' on '{}' to supply the end",
                                        ty.as_str(),
                                    ),
                                );
                                ln.node = NODE_NONE;
                            }
                        }
                        let rty = self.prelude_range_type(ut);
                        user_result = self.tc_method_ret(recv, md);
                        user_call = true;
                        self.ast_mut().set_type(index_n, rty);
                        self.tc_record_index_method(id, recv, md, index_n);
                        if ln.node != NODE_NONE {
                            self.tc_record_index_method(index_n, recv, ln, NODE_NONE);
                        }
                    }
                }
            } else if !untyped(obj) {
                let sp = self.ast_ref().at_const(obj_n).span;
                self.errors.emit_span(dc::CANNOT_SLICE_EXPRESSION, sp, format("cannot slice this expression"));
            }
            let bstart = self.ast_ref().at_const(index_n).as_data.pattern_range.start;
            let bend = self.ast_ref().at_const(index_n).as_data.pattern_range.end;
            if user_call {
                let ut = Ast::builtin(BuiltinType::BT_USIZE);
                for b in [bstart, bend] {
                    if b != NODE_NONE {
                        self.check_expr_w(b, ut);
                        if !self.compatible(ut, b) {
                            self.err_mismatch(b, ut);
                        }
                    }
                }
                return user_result;
            }
            for b in [bstart, bend] {
                if b != NODE_NONE {
                    let bt = self.check_expr(b);
                    if !untyped(bt) && !self.is_int(bt) && !self.tc_int_lit(b) {
                        let sp = self.ast_ref().at_const(b).span;
                        self.errors.emit_span(
                            dc::RANGE_BOUND_MUST_INTEGER,
                            sp,
                            format("range bound must be an integer"),
                        );
                    }
                }
            }
            if ot.kind == TypeKind::TYPE_ARRAY {
                let n = ot.as_data.arr.len as i64;
                let inclusive = self.ast_ref().at_const(index_n).as_pattern_range().inclusive;
                let mut lo: i64 = 0;
                let mut hi: i64 = n;
                let mut proven = !ot.arr_sym();
                if proven && bstart != NODE_NONE {
                    proven = self.tc_fold_int(bstart, &mut lo);
                }
                if proven && bend != NODE_NONE {
                    proven = self.tc_fold_int(bend, &mut hi);
                    if proven && inclusive {
                        hi = hi + 1;
                    }
                }
                let sp = self.ast_ref().at_const(id).span;
                if proven && (lo < 0 || lo > hi || hi > n) {
                    self.errors.emit_span(
                        dc::RANGE_OUT_BOUNDS_ARRAY_LENGTH,
                        sp,
                        format("range [{}, {}) is out of bounds for an array of length {}", lo, hi, n),
                    );
                } else if !proven {
                    let _ = self.tc_needs_unsafe();
                }
            }
            let mut sresult = user_result;
            if sresult == TYPE_NONE && elem != TYPE_NONE {
                sresult = self.prelude_slice_type(elem, false);
            }
            return sresult;
        }
        let mut imd = DefId { module: 0, node: NODE_NONE };
        let mut want = TYPE_NONE;
        if !untyped(obj) && (ot.kind == TypeKind::TYPE_STRUCT || ot.kind == TypeKind::TYPE_INSTANCE) {
            if self.has_gen_syntax {
                let mut selem: TypeId = TYPE_NONE;
                let mut sw: TypeId = TYPE_NONE;
                let sk = self.tc_soa_of(self.strip(obj), &mut selem, &mut sw);
                if sk != loader::SOA_NONE && selem != TYPE_NONE {
                    let ut = Ast::builtin(BuiltinType::BT_USIZE);
                    let _ = self.check_expr_w(index_n, ut);
                    if !self.operand_fits_param(ut, index_n) {
                        self.err_mismatch(index_n, ut);
                    }
                    self.tc_soa_record_elem(
                        SoaElemUse {
                            node: id,
                            kind: sk,
                            is_mut: false,
                            elem_ty: selem,
                            w_ty: sw,
                            recv_ty: self.strip(obj),
                        },
                    );
                    let place_ok = addr_ctx || self.ast_ref().peel(self.icx.member_obj, false) == id || self.icx.store_node == id;
                    if !place_ok && !self.tc_copy_marker(selem, 0) {
                        let ty = self.type_str(selem);
                        self.errors.emit_span(
                            dc::SOA_NON_COPY_ELEMENT_READ,
                            self.ast_ref().at_const(id).span,
                            format(
                                "cannot read non-Copy element '{}' by value from SoA container; access individual fields (e.g. 's[i].field') or use 'pop()' / 'swap_remove()'",
                                ty.as_str(),
                            ),
                        );
                    }
                    return selem;
                }
            }
            let mut om: ModuleId = 0;
            let mut od = NODE_NONE;
            let sp = self.ast_ref().at_const(obj_n).span;
            if self.aggregate_decl(self.strip(obj), &mut om, &mut od) {
                let md = self.find_method_cstr(om, od, "index");
                if md.node == NODE_NONE {
                    let ty = self.type_str(self.strip(obj));
                    self.errors.emit_span(
                        dc::HAS_NO_INDEX_METHOD,
                        sp,
                        format("'{}' has no 'index' method for '[]'", ty.as_str()),
                    );
                } else if !self.method_extend_bounds_hold(self.strip(obj), md) {
                    self.err_method_extend_bounds(sp, self.strip(obj), md);
                } else {
                    imd = md;
                    want = self.tc_method_param(self.strip(obj), md, 1);
                }
            }
        }
        let idx = self.check_expr_w(index_n, want);
        let mut overloaded = false;
        let mut result = TYPE_NONE;
        if !untyped(obj) {
            if ot.kind == TypeKind::TYPE_SIMD {
                let n = self.ast_ref().lanes(&ot) as i64;
                let mut v: i64 = 0;
                if self.tc_fold_int(index_n, &mut v) {
                    if v < 0 || n != 0 && v >= n {
                        let sp = self.ast_ref().at_const(id).span;
                        self.errors.emit_span(
                            dc::INDEX_OUT_BOUNDS_VECTOR_LANES,
                            sp,
                            format("index {} is out of bounds for a vector of {} lanes", v, n),
                        );
                    } else if n == 0 {
                        self.tc_index_step(id, ot.as_data.arr.len, v);
                    }
                }
                result = ot.as_data.arr.elem;
            } else if ot.kind == TypeKind::TYPE_MASK {
                let sp = self.ast_ref().at_const(id).span;
                self.errors.emit_span(
                    dc::MASK_LANE_NOT_PLACE_USE_GET,
                    sp,
                    format("a mask lane is not a place; use `get` or `set`"),
                );
            } else if ot.kind == TypeKind::TYPE_ARRAY || ot.kind == TypeKind::TYPE_POINTER {
                if ot.kind == TypeKind::TYPE_POINTER && self.tc_needs_unsafe() {
                    self.err_unsafe(self.ast_ref().at_const(obj_n).span, "indexing a raw pointer");
                }
                if ot.kind == TypeKind::TYPE_ARRAY {
                    let n = ot.as_data.arr.len as i64;
                    let mut v: i64 = 0;
                    let konst = self.tc_fold_int(index_n, &mut v);
                    if konst && (v < 0 || !ot.arr_sym() && v >= n) {
                        let sp = self.ast_ref().at_const(id).span;
                        if ot.arr_sym() {
                            self.errors.emit_span(
                                dc::INDEX_OUT_BOUNDS_ARRAY,
                                sp,
                                format("index {} is out of bounds for an array", v),
                            );
                        } else {
                            self.errors.emit_span(
                                dc::INDEX_OUT_BOUNDS_ARRAY_LENGTH,
                                sp,
                                format("index {} is out of bounds for an array of length {}", v, n),
                            );
                        }
                    } else if konst && ot.arr_sym() && self.tc_needs_unsafe() {
                        self.tc_index_step(id, ot.as_data.arr.len, v);
                    } else if !konst && self.tc_needs_unsafe() {
                        self.ast_mut().checked_index.insert(id);
                    }
                }
                result = ot.as_data.elem;
            } else if ot.kind == TypeKind::TYPE_STRUCT || ot.kind == TypeKind::TYPE_INSTANCE {
                overloaded = true;
                if imd.node != NODE_NONE {
                    if !self.operand_fits_param(want, index_n) {
                        self.err_mismatch(index_n, want);
                    }
                    self.tc_record_index_method(id, self.strip(obj), imd, index_n);
                    result = self.tc_method_ret(self.strip(obj), imd);
                    if result != TYPE_NONE && self.type_at(result).kind == TypeKind::TYPE_REFERENCE {
                        result = self.type_at(result).as_data.elem;
                    }
                }
            } else if ot.kind == TypeKind::TYPE_GENERIC {
                overloaded = true;
                if !self.tc_bound_op(id, obj, "index", index_n, &mut result) {
                    let sp = self.ast_ref().at_const(obj_n).span;
                    let ty = self.type_str(obj);
                    self.errors.emit_span(
                        dc::TYPE_PARAMETER_HAS_NO_INDEX_METHOD,
                        sp,
                        format(
                            "type parameter '{}' has no 'index' method for '[]' (add a bound that provides it)",
                            ty.as_str(),
                        ),
                    );
                    result = TYPE_NONE;
                } else if result != TYPE_NONE && self.type_at(result).kind == TypeKind::TYPE_REFERENCE {
                    result = self.type_at(result).as_data.elem;
                }
            } else {
                let sp = self.ast_ref().at_const(obj_n).span;
                self.errors.emit_span(dc::CANNOT_INDEX_EXPRESSION, sp, format("cannot index this expression"));
            }
        }
        let int_lit = self.ast_ref().at_const(index_n).kind == NodeKind::NODE_LITERAL && self.ast_ref().at_const(
            index_n,
        ).as_literal().token_type == TokenType::IntegerLiteral;
        if !overloaded && !untyped(idx) && !self.is_int(idx) && !int_lit {
            let sp = self.ast_ref().at_const(index_n).span;
            self.errors.emit_span(dc::INDEX_MUST_INTEGER, sp, format("index must be an integer"));
        }
        return result;
    }
}
