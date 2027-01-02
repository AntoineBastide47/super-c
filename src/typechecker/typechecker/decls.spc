// Top-level checker driver (`check`, `check_open`, `check_one`, `check_close`, `check_orphans`),
// item/associated/FFI/SIMD/layout/asm checks, SoA lowering helpers, and module lints.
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
import typechecker::typechecker::exprs as *;
import typechecker::typechecker::stmts_pats as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import graph::items as gitems;
import module::loader as loader;
import ir::interp as iri;
import ir::core as ir;
import ir::layout as lay;
import target::table as tgt;
import utils::errors as diag;
import typechecker::render as *;
import utils::diag_codes as dc;

extend<'a> TypeChecker<'a> {
    fn tc_check_safe_extern(self: &mut Self, fnd: FunctionData) {
        if fnd.is_variadic() {
            let sp = self.name_span(fnd.name);
            self.errors.emit_span(
                dc::UNSAFE_SAFE_EXTERN_FUNCTION_CANNOT_VARIADIC,
                sp,
                format("an '@unsafe(safe)' extern function cannot be variadic: its variadic arguments are unchecked"),
            );
        }
        for i in 0..fnd.params.len {
            let pid = self.ast_ref().list(fnd.params)[i as usize];
            if self.ast_ref().at_const(pid).kind != NodeKind::NODE_PARAMETER {
                continue;
            }
            let pt = self.resolve_type(self.ast_ref().at_const(pid).as_data.parameter.ty);
            if self.tc_ty_has_raw_ptr(pt, 0) {
                self.errors.emit_span(
                    dc::UNSAFE_SAFE_EXTERN_FUNCTION_CANNOT_TAKE,
                    self.ast_ref().at_const(pid).span,
                    format(
                        "an '@unsafe(safe)' extern function cannot take a raw pointer: only 'unsafe' code can vouch for its target",
                    ),
                );
            }
        }
        for i in 0..fnd.returns.len {
            let rid = self.ast_ref().list(fnd.returns)[i as usize];
            let rt = self.resolve_type(self.ast_ref().slot_type_node(rid));
            if self.tc_ty_borrows(rt, 0) {
                self.errors.emit_span(
                    dc::UNSAFE_SAFE_EXTERN_FUNCTION_CANNOT_RETURN,
                    self.ast_ref().at_const(rid).span,
                    format("an '@unsafe(safe)' extern function cannot return a borrow: its lifetime is unknown"),
                );
            }
        }
    }

    fn tc_ctx_prim(self: &Self, st: NodeId) bool {
        let a = self.ast_ref();
        let mut n = a.at_const(st);
        if n.kind == NodeKind::NODE_EXPRESSION_STATEMENT {
            n = a.at_const(n.as_data.single.value);
        }
        if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == TokenType::Unsafe {
            n = a.at_const(n.as_data.unary.operand);
        }
        if n.kind != NodeKind::NODE_CALL {
            return false;
        }
        let c = a.at_const(n.as_data.call.callee);
        return c.kind == NodeKind::NODE_IDENTIFIER && (span_is(self.source, c.as_data.name.text, "sc_sys_ctx_swap") || span_is(
            self.source,
            c.as_data.name.text,
            "sc_sys_ctx_entry",
        ));
    }

    fn tc_check_naked(self: &mut Self, id: NodeId, fnd: FunctionData) {
        let sp = self.name_span(fnd.name);
        let pk = self.pkg();
        if !tgt::isa(pk.arch).naked {
            self.errors.emit_span(
                dc::UNSAFE_NAKED_NOT_SUPPORTED_FUNCTION_THERE,
                sp,
                format(
                    "'@unsafe(naked)' is not supported on {}: a function there has no prologue or epilogue to omit",
                    tgt::isa(pk.arch).name,
                ),
            );
            return;
        }
        let it = gitems::owner_of(pk, self.cur_module(), id);
        let ext = if it != loader::ITEM_NONE && pk.idx().items.at(it as usize).owner != loader::ITEM_NONE {
            pk.idx().items.at(pk.idx().items.at(it as usize).owner as usize).node
        } else {
            NODE_NONE
        };
        let ek = if ext != NODE_NONE {
            self.ast_ref().at_const(ext).kind
        } else {
            NodeKind::NODE_NONE_KIND
        };
        if fnd.generics.len != 0 || ek == NodeKind::NODE_INTERFACE || ek == NodeKind::NODE_EXTEND && self.ast_ref().ext(
            ext,
        ).extend_def.generics.len != 0 {
            self.errors.emit_span(
                dc::UNSAFE_NAKED_FUNCTION_CANNOT_GENERIC_INTERFACE,
                sp,
                format(
                    "a '@unsafe(naked)' function cannot be generic or an interface method: its assembly is written for one signature",
                ),
            );
        }
        if fnd.is_const() {
            self.errors.emit_span(
                dc::UNSAFE_NAKED_FUNCTION_CANNOT_CONST_FN,
                sp,
                format(
                    "a '@unsafe(naked)' function cannot be a 'const fn': compile-time evaluation cannot run assembly",
                ),
            );
        }
        if self.tc_attr(self.cur_module(), id, AttrKind::ATTR_INLINE) != null || self.tc_attr(
            self.cur_module(),
            id,
            AttrKind::ATTR_ALWAYS_INLINE,
        ) != null {
            self.errors.emit_span(
                dc::UNSAFE_NAKED_FUNCTION_CANNOT_INLINED_ASSEMBLY,
                sp,
                format("a '@unsafe(naked)' function cannot be inlined: its assembly returns from the function itself"),
            );
        }
        for i in 0..fnd.params.len + pick(fnd.returns.len > 1, 1u32, fnd.returns.len) {
            let ret = i >= fnd.params.len;
            let nid = if ret {
                self.ast_ref().list(fnd.returns)[(i - fnd.params.len) as usize]
            } else {
                self.ast_ref().list(fnd.params)[i as usize]
            };
            if !ret && self.ast_ref().at_const(nid).kind != NodeKind::NODE_PARAMETER {
                continue;
            }
            let t = self.resolve_type(
                if ret {
                    self.ast_ref().slot_type_node(nid)
                } else {
                    self.ast_ref().at_const(nid).as_data.parameter.ty
                },
            );
            let y = *self.type_at(t);
            let scalar = y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_BUILTIN && y.builtin() as u32 <= BuiltinType::BT_F64 as u32 || ret && (y.kind == TypeKind::TYPE_NEVER || y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_VOID);
            if t != TYPE_ERROR && (!scalar || ret && fnd.returns.len > 1) {
                self.errors.emit_span(
                    dc::UNSAFE_NAKED_FUNCTION_TAKES_RETURNS_ONLY,
                    self.ast_ref().at_const(nid).span,
                    format(
                        "a '@unsafe(naked)' function takes and returns only integers, floats, 'bool', 'char' and raw pointers: its assembly sees their C calling convention",
                    ),
                );
            }
        }
        let body = self.ast_ref().at_const(fnd.body);
        let ss = body.as_data.block.statements;
        if body.kind == NodeKind::NODE_BLOCK && ss.len == 1 && self.tc_ctx_prim(self.ast_ref().list(ss)[0]) {
            return;
        }
        if body.kind != NodeKind::NODE_BLOCK || ss.len == 0 {
            self.errors.emit_span(
                dc::UNSAFE_NAKED_FUNCTION_NEEDS_BODY_ASM,
                sp,
                format("a '@unsafe(naked)' function needs a body of 'asm' statements: they are its whole machine code"),
            );
            return;
        }
        for i in 0..ss.len {
            let st = self.ast_ref().at_const(self.ast_ref().list(ss)[i as usize]);
            if st.kind != NodeKind::NODE_ASM {
                self.errors.emit_span(
                    dc::BODY_UNSAFE_NAKED_FUNCTION_HOLDS_ONLY,
                    st.span,
                    format(
                        "the body of a '@unsafe(naked)' function holds only 'asm(\"...\");' statements: no code sets up a frame for anything else",
                    ),
                );
            } else if self.ast_ref().ext(self.ast_ref().list(ss)[i as usize]).asm_stmt.outputs.len != 0 || self.ast_ref().ext(
                self.ast_ref().list(ss)[i as usize],
            ).asm_stmt.inputs.len != 0 || self.ast_ref().ext(self.ast_ref().list(ss)[i as usize]).asm_stmt.clobbers.len != 0 {
                self.errors.emit_span(
                    dc::ASM_STATEMENT_UNSAFE_NAKED_FUNCTION_TAKES,
                    st.span,
                    format(
                        "an 'asm' statement in a '@unsafe(naked)' function takes no operands or clobbers: it reads the parameters where the calling convention puts them",
                    ),
                );
            }
        }
    }

    pub(module) fn tc_check_link_section(self: &mut Self, owner: NodeId, is_fn: bool) {
        let sp = if let Some(at) = self.tc_attr_ref(self.cur_module(), owner, AttrKind::ATTR_UNSAFE) {
            if (at.arg & UNSAFE_LINK_SECTION) == 0 {
                return;
            }
            at.str_span
        } else {
            return;
        };
        let name = diag::span_str(self.source, sp.start, sp.end);
        let sections = tgt::obj_of(self.pkg().build_target).sections;
        let macho = sections == tgt::SEC_MACHO;
        let mut why: str = "";
        if is_fn && sections == tgt::SEC_DATA_ONLY {
            why = "a WebAssembly function is always in the code section";
        } else if name.len() == 0 {
            why = "the name is empty";
        }
        let mut field: usize = 0;
        let mut flen: usize = 0;
        let mut i: usize = 0;
        while why.len() == 0 && i <= name.len() {
            let c = if i < name.len() {
                name.byte_at(i)
            } else {
                b','
            };
            i += 1;
            if c == b',' && (macho || i > name.len()) {
                if macho && field < 2 && (flen == 0 || flen > 16) {
                    why = "a Mach-O section is 'segment,section', each part 1 to 16 bytes (e.g. \"__DATA,__mydata\")";
                }
                field += 1;
                flen = 0;
                if field > 5 {
                    why = "a Mach-O section has at most 5 parts: 'segment,section,type,attributes,stub size'";
                }
                continue;
            }
            let ok = c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_' || c == b'.' || c == b'$' || c == b'+' && field >= 3;
            if !ok {
                why = if macho {
                    "a part of a Mach-O section holds only letters, digits, '_', '.' and '$' ('+' between attributes)"
                } else {
                    "a section name holds only letters, digits, '_', '.' and '$'"
                };
            }
            flen += 1;
        }
        if why.len() == 0 && macho && field < 2 {
            why = "a Mach-O section is 'segment,section', each part 1 to 16 bytes (e.g. \"__DATA,__mydata\")";
        }
        if why.len() != 0 {
            self.errors.emit_span(dc::INVALID_LINK_SECTION, sp, format("invalid link section \"{}\": {}", name, why));
        }
    }

    pub(module) fn tc_vec_valid(self: &mut Self, id: NodeId, t: TypeId) {
        let y = *self.type_at(t);
        if !y.is_vec() || !y.concrete {
            return;
        }
        let e = *self.type_at(y.as_data.arr.elem);
        let tb = self.type_str(y.as_data.arr.elem);
        let bt = if e.kind == TypeKind::TYPE_BUILTIN {
            e.builtin()
        } else {
            BuiltinType::BT_COUNT
        };
        let msg = vec_err(y.kind == TypeKind::TYPE_MASK, bt, &tb, self.ast_ref().lanes(&y));
        if msg.len() != 0 {
            self.errors.emit_span_note(dc::INVALID_VECTOR_TYPE, self.ast_ref().at_const(id).span, msg);
        }
    }

    pub(module) const fn tc_arr_lanes(self: &Self, ar: &Ty, v: &Ty) bool {
        if ar.arr_sym() {
            return ar.as_data.arr.len == v.as_data.arr.len;
        }
        let n = self.ast_ref().lanes(v);
        return n != 0 && n == ar.as_data.arr.len as u64;
    }

    fn tc_vec_abi(self: &mut Self, params: NodeList, rets: NodeList) {
        for i in 0..params.len + rets.len {
            let n = if i < params.len {
                self.ast_ref().list(params)[i as usize]
            } else {
                self.ast_ref().list(rets)[(i - params.len) as usize]
            };
            let t = if i < params.len {
                self.ast_ref().type_of(self.ast_ref().slot_type_node(n))
            } else {
                self.resolve_type(self.ast_ref().slot_type_node(n))
            };
            let y = *self.type_at(t);
            if t == TYPE_NONE || !y.is_vec() {
                continue;
            }
            let vb = self.type_str(t);
            let eb = self.type_str(y.as_data.arr.elem);
            let msg = if y.kind == TypeKind::TYPE_SIMD {
                format(
                    "`{}` has no stable C ABI; pass `[{}; {}]` and convert with `from_array`/`to_array`",
                    vb.as_str(),
                    eb.as_str(),
                    self.ast_ref().lanes(&y),
                )
            } else {
                format("`{}` has no stable C ABI; pass `u64` and convert with `from_bits`/`to_bits`", vb.as_str())
            };
            self.errors.emit_span(dc::INVALID_VECTOR_TYPE, self.ast_ref().at_const(n).span, msg);
        }
    }

    fn tc_check_intrinsic(self: &mut Self, id: NodeId) {
        let rets = self.ast_ref().ext(id).function.returns;
        for i in 0..rets.len {
            let _ = self.resolve_type(self.ast_ref().slot_type_node(self.ast_ref().list(rets)[i as usize]));
        }
        let sp = switch self.tc_attr_ref(self.cur_module(), id, AttrKind::ATTR_INTRINSIC) {
            Some(at) => at.str_span,
            None => panic("missing @intrinsic attr"),
        };
        if !self.tc_in_std() {
            self.errors.emit_span(
                dc::INTRINSIC_RESERVED_STANDARD_LIBRARY,
                sp,
                format("'@intrinsic' is reserved for the standard library"),
            );
        }
        if ir::simd_intrinsic(diag::span_str(self.source, sp.start, sp.end)) == 0 && !self.pkg().bootstrap {
            self.errors.emit_span(
                dc::UNKNOWN_INTRINSIC,
                sp,
                format("unknown intrinsic '{}'", diag::span_str(self.source, sp.start, sp.end)),
            );
        }
    }

    pub(module) fn tc_index_list(self: &mut Self, fm: ModuleId, f: NodeId, args: NodeList) {
        let k = self.tc_list_op(fm, f);
        if k == 0 || self.cir() == null {
            return;
        }
        let ln = self.ast_ref().list(args)[(args.len - 1) as usize];
        let sp = self.ast_ref().at_const(ln).span;
        let name = ir::simd_op(k as u8).name;
        let mut lst = Vector::<u64>::new();
        self.eng_hold(true);
        let cm = self.cur_module();
        let st = self.cir_mut().eval_list(cm, ln, &mut lst);
        self.eng_hold(false);
        if st == 2 {
            self.errors.emit_span(
                dc::INDEX_LIST_CANNOT_EVALUATED,
                sp,
                format("the index list of `{}` cannot be evaluated: {}", name, self.cir_mut().trap_detail()),
            );
            return;
        }
        if st == 1 {
            let names = self.tc_list_names(ln);
            if (names & 1) != 0 || (names & 2) == 0 {
                self.errors.emit_span(
                    dc::INDEX_LIST_MUST_COMPILE_TIME_CONSTANT,
                    sp,
                    format("the index list of `{}` must be a compile-time constant", name),
                );
            }
            return;
        }
        let vt = self.strip(self.ast_ref().type_of(self.ast_ref().list(args)[0]));
        let vy = *self.type_at(vt);
        let e = *self.type_at(vy.as_data.arr.elem);
        if e.kind == TypeKind::TYPE_BUILTIN {
            let tb = self.type_str(vy.as_data.arr.elem);
            let msg = vec_err(false, e.builtin(), &tb, lst.len() as u64);
            if msg.len() != 0 {
                self.errors.emit_span(dc::INVALID_VECTOR_TYPE, sp, msg);
                return;
            }
        }
        let n = self.ast_ref().lanes(&vy) * (args.len - 1) as u64;
        for i in 0..lst.len() {
            if n != 0 && lst[i] >= n {
                self.errors.emit_span(
                    dc::INDEX_LIST_NAMES_LANE_POSITION_PAST,
                    sp,
                    format(
                        "the index list of `{}` names lane {} at position {}, past the {} lanes of its operands",
                        name,
                        lst[i],
                        i,
                        n,
                    ),
                );
                return;
            }
        }
    }

    fn tc_list_names(self: &Self, id: NodeId) u8 {
        let a = self.ast_ref();
        let sp = a.at_const(id).span;
        let mut r: u8 = 0;
        for k in 0..a.nnodes() {
            let nid = a.nth_id(k);
            let n = a.at_const(nid);
            let named = n.kind == NodeKind::NODE_IDENTIFIER || n.kind == NodeKind::NODE_TYPE_PATH;
            if !named || n.span.start < sp.start || n.span.end > sp.end {
                continue;
            }
            let d = a.resolution_def(nid);
            if d.node == NODE_NONE {
                continue;
            }
            let dk = self.mod_ast_ref(d.module).at_const(d.node).kind;
            if dk == NodeKind::NODE_GENERIC_PARAM {
                r = r | 2;
            } else if dk == NodeKind::NODE_PARAMETER || dk == NodeKind::NODE_LET || dk == NodeKind::NODE_PATTERN_NAME || dk == NodeKind::NODE_FOR {
                r = r | 1;
            }
        }
        return r;
    }

    pub(package) fn tc_unknown_intrinsic(self: &mut Self, fm: ModuleId, f: NodeId) bool {
        let n = self.mod_ast_ref(fm).at_const(f);
        if n.kind != NodeKind::NODE_FUNCTION || !self.mod_ast_ref(fm).ext(f).function.is_intrinsic() {
            return false;
        }
        if let Some(at) = self.tc_attr_ref(fm, f, AttrKind::ATTR_INTRINSIC) {
            return ir::simd_intrinsic(diag::span_str(self.mod_src(fm), at.str_span.start, at.str_span.end)) == 0;
        }
        return false;
    }

    fn tc_list_op(self: &mut Self, fm: ModuleId, f: NodeId) u32 {
        let n = self.mod_ast_ref(fm).at_const(f);
        if n.kind != NodeKind::NODE_FUNCTION || !self.mod_ast_ref(fm).ext(f).function.is_intrinsic() {
            return 0;
        }
        let sp = if let Some(at) = self.tc_attr_ref(fm, f, AttrKind::ATTR_INTRINSIC) {
            at.str_span
        } else {
            return 0;
        };
        let k = ir::simd_intrinsic(diag::span_str(self.mod_src(fm), sp.start, sp.end));
        return pick(k >> 8 == ir::SI_SIMD && ir::simd_op(k as u8).rule == ir::SR_INDEX, k, 0u32);
    }

    pub(module) fn tc_list_op_value(self: &mut Self, node: NodeId, d: DefId) bool {
        let k = self.tc_list_op(d.module, d.node);
        if k != 0 {
            self.errors.emit_span(
                dc::TAKES_CONSTANT_INDEX_LIST_CANNOT_NAMED,
                self.ast_ref().at_const(node).span,
                format("`{}` takes a constant index list and cannot be named as a value", ir::simd_op(k as u8).name),
            );
        }
        return k != 0;
    }

    pub(module) fn tc_lanes_are(self: &mut Self, vt: TypeId, name: str) bool {
        let h = self.pkg().prelude_lookup(name, true);
        return h.node != NODE_NONE && self.type_satisfies(
            self.type_at(vt).as_data.arr.elem,
            DefId { module: h.mid, node: h.node },
            0,
        );
    }

    pub(module) fn tc_vec_cast(self: &mut Self, id: NodeId, src: TypeId, dst: TypeId) {
        let s = *self.type_at(src);
        let d = *self.type_at(dst);
        let v = pick(s.is_vec(), s, d);
        let o = pick(s.is_vec(), d, s);
        let storage = if v.kind == TypeKind::TYPE_SIMD {
            o.kind == TypeKind::TYPE_ARRAY && o.as_data.arr.elem == v.as_data.arr.elem && self.tc_arr_lanes(&o, &v)
        } else {
            o.kind == TypeKind::TYPE_BUILTIN && o.builtin() == BuiltinType::BT_U64
        };
        if storage && self.tc_in_std() {
            return;
        }
        let sp = self.ast_ref().at_const(id).span;
        let vb = self.type_str(pick(s.is_vec(), src, dst));
        if storage {
            let hint = pick(v.kind == TypeKind::TYPE_SIMD, "`from_array` or `to_array`", "`from_bits` or `to_bits`");
            self.errors.emit_span(
                dc::ONLY_STD_CASTS_STORAGE_USE,
                sp,
                format("only `std` casts `{}` to or from its storage; use {}", vb.as_str(), hint),
            );
            return;
        }
        let sb = self.type_str(src);
        let db = self.type_str(dst);
        self.errors.emit_span(dc::INVALID_CAST, sp, format("invalid cast from '{}' to '{}'", sb.as_str(), db.as_str()));
    }

    pub(module) fn tc_c_arg(self: &mut Self, aid: NodeId, pelem: TypeId) {
        let mut e = aid;
        loop {
            let n = self.ast_ref().at_const(e);
            if n.kind == NodeKind::NODE_CAST {
                e = n.as_data.cast.expression;
            } else if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == TokenType::Unsafe {
                e = n.as_data.unary.operand;
            } else {
                break;
            }
        }
        let t = self.ast_ref().type_of(e);
        if t != TYPE_NONE && (self.type_at(t).kind == TypeKind::TYPE_POINTER || self.type_at(t).kind == TypeKind::TYPE_REFERENCE) {
            let el = self.type_at(t).as_data.elem;
            if pelem == TYPE_NONE || pelem == Ast::builtin(BuiltinType::BT_VOID) || el != pelem {
                self.tc_c_reads(el);
            }
        }
    }

    fn tc_c_reads(self: &mut Self, ty: TypeId) {
        let mut work = Vector::<TypeId>::new();
        work.push(ty);
        while let Some(t) = work.pop() {
            if t == TYPE_NONE || t == TYPE_ERROR {
                continue;
            }
            let y = *self.type_at(t);
            let mut d = DefId { module: 0, node: NODE_NONE };
            if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE {
                work.push(y.as_data.elem);
            } else if y.kind == TypeKind::TYPE_ARRAY {
                work.push(y.as_data.arr.elem);
            } else if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
                d = DefId { module: y.module, node: y.as_data.decl };
            } else if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *self.ast_ref().instance(y.as_data.inst);
                d = DefId { module: it.module, node: it.decl };
                for k in 0..it.n as usize {
                    work.push(it.args[k]);
                }
            }
            if d.node == NODE_NONE {
                continue;
            }
            let key = d.module as u64 << 32 | d.node as u64;
            if self.mark_log != null {
                let lg = unsafe &mut *self.mark_log;
                lg.kinds.push(3);
                lg.a.push(key);
            } else {
                self.pkg_mut().c_reads.push(key);
            }
        }
    }

    fn tc_reserved_name(self: &mut Self, id: NodeId, nk: NodeKind) {
        let n = self.ast_ref().at_const(id);
        let mut is_type = true;
        let nm = if nk == NodeKind::NODE_FUNCTION {
            is_type = false;
            self.ast_ref().ext_name(id)
        } else if nk == NodeKind::NODE_STRUCT || nk == NodeKind::NODE_ENUM {
            self.ast_ref().ext_name(id)
        } else if nk == NodeKind::NODE_INTERFACE {
            self.ast_ref().ext_name(id)
        } else if nk == NodeKind::NODE_TYPE_ALIAS {
            n.as_data.type_alias.name
        } else if nk == NodeKind::NODE_CONST {
            is_type = false;
            n.as_data.const_def.name
        } else {
            NODE_NONE
        };
        if nm == NODE_NONE {
            return;
        }
        let sp = self.name_span(nm);
        let t = diag::span_str(self.source, sp.start, sp.end);
        let mut lead: usize = 0;
        while lead < t.len() && t.byte_at(lead) == b'_' {
            lead += 1;
        }
        let mut bad = t.starts_with("__sc") || t.slice(lead, t.len()).contains("__");
        if is_type && !bad {
            let pfx = ["ptr_", "ptrm_", "slice_", "dyn_", "dynm_", "dynb_", "arr_"];
            for i in 0..7 {
                if t.starts_with(pfx[i]) {
                    bad = true;
                }
            }
            let dig = ["arr", "fn", "fnm", "fnt"];
            for i in 0..4 {
                let p = dig[i];
                if t.starts_with(p) && t.len() > p.len() && t.byte_at(p.len()) >= b'0' && t.byte_at(p.len()) <= b'9' {
                    bad = true;
                }
            }
        }
        if bad {
            self.errors.emit_span(
                dc::NAME_RESERVED_SYMBOLS_COMPILER_GENERATES,
                sp,
                format("the name '{}' is reserved for the symbols the compiler generates", t),
            );
            self.errors.note(
                format(
                    "a name may not contain '__' after its leading underscores, start with '__sc', or, for a type, start with 'ptr_', 'ptrm_', 'slice_', 'arr<N>', 'fn<N>' or 'dyn_'",
                ),
            );
        }
    }

    pub(module) fn tc_packed_misaligned(self: &mut Self, e0: NodeId, depth: i32) bool {
        if e0 == NODE_NONE || depth > 16 {
            return false;
        }
        let e = self.ast_ref().peel(e0, true);
        let n = *self.ast_ref().at_const(e);
        if n.kind == NodeKind::NODE_INDEX {
            return self.tc_packed_misaligned(n.as_data.index.object, depth + 1);
        }
        if n.kind != NodeKind::NODE_MEMBER || n.as_member().path {
            return false;
        }
        let ot = self.ast_ref().type_of(n.as_data.member.object);
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        if ot != TYPE_NONE && self.type_at(ot).kind != TypeKind::TYPE_REFERENCE && self.type_at(ot).kind != TypeKind::TYPE_POINTER && self.aggregate_decl(
            ot,
            &mut om,
            &mut od,
        ) && self.tc_attr(om, od, AttrKind::ATTR_PACKED) != null {
            let ft = self.ast_ref().type_of(e);
            if ft != TYPE_NONE && self.cir() != null {
                let l = self.tc_layout(ft);
                if !l.ok || l.align > 1 {
                    return true;
                }
            }
        }
        return self.tc_packed_misaligned(n.as_data.member.object, depth + 1);
    }

    fn tc_layout(self: &mut Self, ty: TypeId) lay::Layout {
        let y = *self.type_at(ty);
        let p_sz = lay::target_for(self.pkg().arch).ptr;
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            return lay::Layout { ok: true, size: p_sz, align: p_sz, unbound: false, big: false };
        }
        if y.kind == TypeKind::TYPE_SLICE {
            return lay::Layout { ok: true, size: p_sz * 2, align: p_sz, unbound: false, big: false };
        }
        if y.kind == TypeKind::TYPE_NEVER {
            return lay::Layout { ok: true, size: 0, align: 1, unbound: false, big: false };
        }
        if y.kind == TypeKind::TYPE_BUILTIN {
            let (sz, al): (u64, u64) = switch y.builtin() {
                BT_VOID => (0, 1),
                BT_BOOL | BT_I8 | BT_U8 => (1, 1),
                BT_I16 | BT_U16 => (2, 2),
                BT_I32 | BT_U32 | BT_F32 | BT_CHAR => (4, 4),
                BT_I64 | BT_U64 | BT_F64 => (8, 8),
                BT_ISIZE | BT_USIZE => (p_sz, p_sz),
                BT_C32 => (8, 4),
                BT_C64 => (16, 8),
                _ => (0, 0),
            };
            if al == 0 {
                return lay::Layout { ok: false, size: 0, align: 0, unbound: false, big: false };
            }
            return lay::Layout { ok: true, size: sz, align: al, unbound: false, big: false };
        }
        if let Some(hit) = self.tc_lay_cache.get(&ty) {
            return *hit;
        }
        self.eng_hold(true);
        let cm = self.cur_module();
        let l = self.cir_mut().lsvc.layout(cm, ty);
        self.eng_hold(false);
        if l.ok || l.big {
            self.tc_lay_cache.insert(ty, l);
        }
        return l;
    }

    pub(package) fn tc_size_limit(self: &mut Self, ty: TypeId, sp: tok::Span) bool {
        if ty == TYPE_NONE || ty == TYPE_ERROR || self.cir() == null || !self.ast_ref().type_concrete(ty) {
            return false;
        }
        let l = self.tc_layout(ty);
        if l.ok || !l.big {
            return false;
        }
        let tn = self.type_str(ty);
        self.errors.emit_span(
            dc::TYPE_TOO_LARGE_TARGET_NO_OBJECT,
            sp,
            format("the type '{}' is too large for the target: no object may exceed isize::MAX bytes", tn.as_str()),
        );
        return true;
    }

    fn tc_ordered(self: &mut Self, id: NodeId, agg: AggregateData, packed: bool) {
        let m = self.cur_module();
        let tagged = self.tc_attr(m, id, AttrKind::ATTR_ORDERED) != null;
        let kept = if agg.is_union {
            "a union"
        } else if agg.is_extern {
            "a header type"
        } else if packed {
            "a '@packed' struct"
        } else {
            ""
        };
        if tagged && kept.len() != 0 {
            self.errors.emit_span(
                dc::ORDERED_FIELDS_KEEP_DECLARED_ORDER_ALREADY,
                self.name_span(agg.name),
                format("'@ordered' on {}, whose fields keep their declared order already", kept),
            );
        }
        self.tc_ordered_fields(
            agg.members,
            if tagged {
                "an '@ordered' struct"
            } else {
                kept
            },
        );
    }

    fn tc_ordered_fields(self: &mut Self, members: NodeList, kept: str) {
        let m = self.cur_module();
        let mut gap = NODE_NONE;
        for i in 0..members.len {
            let fid = self.ast_ref().list(members)[i as usize];
            if self.ast_ref().at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let fname = self.ast_ref().at_const(fid).as_data.field.name;
            if self.tc_attr(m, fid, AttrKind::ATTR_ORDERED) == null {
                gap = fname;
                continue;
            }
            let sp = self.name_span(fname);
            if kept.len() != 0 {
                self.errors.emit_span(
                    dc::ORDERED_FIELDS_KEEP_DECLARED_ORDER_ALREADY,
                    sp,
                    format("'@ordered' on a field of {}, whose fields keep their declared order already", kept),
                );
            } else if gap != NODE_NONE {
                let gs = self.name_span(gap);
                self.errors.emit_span(
                    dc::ORDERED_FIELDS_PREFIX_STRUCT,
                    sp,
                    format(
                        "field '{}' is '@ordered', but field '{}' before it is not: ordered fields are a prefix of the struct",
                        diag::span_str(self.source, sp.start, sp.end),
                        diag::span_str(self.source, gs.start, gs.end),
                    ),
                );
            }
        }
    }

    fn tc_packed_field(self: &mut Self, tyn: NodeId, ft: TypeId) {
        if ft == TYPE_NONE || !self.tc_type_is_free(ft) {
            return;
        }
        if self.cir() == null {
            return;
        }
        let l = self.tc_layout(ft);
        if l.ok && l.align <= 1 {
            return;
        }
        self.errors.emit_span(
            dc::FIELD_PACKED_STRUCT_CANNOT_NEED_FREE,
            self.ast_ref().at_const(tyn).span,
            format("a field of a '@packed' struct cannot need a 'free': its drop would take a misaligned reference"),
        );
    }

    pub(module) fn err_packed_ref(self: &mut Self, sp: tok::Span) {
        self.errors.emit_span(
            dc::CANNOT_BORROW_FIELD_PACKED_STRUCT_REFERENCE,
            sp,
            format("cannot borrow a field of a '@packed' struct: the reference may be misaligned"),
        );
        self.errors.note(format("copy the field into a local first"));
    }
}

extend TypeChecker {
    fn tc_c_field_type(self: &Self, t0: TypeId) bool {
        let mut t = t0;
        for _ in 0..64 {
            if t == TYPE_ERROR {
                return true;
            }
            if t == TYPE_NONE {
                return false;
            }
            let y = *self.type_at(t);
            if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
                t = y.as_data.arr.elem;
                continue;
            }
            if y.kind == TypeKind::TYPE_BUILTIN {
                return y.builtin() != BuiltinType::BT_VOID && y.builtin() != BuiltinType::BT_VALIST;
            }
            if y.kind == TypeKind::TYPE_POINTER {
                return true;
            }
            if y.kind == TypeKind::TYPE_OPAQUE {
                return true;
            }
            if y.kind == TypeKind::TYPE_FUNCTION {
                return y.fn_sig() && (y.qualifier & FN_MOVE) == 0;
            }
            if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
                return self.mod_ast_ref(y.module).ext_agg(y.as_data.decl).is_extern;
            }
            return false;
        }
        return false;
    }

    fn tc_header_field(self: &mut Self, sid: NodeId, fid: NodeId, ft: TypeId) {
        let fd = self.ast_ref().at_const(fid).as_data.field;
        let sp = self.ast_ref().at_const(fd.ty).span;
        let fsp = self.ast_ref().at_const(fd.name).span;
        let ssp = self.ast_ref().at_const(self.ast_ref().ext_name(sid)).span;
        let fname = diag::span_str(self.source, fsp.start, fsp.end);
        let sname = diag::span_str(self.source, ssp.start, ssp.end);
        if !self.tc_c_field_type(ft) {
            let tb = self.type_str(ft);
            self.errors.emit_span(
                dc::FIELD_HAS_TYPE_WHICH_HAS_NO,
                sp,
                format("field '{}' of '{}' has type '{}', which has no C equivalent", fname, sname, tb.as_str()),
            );
            self.errors.note(
                format(
                    "a C header type's field is a C scalar, a raw pointer, a 'fn' pointer, a type of an 'extern \"C\"' block, or an array of these",
                ),
            );
        }
    }

    const fn tc_sig_ty(self: &mut Self, t: TypeId) SigTy {
        let y = *self.type_at(t);
        let mut g = SigTy { k: SG_OTHER, n: 0, bt: BT_COUNT, mutp: false };
        if t == TYPE_NONE {
            g.k = SG_UNIT;
        } else if y.is_vec() {
            g.k = pick(y.kind == TypeKind::TYPE_SIMD, SG_VEC, SG_MASK);
            g.n = self.ast_ref().lanes(&y);
            if y.kind == TypeKind::TYPE_SIMD && self.type_at(y.as_data.arr.elem).kind == TypeKind::TYPE_BUILTIN {
                g.bt = self.type_at(y.as_data.arr.elem).builtin();
            }
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            g.k = SG_SCALAR;
            g.bt = y.builtin();
        } else if y.kind == TypeKind::TYPE_POINTER && self.type_at(y.as_data.elem).kind == TypeKind::TYPE_BUILTIN {
            g.k = SG_PTR;
            g.bt = self.type_at(y.as_data.elem).builtin();
            g.mutp = y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
        }
        return g;
    }

    // Validate that `@simd_impl(op, ...)` function `owner` has the exact vector/mask/scalar/pointer
    // signature required by SIMD operation `op`, writing its canonical dispatch `key` on success.
    pub(module) fn tc_simd_shape(self: &mut Self, owner: NodeId, op: u32, key: &mut u64) bool {
        if op >= ir::OP_COUNT {
            if self.pkg().bootstrap {
                *key = 0;
                return true;
            }
            return false;
        }
        let fnd = self.ast_ref().ext(owner).function;
        let mut p: [SigTy; 4] = [[0] = SigTy {}];
        let np = fnd.params.len;
        for i in 0..np.min(4) {
            p[i as usize] = self.tc_sig_ty(self.decl_type(self.ast_ref().list(fnd.params)[i as usize]));
        }
        let r = if fnd.returns.len == 1 {
            self.tc_sig_ty(self.resolve_type(self.ast_ref().slot_type_node(self.ast_ref().list(fnd.returns)[0])))
        } else {
            self.tc_sig_ty(TYPE_NONE)
        };
        let sc = ir::op_simd_code(op);
        let sr = if sc >= 0 {
            ir::simd_op(sc as u8).rule
        } else {
            255u8
        };
        let mut v = p[0];
        let mut ok = fnd.returns.len <= 1 && np <= 4;
        let mut want: str<'static> = "";
        if op < ir::OP_NEG || sr == ir::SR_VEC || sr == ir::SR_MASK {
            let n = if op < ir::OP_NEG {
                2u8
            } else if op < ir::OP_SIMD {
                1u8
            } else {
                ir::simd_op(sc as u8).arity
            };
            ok = ok && np == n as u32 && v.k == SG_VEC;
            for i in 0..np.min(4) {
                ok = ok && p[i as usize].same(&v);
            }
            let m = sr == ir::SR_MASK;
            ok = ok && pick(m, r.k == SG_MASK && r.n == v.n, r.same(&v));
            if n == 1 {
                want = pick(m, "(Simd<T, N>) Mask<N>", "(Simd<T, N>) Simd<T, N>");
            } else if n == 2 {
                want = pick(m, "(Simd<T, N>, Simd<T, N>) Mask<N>", "(Simd<T, N>, Simd<T, N>) Simd<T, N>");
            } else {
                want = "(Simd<T, N>, Simd<T, N>, Simd<T, N>) Simd<T, N>";
            }
        } else if op == ir::OP_NEG || op == ir::OP_NOT {
            ok = ok && np == 1 && v.k == SG_VEC && r.same(&v);
            want = "(Simd<T, N>) Simd<T, N>";
        } else if op == ir::OP_CAST || sr == ir::SR_LANES {
            let n: u32 = if op == ir::OP_CAST {
                1
            } else {
                ir::simd_op(sc as u8).arity
            };
            ok = ok && np == n && v.k == SG_VEC && (n == 1 || p[1].same(&v)) && r.k == SG_VEC && r.n == v.n;
            want = pick(n == 1, "(Simd<T, N>) Simd<U, N>", "(Simd<T, N>, Simd<T, N>) Simd<U, N>");
        } else if op == ir::OP_SHL_SCALAR || op == ir::OP_SHR_SCALAR {
            ok = ok && np == 2 && v.k == SG_VEC && p[1].k == SG_SCALAR && p[1].bt == v.bt && r.same(&v);
            want = "(Simd<T, N>, T) Simd<T, N>";
        } else if sr == ir::SR_CHOOSE || sr == ir::SR_MASKED || op == ir::OP_CHOOSE_LANES {
            v = p[1];
            let l = op == ir::OP_CHOOSE_LANES;
            ok = ok && np == 3 && v.k == SG_VEC && p[2].same(&v) && r.same(&v) && pick(
                l,
                p[0].lanes_of(&v),
                p[0].k == SG_MASK && p[0].n == v.n,
            );
            want = pick(
                l,
                "(Simd<U, N>, Simd<T, N>, Simd<T, N>) Simd<T, N>, U the unsigned type of T's width",
                "(Mask<N>, Simd<T, N>, Simd<T, N>) Simd<T, N>",
            );
        } else if op >= ir::OP_CMP_LANES && op < ir::OP_CHOOSE_LANES {
            ok = ok && np == 2 && v.k == SG_VEC && p[1].same(&v) && r.lanes_of(&v);
            want = "(Simd<T, N>, Simd<T, N>) Simd<U, N>, U the unsigned type of T's width";
        } else if op == ir::OP_LANES_TO_MASK || op == ir::OP_ANY_LANES || op == ir::OP_ALL_LANES {
            let m = op == ir::OP_LANES_TO_MASK;
            ok = ok && np == 1 && v.k == SG_VEC && v.lanes_of(&v) && pick(
                m,
                r.k == SG_MASK && r.n == v.n,
                r.k == SG_SCALAR && r.bt == BuiltinType::BT_BOOL,
            );
            want = pick(m, "(Simd<U, N>) Mask<N>, U unsigned", "(Simd<U, N>) bool, U unsigned");
        } else if op == ir::OP_MASK_TO_LANES || sr == ir::SR_ANY {
            v = r;
            let m = op == ir::OP_MASK_TO_LANES;
            ok = ok && v.k == SG_VEC && pick(
                m,
                np == 1 && p[0].k == SG_MASK && p[0].n == v.n && v.lanes_of(&v),
                np == 0,
            );
            want = pick(m, "(Mask<N>) Simd<U, N>, U unsigned", "() Simd<T, N>");
        } else if sr == ir::SR_CHANGED {
            ok = ok && np == 2 && v.k == SG_VEC && p[1].k == SG_VEC && p[1].n == v.n && r.k == SG_MASK && r.n == v.n;
            want = "(Simd<T, N>, Simd<U, N>) Mask<N>";
        } else if sr == ir::SR_BITCAST || sr == ir::SR_HALF || sr == ir::SR_CONCAT {
            let n = pick(sr == ir::SR_CONCAT, 2u32, 1u32);
            ok = ok && np == n && v.k == SG_VEC && (n == 1 || p[1].same(&v)) && r.k == SG_VEC;
            ok = ok && if sr == ir::SR_BITCAST {
                r.n * bt_bytes(r.bt) == v.n * bt_bytes(v.bt)
            } else {
                r.bt == v.bt && pick(sr == ir::SR_HALF, r.n * 2 == v.n, r.n == v.n * 2)
            };
            if sr == ir::SR_BITCAST {
                want = "(Simd<T, N>) Simd<U, M>, of the same size";
            } else if sr == ir::SR_HALF {
                want = "(Simd<T, N>) Simd<T, N / 2>";
            } else {
                want = "(Simd<T, N>, Simd<T, N>) Simd<T, 2 * N>";
            }
        } else if op == ir::OP_SIMD + ir::SIMD_LOAD_MASKED as u32 {
            v = r;
            ok = ok && np == 3 && v.k == SG_VEC && p[0].k == SG_PTR && p[0].bt == v.bt && p[1].k == SG_MASK && p[1].n == v.n && p[2].same(
                &v,
            );
            want = "(*const T, Mask<N>, Simd<T, N>) Simd<T, N>, the active lanes at the pointer";
        } else if op == ir::OP_SIMD + ir::SIMD_STORE_MASKED as u32 {
            v = p[2];
            ok = ok && np == 3 && v.k == SG_VEC && p[0].k == SG_PTR && p[0].mutp && p[0].bt == v.bt && p[1].k == SG_MASK && p[1].n == v.n && r.k == SG_UNIT;
            want = "(*mut T, Mask<N>, Simd<T, N>), the active lanes at the pointer";
        } else if op == ir::OP_SIMD + ir::SIMD_GATHER as u32 || op == ir::OP_SIMD + ir::SIMD_SCATTER as u32 {
            let g = op == ir::OP_SIMD + ir::SIMD_GATHER as u32;
            v = p[3];
            let ix = p[1].bt == BuiltinType::BT_U32 || p[1].bt == BuiltinType::BT_U64;
            ok = ok && np == 4 && v.k == SG_VEC && p[0].k == SG_PTR && p[0].bt == v.bt && p[0].mutp != g && p[1].k == SG_VEC && p[1].n == v.n && ix && p[2].k == SG_MASK && p[2].n == v.n && pick(
                g,
                r.same(&v),
                r.k == SG_UNIT,
            );
            want = pick(
                g,
                "(*const T, Simd<I, N>, Mask<N>, Simd<T, N>) Simd<T, N>, I u32 or u64",
                "(*mut T, Simd<I, N>, Mask<N>, Simd<T, N>), I u32 or u64",
            );
        } else if sr == ir::SR_LOAD {
            v = r;
            ok = ok && np == 1 && v.k == SG_VEC && p[0].k == SG_PTR && p[0].bt == v.bt;
            want = "(*const T) Simd<T, N>, the N elements at the pointer";
        } else if sr == ir::SR_STORE {
            v = p[1];
            ok = ok && np == 2 && v.k == SG_VEC && p[0].k == SG_PTR && p[0].mutp && p[0].bt == v.bt && r.k == SG_UNIT;
            want = "(*mut T, Simd<T, N>), the N elements at the pointer";
        } else if sr == ir::SR_RT_INDEX {
            let two = sc == ir::SIMD_SWIZZLE2_ZERO as i32 || sc == ir::SIMD_SWIZZLE2_OOB as i32;
            let m = sc == ir::SIMD_SWIZZLE_OOB as i32 || sc == ir::SIMD_SWIZZLE2_OOB as i32;
            let ix = pick(two, p[2], p[1]);
            ok = ok && np == pick(two, 3u32, 2u32) && v.k == SG_VEC && (!two || p[1].same(&v)) && ix.k == SG_VEC && ix.n == v.n && pick(
                m,
                r.k == SG_MASK && r.n == v.n,
                r.same(&v),
            );
            want = if two {
                pick(
                    m,
                    "(Simd<T, N>, Simd<T, N>, Simd<U, N>) Mask<N>",
                    "(Simd<T, N>, Simd<T, N>, Simd<U, N>) Simd<T, N>",
                )
            } else {
                pick(m, "(Simd<T, N>, Simd<U, N>) Mask<N>", "(Simd<T, N>, Simd<U, N>) Simd<T, N>")
            };
        } else if sr == ir::SR_WIDEN_HALF {
            let n = ir::simd_op(sc as u8).arity as u32;
            ok = ok && np == n && v.k == SG_VEC && (n == 1 || p[1].same(&v)) && r.k == SG_VEC && r.n * 2 == v.n && bt_bytes(
                r.bt,
            ) == 2 * bt_bytes(v.bt) && !bt_is_float(r.bt) && bt_is_unsigned(r.bt) == bt_is_unsigned(v.bt);
            want = pick(
                n == 1,
                "(Simd<T, N>) Simd<W, N / 2>, W twice T's width",
                "(Simd<T, N>, Simd<T, N>) Simd<W, N / 2>, W twice T's width",
            );
        } else if sr == ir::SR_DOT4 {
            v = p[1];
            ok = ok && np == 3 && p[0].k == SG_VEC && p[0].bt == BuiltinType::BT_I32 && v.k == SG_VEC && bt_bytes(v.bt) == 1 && !bt_is_float(
                v.bt,
            ) && p[2].k == SG_VEC && p[2].n == v.n && bt_bytes(p[2].bt) == 1 && !bt_is_float(p[2].bt) && p[0].n * 4 == v.n && r.same(
                &p[0],
            );
            want = "(Simd<i32, N / 4>, Simd<A, N>, Simd<B, N>) Simd<i32, N / 4>, A and B 8-bit ints";
        } else if sr == ir::SR_REDUCE || sr == ir::SR_DOT {
            let n = pick(sr == ir::SR_DOT, 2u32, 1u32);
            let c = sc as u8;
            let rt = if c == ir::SIMD_REDUCE_ADD_OVF || c == ir::SIMD_REDUCE_MUL_OVF {
                BuiltinType::BT_BOOL
            } else if c >= ir::SIMD_ARG_MIN && c <= ir::SIMD_ARG_MAX_NUM {
                BuiltinType::BT_USIZE
            } else {
                v.bt
            };
            let dot_ok = bt_is_float(r.bt) == bt_is_float(v.bt) && bt_is_unsigned(r.bt) == bt_is_unsigned(v.bt) && bt_bytes(
                r.bt,
            ) >= bt_bytes(v.bt);
            ok = ok && np == n && v.k == SG_VEC && (n == 1 || p[1].same(&v)) && r.k == SG_SCALAR && pick(
                n == 1,
                r.bt == rt,
                dot_ok,
            );
            want = if n == 2 {
                "(Simd<T, N>, Simd<T, N>) A, A of T's kind at least as wide"
            } else if rt == BuiltinType::BT_BOOL {
                "(Simd<T, N>) bool"
            } else if rt == BuiltinType::BT_USIZE {
                "(Simd<T, N>) usize"
            } else {
                "(Simd<T, N>) T"
            };
        } else {
            ok = false;
        }
        let cls = if sc >= 0 {
            ir::simd_op(sc as u8).elem
        } else if op >= ir::OP_AND && op <= ir::OP_SHR || op == ir::OP_NOT || op == ir::OP_SHL_SCALAR || op == ir::OP_SHR_SCALAR {
            ir::SE_INT
        } else if op == ir::OP_NEG {
            ir::SE_SIGNED
        } else {
            ir::SE_ANY
        };
        let fl = bt_is_float(v.bt);
        let sg = !fl && !bt_is_unsigned(v.bt);
        if ok && !(cls == ir::SE_ANY || cls == ir::SE_INT && !fl || cls == ir::SE_FLOAT && fl || cls == ir::SE_SIGNED && (fl || sg) || cls == ir::SE_SINT && sg) {
            let sp = self.ast_ref().at_const(owner).span;
            let nm = ir::op_variant(op);
            self.errors.emit_span(
                dc::SIMD_OP_DOES_NOT_APPLY_LANES,
                sp,
                format("'simd::Op::{}' does not apply to lanes of '{}'", nm.as_str(), bt_name(v.bt)),
            );
            return false;
        }
        if want.len() == 0 || !ok {
            let sp = self.ast_ref().at_const(owner).span;
            let nm = ir::op_variant(op);
            if want.len() == 0 {
                self.errors.emit_span(
                    dc::SIMD_OP_HAS_NO_SIMD_IMPL_FORM,
                    sp,
                    format("'simd::Op::{}' has no '@simd_impl' form", nm.as_str()),
                );
            } else {
                self.errors.emit_span(
                    dc::SIMD_IMPL_SIMD_OP_ENTRY_HAS_SIGNATURE,
                    sp,
                    format("a '@simd_impl(simd::Op::{}, ..)' entry has the signature `fn{}`", nm.as_str(), want),
                );
            }
            return false;
        }
        let rb = if sr == ir::SR_RT_INDEX {
            p[(np - 1) as usize].bt
        } else if sr == ir::SR_DOT4 {
            p[2].bt
        } else if sr == ir::SR_CHANGED || op == ir::OP_SIMD + ir::SIMD_GATHER as u32 || op == ir::OP_SIMD + ir::SIMD_SCATTER as u32 {
            p[1].bt
        } else if r.k == SG_VEC || r.k == SG_SCALAR {
            r.bt
        } else if r.k == SG_MASK {
            BuiltinType::BT_BOOL
        } else {
            BuiltinType::BT_VOID
        };
        *key = op as u64 | v.bt as u64 << 16 | rb as u64 << 24 | v.n << 32;
        return true;
    }

    fn tc_discriminant(self: &mut Self, value: NodeId) {
        if self.cir() == null {
            return;
        }
        self.eng_hold(true);
        self.ev_err = false;
        let v = self.ev(self.cur_module(), value);
        if v.kind != iri::IV_INT && !self.ev_err {
            let sp = self.ast_ref().at_const(value).span;
            let why = if self.cir_mut().trap_get().len() != 0 {
                self.cir_mut().trap_detail()
            } else {
                "it does not fold to a constant"
            };
            self.errors.emit_span(
                dc::ENUM_DISCRIMINANT_CANNOT_EVALUATED_COMPILE_TIME,
                sp,
                format("enum discriminant cannot be evaluated at compile time: {}", why),
            );
        }
        self.eng_hold(false);
    }

    fn tc_enum_tags(self: &mut Self, id: NodeId) {
        let agg = self.ast_ref().ext_agg(id);
        if self.cir() == null || agg.is_extern {
            return;
        }
        let ms = agg.members;
        if !self.ast_ref().enum_explicit(id) {
            return;
        }
        let m = self.cur_module();
        let mut seen = Map::<i64, NodeId>::new();
        let mut cur: i64 = 0 - 1;
        let mut lo: i64 = 0;
        let mut hi: i64 = 0;
        let mut ok = true;
        self.eng_hold(true);
        for i in 0..ms.len {
            let vid = self.ast_ref().list(ms)[i as usize];
            if !self.cir_mut().discr(m, vid, cur, &mut cur) {
                ok = false;
                break;
            }
            let nsp = self.ast_ref().at_const(self.ast_ref().at_const(vid).as_data.variant.name).span;
            if cur < -2147483648 || cur > 2147483647 {
                self.errors.emit_span(
                    dc::ENUM_DISCRIMINANT_OUTSIDE_I32_RANGE_C,
                    nsp,
                    format("enum discriminant {} is outside the i32 range of a C enum constant", cur),
                );
                ok = false;
                break;
            }
            lo = pick(i == 0 || cur < lo, cur, lo);
            hi = pick(i == 0 || cur > hi, cur, hi);
            switch seen.get(&cur) {
                Some(prev) => {
                    let psp = self.ast_ref().at_const(self.ast_ref().at_const(*prev).as_data.variant.name).span;
                    self.errors.emit_span(
                        dc::DUPLICATE_ENUM_DISCRIMINANT_VARIANT_ALREADY_HAS,
                        nsp,
                        format(
                            "duplicate enum discriminant {}: variant '{}' already has it",
                            cur,
                            diag::span_str(self.source, psp.start, psp.end),
                        ),
                    );
                },
                None => {
                    seen.insert(cur, vid);
                },
            }
        }
        if ok {
            self.ast_mut().ext_mut(id).aggregate.discr_int = discr_int(lo, hi);
        }
        self.eng_hold(false);
    }

    pub(module) fn tc_check_asm(self: &mut Self, id: NodeId) {
        let d = self.ast_ref().ext(id).asm_stmt;
        let sp = self.ast_ref().at_const(id).span;
        if self.tc_needs_unsafe() {
            self.err_unsafe(sp, "inline assembly");
        }
        self.tc_asm_literal(d.template, "an asm template");
        let mut i: u32 = 0;
        while i < d.outputs.len {
            let c = self.ast_ref().list(d.outputs)[i as usize];
            self.tc_asm_literal(c, "an asm constraint");
            if i + 1 < d.outputs.len {
                let e = self.ast_ref().list(d.outputs)[(i + 1) as usize];
                self.check_expr(e);
                if !self.is_assignable(e) {
                    let esp = self.ast_ref().at_const(e).span;
                    self.errors.emit_span(
                        dc::ASM_OUTPUT_MUST_ASSIGNABLE_PLACE_ASSEMBLY,
                        esp,
                        format("an asm output must be an assignable place (the assembly writes it)"),
                    );
                }
            }
            i = i + 2;
        }
        i = 0;
        while i < d.inputs.len {
            let c = self.ast_ref().list(d.inputs)[i as usize];
            self.tc_asm_literal(c, "an asm constraint");
            if i + 1 < d.inputs.len {
                self.check_expr(self.ast_ref().list(d.inputs)[(i + 1) as usize]);
            }
            i = i + 2;
        }
        for k in 0..d.clobbers.len {
            self.tc_asm_literal(self.ast_ref().list(d.clobbers)[k as usize], "an asm clobber");
        }
    }

    fn tc_asm_literal(self: &mut Self, e: NodeId, what: str) {
        if e == NODE_NONE {
            return;
        }
        self.check_expr(e);
        let n = self.ast_ref().at_const(e);
        let lit = n.kind == NodeKind::NODE_LITERAL && (n.as_literal().token_type == TokenType::StringLiteral || n.as_literal().token_type == TokenType::MatchertextLiteral);
        if !lit {
            let sp = n.span;
            self.errors.emit_span(dc::MUST_STRING_LITERAL, sp, format("{} must be a string literal", what));
        }
    }

    /// Typecheck one top-level or member declaration `id` (function, struct/union, enum, interface,
    /// `extend`, type alias, `const`/`static`, `extern` block, or `static_assert`).
    /// Evaluates attribute expressions first, validates reserved names, resets per-body `icx` state
    /// around function/method bodies, and runs borrowck + contract checks on completed bodies.
    pub(package) fn check_item(self: &mut Self, id: NodeId) {
        self.tc_attr_exprs(id);
        let nk = self.ast_ref().at_const(id).kind;
        if !self.in_extern {
            self.tc_reserved_name(id, nk);
        }
        // Dispatch top-level declaration checking by `NodeKind`.
        switch nk {
            NODE_STATIC_ASSERT => {
                self.check_static_assert(id);
            },
            NODE_FUNCTION => {
                let params = self.ast_ref().ext(id).function.params;
                for i in 0..params.len {
                    self.decl_type(self.ast_ref().list(params)[i as usize]);
                }
                let rets = self.ast_ref().ext(id).function.returns;
                for i in 0..rets.len {
                    let rid = self.ast_ref().list(rets)[i as usize];
                    if self.ast_ref().at_const(rid).kind == NodeKind::NODE_PARAMETER {
                        self.decl_type(rid);
                    } else {
                        let _ = self.resolve_type(rid);
                    }
                }
                let fnd = self.ast_ref().ext(id).function;
                if fnd.is_intrinsic() {
                    self.tc_check_intrinsic(id);
                }
                let naked = (self.ast_ref().unsafe_claims(id) & UNSAFE_NAKED) != 0;
                if naked {
                    self.tc_check_naked(id, fnd);
                }
                self.tc_check_link_section(id, true);
                if fnd.is_variadic() && self.tc_attr(self.cur_module(), id, AttrKind::ATTR_BLOCKING) != null {
                    let sp = self.name_span(fnd.name);
                    self.errors.emit_span(
                        dc::BLOCKING_CANNOT_APPLY_VARIADIC_FUNCTION_ARGUMENTS,
                        sp,
                        format(
                            "'@blocking' cannot apply to a variadic function: its arguments cannot be forwarded to the blocking pool",
                        ),
                    );
                }
                if fnd.is_variadic() && !fnd.is_extern() && params.len == 0 {
                    let sp = self.name_span(fnd.name);
                    self.errors.emit_span(
                        dc::VARIADIC_FUNCTION_NEEDS_LEAST_ONE_FIXED,
                        sp,
                        format("a variadic function needs at least one fixed parameter before '...'"),
                    );
                }
                if self.tc_attr(self.cur_module(), id, AttrKind::ATTR_CALLER_LOCATION) != null {
                    let ok = !fnd.is_variadic() && params.len != 0 && self.tc_is_caller_type(
                        self.decl_type(self.ast_ref().list(params)[(params.len - 1) as usize]),
                    );
                    if !ok {
                        let sp = self.name_span(fnd.name);
                        self.errors.emit_span(
                            dc::CALLER_LOCATION_NEEDS_CALLER_PARAM,
                            sp,
                            format(
                                "'@caller_location' requires a non-variadic function whose last parameter has type 'Caller'",
                            ),
                        );
                    }
                }
                if fnd.is_extern() && self.tc_unsafe_claim(self.cur_module(), id, UNSAFE_SAFE) {
                    self.tc_check_safe_extern(fnd);
                }
                if fnd.is_extern() || self.tc_attr(self.cur_module(), id, AttrKind::ATTR_EXPORT) != null {
                    self.tc_vec_abi(params, fnd.returns);
                }
                if fnd.is_extern() {
                    let mut lsv = lay::Svc::new(self.package);
                    for i in 0..params.len {
                        let pid = self.ast_ref().list(params)[i as usize];
                        let pn9 = self.ast_ref().at_const(pid);
                        if pn9.kind != NodeKind::NODE_PARAMETER {
                            continue;
                        }
                        let pt9 = self.ast_ref().type_of(pn9.as_data.parameter.ty);
                        let lo9 = lsv.layout(self.cur_module(), pt9);
                        if lo9.ok && lo9.size == 0 {
                            let sp9 = self.name_span(fnd.name);
                            self.errors.emit_span(
                                dc::EXTERN_C_FUNCTION_CANNOT_TAKE_ZERO,
                                sp9,
                                format(
                                    "an extern \"C\" function cannot take a zero-sized type by value (C has no representation for it); pass a pointer or a positive-size wrapper",
                                ),
                            );
                            break;
                        }
                    }
                    let rets9 = fnd.returns;
                    if rets9.len == 1 {
                        let r9 = self.ast_ref().list(rets9)[0];
                        let rt9 = self.ast_ref().type_of(self.ast_ref().slot_type_node(r9));
                        let lo9 = lsv.layout(self.cur_module(), rt9);
                        if lo9.ok && lo9.size == 0 {
                            let sp9 = self.name_span(fnd.name);
                            self.errors.emit_span(
                                dc::EXTERN_C_FUNCTION_CANNOT_RETURN_ZERO,
                                sp9,
                                format(
                                    "an extern \"C\" function cannot return a zero-sized type by value (C has no representation for it); return a pointer or a positive-size wrapper",
                                ),
                            );
                        }
                    }
                    lsv.free();
                }
                if span_is(self.source, self.name_span(fnd.name), "main") && self.pkg().is_entry(self.cur_module(), id) {
                    let rets = fnd.returns;
                    let mut rt = TYPE_NONE;
                    if rets.len == 1 {
                        let r0 = self.ast_ref().list(rets)[0];
                        rt = self.resolve_type(self.ast_ref().slot_type_node(r0));
                    }
                    if !self.tc_main_params_ok(params) || rets.len != 1 || rt != Ast::builtin(BuiltinType::BT_I32) {
                        let sp = self.name_span(fnd.name);
                        self.errors.emit_span(
                            dc::MAIN_MUST_DECLARED_FN_MAIN_I32,
                            sp,
                            format("'main' must be declared 'fn main() i32' or 'fn main(argv: Vector<str>) i32'"),
                        );
                    }
                }
                if fnd.is_const() {
                    let mut ncsite = NODE_NONE;
                    for i in 0..params.len {
                        let pid = self.ast_ref().list(params)[i as usize];
                        let tnode = self.ast_ref().slot_type_node(pid);
                        if self.tc_ty_no_const(self.resolve_type(tnode), 0) {
                            ncsite = pid;
                        }
                    }
                    let rets = fnd.returns;
                    for i in 0..rets.len {
                        let rid = self.ast_ref().list(rets)[i as usize];
                        let tnode = self.ast_ref().slot_type_node(rid);
                        if self.tc_ty_no_const(self.resolve_type(tnode), 0) {
                            ncsite = rid;
                        }
                    }
                    if ncsite != NODE_NONE {
                        let sp = self.ast_ref().at_const(ncsite).span;
                        self.errors.emit_span(
                            dc::CONST_FN_SIGNATURE_CANNOT_USE_NO_CONST,
                            sp,
                            format(
                                "a 'const fn' signature cannot use a '@no_const' type: no such value can exist at compile time",
                            ),
                        );
                    }
                }
                let saved = self.icx.current_returns;
                let savedfn = self.icx.current_fn;
                let saved_wm = self.err_wm;
                let saved_pend = replace(&mut self.lt_pend, Vector::<LtPend>::new());
                let saved_pool = replace(&mut self.lt_pool, Vector::<u64>::new());
                let saved_tn = replace(&mut self.lt_tnames, Vector::<u64>::new());
                self.icx.current_returns = fnd.returns;
                self.icx.current_fn = id;
                let g = fnd.is_ghost() as u32;
                let trusted = self.ast_ref().attr_of(id, AttrKind::ATTR_TRUSTED) != null;
                let (tcs, tce) = self.ast_ref().contracts_of(id);
                let ext = fnd.is_extern() && tce > tcs;
                let held = trusted && !fnd.is_ghost() && fnd.body != NODE_NONE && tce > tcs;
                let ic = self.ast_ref().container_of(id);
                let in_iface = ic != NODE_NONE && self.ast_ref().at_const(ic).kind == NodeKind::NODE_INTERFACE;
                if trusted != (fnd.is_ghost() && fnd.body == NODE_NONE && !in_iface || ext || held) {
                    self.errors.emit_span(
                        dc::TRUSTED_PLACE,
                        self.ast_ref().at_const(fnd.name).span,
                        format(
                            "{}",
                            if trusted {
                                "'@trusted' marks a spec function or a lemma without a body, or a function or an extern function with contracts"
                            } else if ext {
                                "an extern function with contracts must be '@trusted': no proof checks them"
                            } else {
                                "a spec function or a lemma without a body must be '@trusted': no proof checks its contracts"
                            },
                        ),
                    );
                }
                self.ghost += g;
                let saved_cr = self.clos_ret_on;
                self.clos_ret_on = false;
                self.err_wm = self.errors.errors.len();
                self.loop_depth = 0;
                if fnd.body == NODE_NONE {
                    self.ast_mut().sink_body = false;
                    let rt = self.tc_result_type(id);
                    self.tc_contracts(id, rt);
                }
                if fnd.body != NODE_NONE && !fnd.is_intrinsic() && !self.in_gen_extend {
                    let whole = fnd.is_unsafe() || naked;
                    if whole {
                        self.icx.unsafe_depth = self.icx.unsafe_depth + 1;
                    }
                    self.ast_mut().sink_body = Ast::in_body(fnd.body);
                    let appended_from = if Ast::in_body(fnd.body) {
                        self.ast_ref().b.nodes.len()
                    } else {
                        self.ast_ref().nodes.len()
                    };
                    let (e0, w0, f0) = (self.errors.errors.len(), self.errors.warns.len(), self.errors.fixes.len());
                    let bsp = self.ast_ref().at_const(fnd.body).span;
                    let simp = unsafe SIMPLIFY && self.tc_simp_at(bsp.start) != self.tc_simp_at(bsp.end);
                    self.ast_mut().tlog_on = simp;
                    let rt = self.tc_result_type(id);
                    self.tc_contracts(id, rt);
                    self.check_stmt(fnd.body);
                    if self.dfr_holes.len() != 0 || self.dfr_errs.len() != 0 {
                        self.tc_dfr_recheck(fnd.body, e0, w0, f0);
                    }
                    self.ast_mut().tlog_on = false;
                    if simp && self.errors.errors.len() == e0 && e0 < diag::ERRORS_MAX {
                        self.tc_simplify(fnd.body);
                    }
                    if unsafe SIMP_CONFIRM && (self.errors.errors.len() > e0 || e0 >= diag::ERRORS_MAX) {
                        let fs = self.ast_ref().at_const(id).span.start;
                        self.ast_mut().simp_errs.push(fs);
                    }
                    self.ast_mut().tlog.clear();
                    self.ast_mut().sink_body = false;
                    self.tc_record_free_touches(id, fnd, appended_from);
                    if whole {
                        self.icx.unsafe_depth = self.icx.unsafe_depth - 1;
                    }
                    if !naked && self.errors.errors.len() == self.err_wm {
                        let nsp = self.name_span(fnd.name);
                        self.tc_end_returns(fnd.returns, fnd.body, nsp, "function");
                    }
                }
                let modeled = fnd.is_extern() && fnd.body != NODE_NONE;
                if (fnd.is_const() || modeled) && fnd.body != NODE_NONE && !naked {
                    self.ev_err = false;
                    if self.cir() != null && self.fn_recheck_as(self.cur_module(), id) == iri::FX_NO && !self.ev_err {
                        let sp = self.name_span(fnd.name);
                        let mut cstart = sp.start;
                        let mut cend = sp.end;
                        let mut i = sp.start as usize;
                        while i > 0 && (self.source[i - 1] == b' ' || self.source[i - 1] == b'\t' || self.source[i - 1] == b'\n' || self.source[i - 1] == b'\r') {
                            i = i - 1;
                        }
                        if i >= 2 && self.source[i - 2] == b'f' && self.source[i - 1] == b'n' {
                            let mut j = i - 2;
                            while j > 0 && (self.source[j - 1] == b' ' || self.source[j - 1] == b'\t' || self.source[j - 1] == b'\n' || self.source[j - 1] == b'\r') {
                                j = j - 1;
                            }
                            if j >= 5 && diag::span_str(self.source, (j - 5) as u32, j as u32) == "const" {
                                cstart = (j - 5) as u32;
                                cend = j as u32;
                            }
                        }
                        let mut why: str = "cannot be evaluated at compile time";
                        let mut rsite = NODE_NONE;
                        let cm = self.cur_module();
                        let r = self.cir_mut().fx_no_reason(cm, id);
                        if r != null {
                            let rr = unsafe &*r;
                            why = rr.why;
                            rsite = rr.site;
                        }
                        self.errors.emit(
                            dc::FUNCTION_DECLARED_BUT,
                            cstart,
                            cend - cstart,
                            format(
                                "function '{}' is declared '{}' but {}",
                                diag::span_str(self.source, sp.start, sp.end),
                                if modeled {
                                    "@unsafe(const)"
                                } else {
                                    "const fn"
                                },
                                why,
                            ),
                        );
                        if rsite != NODE_NONE {
                            let ss = self.ast_ref().at_const(rsite).span;
                            let line = diag::line_of(self.source, ss.start);
                            self.errors.note(
                                format(
                                    "disqualified at '{}' (line {})",
                                    diag::span_str(self.source, ss.start, ss.end),
                                    line,
                                ),
                            );
                        }
                    }
                }
                self.loop_depth = 0;
                self.ghost -= g;
                self.clos_ret_on = saved_cr;
                self.icx.current_returns = saved;
                self.icx.current_fn = savedfn;
                self.err_wm = saved_wm;
                self.lt_pend = saved_pend;
                self.lt_pool = saved_pool;
                self.lt_tnames = saved_tn;
            },
            NODE_STRUCT | NODE_ENUM => {
                let agg = self.ast_ref().ext_agg(id);
                let members = agg.members;
                let packed = nk == NodeKind::NODE_STRUCT && self.tc_attr(self.cur_module(), id, AttrKind::ATTR_PACKED) != null;
                if agg.is_generative {
                    self.tc_gen_validate_list(members, false);
                    if agg.generics.len == 0 {
                        let cm9 = self.cur_module();
                        let sty = self.ast_mut().intern_type(
                            Ty {
                                kind: TYPE_STRUCT,
                                qualifier: 0,
                                concrete: true,
                                module: cm9,
                                as_data: TyAs { decl: id },
                            },
                        );
                        let sp = self.ast_ref().at_const(id).span;
                        let _ = self.tc_gen_expand(sty, sp, true);
                    }
                    return;
                }
                if agg.is_tuple {
                    for i in 0..members.len {
                        let mid = self.ast_ref().list(members)[i as usize];
                        let ft = self.resolve_type(mid);
                        self.tc_no_reg(mid, ft);
                        if packed {
                            self.tc_packed_field(mid, ft);
                        }
                    }
                } else {
                    for i in 0..members.len {
                        let mid = self.ast_ref().list(members)[i as usize];
                        let mn = *self.ast_ref().at_const(mid);
                        if mn.kind == NodeKind::NODE_FIELD {
                            self.tc_custom_attrs(mid);
                            let ft = self.decl_type(mid);
                            self.tc_no_reg(mn.as_data.field.ty, ft);
                            if ft != TYPE_NONE && self.tc_attr(self.cur_module(), mid, AttrKind::ATTR_OWNED) != null && self.type_at(
                                ft,
                            ).kind != TypeKind::TYPE_POINTER {
                                self.errors.emit_span(
                                    dc::OWNED_APPLIES_RAW_POINTER_FIELD,
                                    self.ast_ref().at_const(mn.as_data.field.ty).span,
                                    format("'@owned' applies to a raw pointer field ('*mut T' or '*const T')"),
                                );
                            }
                            if packed {
                                self.tc_packed_field(mn.as_data.field.ty, ft);
                            }
                            if agg.is_extern && nk == NodeKind::NODE_STRUCT {
                                self.tc_header_field(id, mid, ft);
                            }
                        } else {
                            self.tc_custom_attrs(mid);
                            if mn.as_data.variant.value != NODE_NONE {
                                let ct0 = self.ct_n;
                                let cx0 = self.ct_ctx;
                                self.ct_ctx = "enum discriminant cannot be evaluated at compile time";
                                let vt = self.check_expr(mn.as_data.variant.value);
                                self.ct_ctx = cx0;
                                if vt != TYPE_NONE && !self.is_int(vt) {
                                    let sp = self.ast_ref().at_const(mn.as_data.variant.value).span;
                                    self.errors.emit_span(
                                        dc::ENUM_DISCRIMINANT_MUST_INTEGER,
                                        sp,
                                        format("enum discriminant must be an integer"),
                                    );
                                } else if vt != TYPE_NONE && self.ct_n == ct0 {
                                    self.tc_discriminant(mn.as_data.variant.value);
                                }
                            }
                            let payload = mn.as_data.variant.payload;
                            for j in 0..payload.len {
                                let plid = self.ast_ref().list(payload)[j as usize];
                                if self.ast_ref().at_const(plid).kind == NodeKind::NODE_FIELD {
                                    self.tc_custom_attrs(plid);
                                    let pt = self.decl_type(plid);
                                    self.tc_no_reg(self.ast_ref().at_const(plid).as_data.field.ty, pt);
                                } else {
                                    let pt = self.resolve_type(plid);
                                    self.tc_no_reg(plid, pt);
                                }
                            }
                        }
                    }
                }
                if self.ast_ref().at_const(id).kind == NodeKind::NODE_ENUM {
                    self.tc_enum_tags(id);
                    for i in 0..members.len {
                        let vid = self.ast_ref().list(members)[i as usize];
                        self.tc_ordered_fields(self.ast_ref().at_const(vid).as_data.variant.payload, "");
                    }
                } else {
                    self.tc_ordered(id, agg, packed);
                }
                let mut seen = Vector::<TypeId>::new();
                let mut stack = Vector::<TypeId>::new();
                let no_params = Defs8 {};
                let no_args = Tys8 {};
                let held = self.tc_holds_by_value(
                    self.cur_module(),
                    id,
                    &no_params,
                    &no_args,
                    0,
                    self.cur_module(),
                    id,
                    0,
                    &mut seen,
                    &mut stack,
                );
                if held == 1 {
                    let sp = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::TYPE_EMBEDS_ITSELF_VALUE_SO_WOULD,
                        sp,
                        format("this type embeds itself by value, so it would have infinite size"),
                    );
                    self.errors.note(format("break the cycle with a pointer ('*mut T'), a reference, or 'Box<T>'"));
                } else if held == -1 {
                    let sp = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::TYPE_HOLDS_MORE_THAN_NESTED_AGGREGATES,
                        sp,
                        format("this type holds more than {} nested aggregates by value", BYVAL_MAX_DEPTH),
                    );
                    self.errors.note(
                        format("a generic type that holds itself with a growing type argument has infinite size"),
                    );
                }
                if self.lint && agg.generics.len == 0 && agg.is_union {
                    self.tc_lint_missing_free(id);
                }
                if nk == NodeKind::NODE_STRUCT && self.tc_attr(self.cur_module(), id, AttrKind::ATTR_ATTRIBUTE) != null {
                    if self.tc_attr(self.cur_module(), id, AttrKind::ATTR_NO_CONST) != null {
                        self.errors.emit_span(
                            dc::MISPLACED_ATTRIBUTE,
                            self.ast_ref().at_const(id).span,
                            format("an '@attribute' struct cannot be '@no_const'"),
                        );
                    } else if agg.generics.len == 0 {
                        let sty = self.named_type_of(self.cur_module(), id);
                        if !self.tc_copy_marker(sty, 0) {
                            self.errors.emit_span(
                                dc::MISPLACED_ATTRIBUTE,
                                self.ast_ref().at_const(id).span,
                                format(
                                    "an '@attribute' struct must be 'Copy' (cannot hold owning types; use 'str<\\'static>' or 'Slice<\\'static, T>')",
                                ),
                            );
                        }
                    }
                }
            },
            NODE_INTERFACE => {
                self.tc_record_supers(id);
                self.check_associated(self.ast_ref().ext(id).interface_def.items);
            },
            NODE_EXTEND => {
                let tgt = self.ast_ref().ext(id).extend_def.target_type;
                let td = self.ast_ref().resolution_def(tgt);
                if td.node != NODE_NONE && self.mod_ast_ref(td.module).at_const(td.node).kind == NodeKind::NODE_TYPE_ALIAS && self.mod_ast_ref(
                    td.module,
                ).at_const(td.node).as_data.type_alias.generics.len > 0 {
                    let sp = self.ast_ref().at_const(tgt).span;
                    self.errors.emit_span(
                        dc::GENERIC_TYPE_ALIAS_CANNOT_EXTENDED_EXTEND,
                        sp,
                        format("a generic type alias cannot be extended; extend the aliased type"),
                    );
                    return;
                }
                let saved = self.current_self;
                let saved_impl = self.current_extend;
                let saved_ge = self.in_gen_extend;
                let ext_gen = self.ast_ref().ext_extend(id).is_generative;
                self.current_self = self.ast_ref().resolution(tgt);
                self.current_extend = id;
                self.in_gen_extend = td.node != NODE_NONE && self.tc_is_gen_struct(td.module, td.node) || ext_gen;
                self.tc_check_ext_target(id);
                self.tc_check_receivers(id);
                if self.ast_ref().ext(id).extend_def.interface_type != NODE_NONE {
                    self.check_extend_conformance(id);
                } else {
                    self.check_dup_items(id);
                }
                if ext_gen {
                    self.tc_gen_validate_list(self.ast_ref().ext(id).extend_def.items, false);
                    if self.ast_ref().ext(id).extend_def.generics.len == 0 && td.node != NODE_NONE && !self.tc_is_gen_struct(
                        td.module,
                        td.node,
                    ) {
                        let tgt_ty = self.resolve_type(tgt);
                        if !untyped(tgt_ty) {
                            let _ = self.tc_gen_ext_expand(tgt_ty, self.ast_ref().at_const(id).span, true);
                        }
                    }
                }
                self.check_associated(self.ast_ref().ext(id).extend_def.items);
                self.current_self = saved;
                self.current_extend = saved_impl;
                self.in_gen_extend = saved_ge;
            },
            NODE_CONST => {
                let declared = self.decl_type(id);
                self.check_const_decl(id, declared);
            },
            NODE_TYPE_ALIAS => {
                self.opq_target = true;
                let _ = self.resolve_type(self.ast_ref().at_const(id).as_data.type_alias.ty);
            },
            NODE_EXTERN_BLOCK => {
                let ie = self.in_extern;
                self.in_extern = true;
                self.check_associated(self.ast_ref().at_const(id).as_data.extern_block.items);
                self.in_extern = ie;
            },
            _ => {},
        }
    }

    fn check_associated(self: &mut Self, items: NodeList) {
        let saved = self.cur_item;
        for i in 0..items.len {
            let mid = self.ast_ref().list(items)[i as usize];
            if saved != loader::ITEM_NONE {
                let rec = self.pkg().item_of(self.cur_module(), mid);
                if rec != loader::ITEM_NONE {
                    self.cur_item = rec;
                }
            }
            self.check_item(mid);
        }
        self.cur_item = saved;
    }

    @cold
    pub(module) fn tc_mark_mut_used(self: &mut Self, decl: NodeId) {
        if self.lint {
            self.mut_used.push(decl);
        }
    }

    @cold
    pub(module) fn tc_lint_pair_fix(self: &mut Self, from: u32, to: u32) {
        let mut j = from;
        while j < to {
            if self.source[j as usize] == b'(' || self.source[j as usize] == b')' {
                return;
            }
            j = j + 1;
        }
        if from < to {
            self.errors.fix(from, to, 0);
        }
    }

    pub(module) fn tc_lint_bare_variant(self: &mut Self, id: NodeId, expected: TypeId) {
        let n = *self.ast_ref().at_const(id);
        let mem = n.as_data.member.member;
        let mut obj = n.as_data.member.object;
        let vd = self.ast_ref().resolution_def(mem);
        let msp = self.name_span(mem);
        if vd.node == NODE_NONE || self.mod_ast_ref(vd.module).at_const(vd.node).kind != NodeKind::NODE_VARIANT || n.span.start == msp.start || self.ast_ref().bare_taken.contains(
            &id,
        ) {
            return;
        }
        let spec = self.ast_ref().at_const(obj).kind == NodeKind::NODE_GENERIC_SPECIALIZATION;
        if spec {
            obj = self.ast_ref().at_const(obj).as_data.specialization.expression;
        }
        let ed = self.ast_ref().resolution_def(obj);
        if self.ast_ref().at_const(obj).kind != NodeKind::NODE_IDENTIFIER || ed.node == NODE_NONE {
            return;
        }
        let mut em: ModuleId = 0;
        let mut edecl = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        let by_expected = expected != TYPE_NONE && self.aggregate_of(
            self.strip(expected),
            &mut em,
            &mut edecl,
            &mut gp,
            &mut ga,
            &mut gn,
        ) && em == ed.module && edecl == ed.node;
        let name = self.source.slice(msp.start as usize, msp.end as usize);
        let prelude = (is_ph(ed, self.ph_option) && (name == "Some" || name == "None") || is_ph(ed, self.ph_result) && (name == "Ok" || name == "Err")) && !spec;
        if !by_expected && !prelude {
            return;
        }
        self.errors.warn_span(
            dc::REDUNDANT_ENUM_QUALIFIER,
            tok::Span { start: n.span.start, end: msp.end },
            format("write '{}': the variant resolves without its enum here", name),
        );
        self.errors.fix(n.span.start, msp.start, 0);
    }

    pub(module) fn tc_lint_view_arg(self: &mut Self, pt: TypeId, aid: NodeId) bool {
        let n = *self.ast_ref().at_const(aid);
        if n.kind != NodeKind::NODE_CALL || n.as_data.call.args.len != 0 {
            return false;
        }
        let c = *self.ast_ref().at_const(n.as_data.call.callee);
        if c.kind != NodeKind::NODE_MEMBER || c.as_member().path || c.as_data.member.targs.len != 0 {
            return false;
        }
        let md = self.ast_ref().resolution_def(c.as_data.member.member);
        let x = self.ast_ref().type_of(c.as_data.member.object);
        if md.node == NODE_NONE || untyped(x) || self.type_at(x).kind == TypeKind::TYPE_REFERENCE || self.type_at(x).kind == TypeKind::TYPE_POINTER || !self.is_place(
            c.as_data.member.object,
        ) {
            return false;
        }
        let msp = self.name_span(c.as_data.member.member);
        let mname = self.source.slice(msp.start as usize, msp.end as usize);
        let mutable = mname == "as_mut_slice";
        if mname != "as_str" && mname != "as_slice" && !mutable {
            return false;
        }
        let vm = self.tc_view_method(self.tc_ref(x, mutable), pt);
        if vm.node != md.node || vm.module != md.module {
            return false;
        }
        let osp = self.ast_ref().at_const(c.as_data.member.object).span;
        let mut text = String::from_str(pick(mutable, "&mut ", "&"));
        text.push_str(self.source.slice(osp.start as usize, osp.end as usize));
        self.errors.warn_span(
            dc::VIEW_METHOD_ARGUMENT,
            n.span,
            format("write '{}': the argument converts to the view it needs", text.as_str()),
        );
        self.errors.fix_replace(n.span.start, n.span.end, text);
        return true;
    }

    pub(module) fn tc_lint_unnecessary_deref(self: &mut Self, obj_node: NodeId) {
        let on = *self.ast_ref().at_const(obj_node);
        if on.kind != NodeKind::NODE_UNARY || on.as_unary().op != TokenType::Star {
            return;
        }
        let operand = on.as_data.unary.operand;
        if operand == NODE_NONE {
            return;
        }
        let ot = self.ast_ref().type_of(operand);
        if ot == TYPE_NONE || self.type_at(ot).kind != TypeKind::TYPE_REFERENCE || self.through_raw_pointer(ot) {
            return;
        }
        let star = on.span.start;
        let n = self.source.len();
        let mut lp = star;
        while lp > 0 && (self.source[(lp - 1) as usize] == b' ' || self.source[(lp - 1) as usize] == b'\t') {
            lp = lp - 1;
        }
        if lp == 0 || self.source[(lp - 1) as usize] != b'(' {
            return;
        }
        lp = lp - 1;
        let mut depth: i32 = 0;
        let mut j = lp;
        let mut rpe: u32 = 0;
        while j as usize < n {
            let c = self.source[j as usize];
            if c == b'"' || c == b'\'' {
                j = j + 1;
                while j as usize < n {
                    let d = self.source[j as usize];
                    if d == b'\\' {
                        j = j + 2;
                        continue;
                    }
                    j = j + 1;
                    if d == c {
                        break;
                    }
                }
                continue;
            }
            if c == b'(' {
                depth = depth + 1;
            } else if c == b')' {
                depth = depth - 1;
                if depth == 0 {
                    rpe = j + 1;
                    break;
                }
            }
            j = j + 1;
        }
        if rpe == 0 {
            return;
        }
        let mut ts = star + 1;
        while ts < rpe - 1 && (self.source[ts as usize] == b' ' || self.source[ts as usize] == b'\t') {
            ts = ts + 1;
        }
        let mut te = rpe - 1;
        while te > ts && (self.source[(te - 1) as usize] == b' ' || self.source[(te - 1) as usize] == b'\t') {
            te = te - 1;
        }
        self.errors.warn(
            dc::UNNECESSARY_DEREF_AUTO_DEREFS_RECEIVER_SO,
            lp,
            rpe - lp,
            format("unnecessary deref: '.' auto-derefs the receiver, so '(*...)' is redundant"),
        );
        self.errors.fix_replace(lp, rpe, String::from_str(diag::span_str(self.source, ts, te)));
    }

    @cold
    fn tc_lint_mut_fix(self: &mut Self, nsp: tok::Span) {
        let mut i = nsp.start as usize;
        while i > 0 && (self.source[i - 1] == b' ' || self.source[i - 1] == b'\t' || self.source[i - 1] == b'\n' || self.source[i - 1] == b'\r') {
            i = i - 1;
        }
        if i >= 3 && self.source[i - 3] == b'm' && self.source[i - 2] == b'u' && self.source[i - 1] == b't' {
            self.errors.fix((i - 3) as u32, nsp.start, 0);
        }
    }

    fn tc_record_free_touches(self: &mut Self, fnid: NodeId, fnd: FunctionData, appended_from: usize) {
        if fnd.params.len == 0 || fnd.body == NODE_NONE {
            return;
        }
        let nsp = self.ast_ref().at_const(fnd.name).as_data.name.text;
        if self.source.slice(nsp.start as usize, nsp.end as usize) != "free" {
            return;
        }
        let bsp = self.ast_ref().at_const(fnd.body).span;
        let m = self.cur_module();
        let tag = fnd.body & NODE_BODY;
        let root = (fnd.body & NODE_BODY_MASK) as usize;
        let mut lo = root;
        while lo > 0 && self.ast_ref().at_const((lo - 1) as NodeId | tag).span.start >= bsp.start {
            lo -= 1;
        }
        let end = if tag != 0 {
            self.ast_ref().b.nodes.len()
        } else {
            self.ast_ref().nodes.len()
        };
        let mut i = lo;
        while i < end {
            if i > root && i < appended_from {
                i = appended_from;
                continue;
            }
            let d = self.ast_ref().resolution_def(i as NodeId | tag);
            if d.module == m && d.node != NODE_NONE {
                self.ast_mut().record_free_touch(fnid, d.node);
            }
            i += 1;
        }
    }

    fn tc_lint_unneeded_mut(self: &mut Self) {
        let n = self.ast_ref().nnodes();
        let mut used = Vector::<bool>::new();
        let mut marked = Vector::<bool>::new();
        used.resize_default(n);
        marked.resize_default(n);
        for k in 0..n {
            let i = self.ast_ref().nth_id(k);
            let d = self.ast_ref().resolution_def(i);
            if d.node != NODE_NONE && d.module == self.cur_module() && self.ast_ref().valid(d.node) && i != d.node {
                used.set(self.ast_ref().dense(d.node), true);
            }
        }
        for i in 0..self.mut_used.len() {
            if self.ast_ref().valid(self.mut_used[i]) {
                marked.set(self.ast_ref().dense(self.mut_used[i]), true);
            }
        }
        let mut gen_ext_spans = Vector::<Span>::new();
        if self.pkg().has_gen_syntax {
            let items = self.ast_ref().at_const(self.ast_ref().root).as_data.program.items;
            for ei in 0..items.len {
                let it = self.ast_ref().list(items)[ei as usize];
                if self.ast_ref().at_const(it).kind == NodeKind::NODE_EXTEND {
                    let tgt = self.ast_ref().ext(it).extend_def.target_type;
                    let td = self.ast_ref().resolution_def(tgt);
                    if td.node != NODE_NONE && self.tc_is_gen_struct(td.module, td.node) {
                        gen_ext_spans.push(self.ast_ref().at_const(it).span);
                    }
                }
            }
        }
        for k9 in 1..n {
            if !used[k9] || marked[k9] {
                continue;
            }
            let i = self.ast_ref().nth_id(k9);
            let nd = *self.ast_ref().at_const(i);
            let mut nn = NODE_NONE;
            if nd.kind == NodeKind::NODE_LET && nd.as_let().is_mutable && nd.as_data.let_stmt.name != NODE_NONE {
                nn = nd.as_data.let_stmt.name;
            } else if nd.kind == NodeKind::NODE_PARAMETER && nd.as_parameter().is_mutable {
                nn = nd.as_data.parameter.name;
            } else if nd.kind == NodeKind::NODE_PATTERN_NAME && nd.as_data.pattern.name != NODE_NONE && self.ast_ref().at_const(
                nd.as_data.pattern.name,
            ).as_name().is_mutable {
                nn = nd.as_data.pattern.name;
            } else if nd.kind == NodeKind::NODE_IDENTIFIER && nd.as_name().is_mutable {
                nn = i;
            }
            if nn != NODE_NONE {
                let sp = self.ast_ref().at_const(nn).as_data.name.text;
                let mut in_gen_ext = false;
                for gi in 0..gen_ext_spans.len() {
                    let gs = gen_ext_spans[gi];
                    if sp.start >= gs.start && sp.end <= gs.end {
                        in_gen_ext = true;
                        break;
                    }
                }
                if !in_gen_ext && sp.end > sp.start && self.source[sp.start as usize] != b'_' && !self.ast_ref().bc_removed_name(
                    self.source.slice(sp.start as usize, sp.end as usize),
                ) {
                    self.errors.warn_span(
                        dc::DOES_NOT_NEED_MUTABLE,
                        sp,
                        format("'{}' does not need to be mutable", diag::span_str(self.source, sp.start, sp.end)),
                    );
                    self.tc_lint_mut_fix(sp);
                }
            }
        }
    }

    /// Typecheck all top-level items and orphan nodes in declaration order, run module lints,
    /// and finalize diagnostics in place inside `Package.modules`.
    pub(package) fn check(self: &mut Self) {
        self.check_open();
        let m = self.cur_module();
        let items = self.ast_ref().at_const(self.ast_ref().root).as_data.program.items;
        let mut outs = Vector::<diag::Errors>::with_capacity(items.len as usize);
        for i in 0..items.len {
            let it9 = self.ast_ref().list(items)[i as usize];
            let rec = self.pkg().item_of(m, it9);
            if loader::poll_stop() {} else if rec != loader::ITEM_NONE {
                self.check_one(it9, self.pkg().sched.top_lo[rec as usize]);
            } else if self.ast_ref().at_const(it9).kind == NodeKind::NODE_EXTERN_BLOCK {
                let inner = self.ast_ref().at_const(it9).as_data.extern_block.items;
                let ie = self.in_extern;
                self.in_extern = true;
                for j in 0..inner.len {
                    let mid = self.ast_ref().list(inner)[j as usize];
                    let mrec = self.pkg().item_of(m, mid);
                    if mrec != loader::ITEM_NONE {
                        self.check_one(mid, self.pkg().sched.top_lo[mrec as usize]);
                    }
                }
                self.in_extern = ie;
            }
            outs.push(replace(&mut self.errors, diag::Errors::new()));
        }
        self.check_orphans();
        let mut oi: usize = 0;
        for i in 0..items.len {
            let it9 = self.ast_ref().list(items)[i as usize];
            self.errors.append(outs.index_mut(i as usize));
            if self.pkg().item_of(m, it9) == loader::ITEM_NONE && oi < self.orphan_errs.len() {
                self.errors.append(self.orphan_errs.index_mut(oi));
                oi += 1;
            }
        }
        self.orphan_errs.clear();
        self.check_close();
    }

    /// Initialize item-schedule metadata (if absent) and module type/step side tables before `check_one`.
    pub(package) fn check_open(self: &mut Self) {
        if !self.pkg().sched.built {
            gitems::open(self.pkg_mut());
        }
        self.ast_mut().init_types();
        self.ast_mut().clear_steps();
    }

    /// Check top-level item `it9` whose module-arena range starts strictly after `lo`.
    /// Transitions item readiness `IS_CHECKING` -> `IS_CHECKED` so CTFE only evaluates checked bodies.
    pub(package) fn check_one(self: &mut Self, it9: NodeId, lo: NodeId) {
        let mut t0: u64 = 0;
        self.cur_top = it9;
        self.cur_lo = lo;
        let rec9 = self.pkg().item_of(self.cur_module(), it9);
        if rec9 != loader::ITEM_NONE {
            self.pkg_mut().set_item_state_deep(rec9, loader::IS_CHECKING);
        }
        if self.pkg().icost_on {
            t0 = std::parallel::platform::now_ns();
        }
        self.cur_item = rec9;
        self.reach_ready();
        self.tc_check_bindings(lo, it9);
        self.check_item(it9);
        if rec9 != loader::ITEM_NONE {
            self.tc_publish_steps(rec9);
        }
        if t0 != 0 {
            let cm = self.cur_module();
            self.pkg_mut().icost_tc.push(cm as u64 << 32 | it9 as u64);
            self.pkg_mut().icost_tc.push(std::parallel::platform::now_ns() - t0);
        }
        if rec9 != loader::ITEM_NONE {
            self.pkg_mut().set_item_state_deep(rec9, loader::IS_CHECKED);
        }
        self.cur_item = loader::ITEM_NONE;
        self.cur_top = NODE_NONE;
        self.cur_lo = 0;
    }

    /// Run whole-module lints and finalize diagnostics after all items and orphans are checked.
    /// Generic instance methods instantiate lazily on demand; eager interning can diverge on
    /// polymorphic recursion.
    pub(package) fn check_close(self: &mut Self) {
        assert(self.st_pend.len() == 0, "every const-generic step is published with its item's check");
        if self.lint {
            self.tc_lint_unneeded_mut();
        }
        let mut file: str = "";
        if self.cur_module() as usize < self.pkg_count() {
            file = self.pkg().modules[self.cur_module() as usize].file.as_str();
        }
        self.errors.finalize(self.source, file);
        if unsafe TS_ON {
            ts_add(TS_LOWER_MEMO_N, self.lower_memo.len() as u64);
        }
    }

    /// Check top-level non-item nodes (such as `static_assert`) after all items in the module,
    /// storing each node's diagnostics in `orphan_errs` in declaration order.
    pub(package) fn check_orphans(self: &mut Self) {
        if !self.pkg().sched.built {
            return;
        }
        let m = self.cur_module();
        let i0 = self.pkg().idx().mod_items[m as usize];
        let i1 = self.pkg().idx().mod_items[m as usize + 1];
        let items = self.ast_ref().at_const(self.ast_ref().root).as_data.program.items;
        let mut prev: NodeId = 0;
        let mut set = false;
        for i in 0..items.len {
            let it9 = self.ast_ref().list(items)[i as usize];
            if self.pkg().item_of(m, it9) != loader::ITEM_NONE {
                prev = it9;
                continue;
            }
            if !set && i1 != i0 {
                let p = unsafe &*self.package;
                if p.sched.ncomp != 0 {
                    self.reach.of_module(p, m as usize);
                }
                self.cur_item = i1 - 1;
            }
            set = true;
            self.cur_top = it9;
            self.cur_lo = prev;
            let held = replace(&mut self.errors, diag::Errors::new());
            self.check_item(it9);
            let mine = replace(&mut self.errors, held);
            self.orphan_errs.push(mine);
            prev = it9;
        }
        self.cur_item = loader::ITEM_NONE;
        self.cur_top = NODE_NONE;
        self.cur_lo = 0;
    }

    pub(module) fn tc_soa_of(self: &Self, ty: TypeId, elem_ty: &mut TypeId, w_ty: &mut TypeId) u8 {
        if !self.has_gen_syntax || ty == TYPE_NONE || ty == TYPE_ERROR {
            return loader::SOA_NONE;
        }
        let t = self.type_at(ty);
        if t.kind != TypeKind::TYPE_INSTANCE {
            return loader::SOA_NONE;
        }
        let ti = self.ast_ref().instance(t.as_data.inst);
        let sk = self.pkg().soa_kind(t.module, ti.decl);
        if sk == loader::SOA_NONE || ti.n == 0 {
            return loader::SOA_NONE;
        }
        *elem_ty = ti.args[0];
        if (sk == loader::SOA_AOSOA || sk == loader::SOA_ARRAY) && ti.n >= 2 {
            *w_ty = ti.args[1];
        } else {
            *w_ty = TYPE_NONE;
        }
        return sk;
    }

    pub(module) fn tc_soa_slice_mut_type(self: &mut Self, elem: TypeId) TypeId {
        let sm = self.pkg().soa_mod();
        if sm == 0xFFFF || elem == TYPE_NONE {
            return TYPE_NONE;
        }
        let src = self.mod_src(sm);
        let items = self.mod_ast_ref(sm).at_const(self.mod_ast_ref(sm).root).as_data.program.items;
        for i in 0..items.len {
            let it = self.mod_ast_ref(sm).list(items)[i as usize];
            if self.mod_ast_ref(sm).at_const(it).kind == NodeKind::NODE_STRUCT {
                let nm = self.mod_ast_ref(sm).ext_name(it);
                if nm != NODE_NONE {
                    let sp = self.mod_ast_ref(sm).at_const(nm).as_data.name.text;
                    if src.slice(sp.start as usize, sp.end as usize) == "SoASliceMut" {
                        let mut ta = Tys8 {};
                        ta[0] = elem;
                        return self.ast_mut().intern_instance(sm, it, ta.as_slice()[0..1]);
                    }
                }
            }
        }
        return TYPE_NONE;
    }

    pub(module) fn tc_check_aosoa_width(self: &mut Self, d: DefId, arg_idx: u32, ty: TypeId, m: ModuleId, aid: NodeId) {
        if arg_idx != 1 || !self.has_gen_syntax || ty == TYPE_NONE || ty == TYPE_ERROR {
            return;
        }
        if self.pkg().soa_kind(d.module, d.node) != loader::SOA_AOSOA {
            return;
        }
        let t = self.type_at(ty);
        if t.kind != TypeKind::TYPE_CONST {
            return;
        }
        let w = t.as_data.value;
        if w > 0 && (w & w - 1) == 0 {
            return;
        }
        let rkey = m as u64 << 32 | aid as u64;
        if self.reported.contains(&rkey) {
            return;
        }
        self.reported.insert(rkey);
        let sp = self.mod_ast_ref(m).at_const(aid).span;
        self.errors.emit_span(
            dc::SOA_AOSOA_WIDTH_NOT_POWER_OF_TWO,
            sp,
            format("AoSoA tile width 'W' must be a non-zero power of two (got {})", w),
        );
    }

    pub(module) fn tc_is_soa_virtual(self: &Self, node: NodeId) bool {
        let a = self.ast_ref();
        if a.soa_elem_idx(node) >= 0 {
            return true;
        }
        if a.at_const(node).kind == NodeKind::NODE_IDENTIFIER {
            let d = a.resolution_def(node);
            if d.node != NODE_NONE && d.module == self.cur_module() && a.at_const(d.node).kind == NodeKind::NODE_FOR {
                return a.soa_for_idx(d.node) >= 0;
            }
        }
        return false;
    }

    pub(module) fn tc_method_takes_mut_self(self: &mut Self, mhit: DefId) bool {
        if self.mod_ast_ref(mhit.module).at_const(mhit.node).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let ps = self.mod_ast_ref(mhit.module).ext(mhit.node).function.params;
        if ps.len == 0 {
            return false;
        }
        let p0 = self.mod_ast_ref(mhit.module).list(ps)[0];
        let pt = self.decl_type_in(mhit.module, p0);
        if pt == TYPE_NONE {
            return false;
        }
        let py = self.type_at(pt);
        return py.kind == TypeKind::TYPE_REFERENCE && py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
    }

    pub(module) fn tc_soa_find_elem_field(
        self: &mut Self,
        elem_ty: TypeId,
        name: Span,
        out_fty: &mut TypeId,
        out_idx: &mut u32,
        out_tup: &mut bool,
    ) bool {
        let mut emod: ModuleId = 0;
        let mut edecl = NODE_NONE;
        let mut egp = Defs8 {};
        let mut ega = Tys8 {};
        let mut egn: i32 = 0;
        if !self.aggregate_of(elem_ty, &mut emod, &mut edecl, &mut egp, &mut ega, &mut egn) {
            return false;
        }
        if self.mod_ast_ref(emod).at_const(edecl).kind != NodeKind::NODE_STRUCT || self.mod_ast_ref(emod).ext_agg(edecl).is_union {
            return false;
        }
        if self.tc_is_gen_struct(emod, edecl) {
            let gi = self.tc_gen_expand(elem_ty, name, true);
            if gi < 0 {
                return false;
            }
            let ms = self.source.slice(name.start as usize, name.end as usize);
            let nf = self.gen_infos[gi as usize].fields.len();
            for k in 0..nf {
                let gf = self.gen_infos[gi as usize].fields.at(k);
                if gf.name.as_str() == ms {
                    if !self.vis_seen(gf.tmpl_mod, gf.tmpl_vis) || !self.vis_seen(gf.src_mod, gf.src_vis) {
                        let evis = gf.vis;
                        self.errors.emit_span(
                            dc::INACCESSIBLE_FIELD,
                            name,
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
                    *out_fty = gf.ty;
                    *out_idx = gf.index;
                    *out_tup = false;
                    return true;
                }
            }
            return false;
        }
        let members = self.mod_ast_ref(emod).ext(edecl).aggregate.members;
        if self.mod_ast_ref(emod).ext_agg(edecl).is_tuple {
            let mut digits = name.end > name.start && name.end - name.start <= 2;
            let mut di = name.start;
            while di < name.end && digits {
                if self.source[di as usize] < b'0' || self.source[di as usize] > b'9' {
                    digits = false;
                }
                di += 1;
            }
            if !digits {
                return false;
            }
            let mut idx: u32 = 0;
            let mut k = name.start;
            while k < name.end {
                idx = idx * 10 + (self.source[k as usize] - b'0') as u32;
                k += 1;
            }
            if idx >= members.len {
                return false;
            }
            let tnode = self.mod_ast_ref(emod).list(members)[idx as usize];
            *out_fty = self.subst_type(self.node_type_in(emod, tnode), &egp[0], &ega[0], egn);
            *out_idx = idx;
            *out_tup = true;
            return true;
        }
        let ms = self.source.slice(name.start as usize, name.end as usize);
        let esrc = self.mod_src(emod);
        let mut fi: u32 = 0;
        for i in 0..members.len {
            let fn_id = self.mod_ast_ref(emod).list(members)[i as usize];
            if self.mod_ast_ref(emod).at_const(fn_id).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let fsp = self.mod_ast_ref(emod).at_const(self.mod_ast_ref(emod).at_const(fn_id).as_data.field.name).as_data.name.text;
            if esrc.slice(fsp.start as usize, fsp.end as usize) == ms {
                self.check_field_visibility(emod, fn_id, name);
                *out_fty = self.subst_type(self.decl_type_in(emod, fn_id), &egp[0], &ega[0], egn);
                *out_idx = fi;
                *out_tup = false;
                return true;
            }
            fi += 1;
        }
        return false;
    }

    pub(module) fn tc_soa_record_col(self: &mut Self, p: SoaColProj) {
        let i = self.ast_ref().soa_col_proj_idx(p.node);
        if i >= 0 {
            self.ast_mut().soa_col_projs[i as usize] = p;
        } else {
            self.ast_mut().soa_col_projs.push(p);
        }
    }

    pub(module) fn tc_soa_record_elem(self: &mut Self, e: SoaElemUse) {
        let i = self.ast_ref().soa_elem_idx(e.node);
        if i >= 0 {
            self.ast_mut().soa_elems[i as usize] = e;
        } else {
            self.ast_mut().soa_elems.push(e);
        }
    }

    pub(module) fn tc_soa_record_for(self: &mut Self, f: SoaForLoop) {
        let i = self.ast_ref().soa_for_idx(f.node);
        if i >= 0 {
            self.ast_mut().soa_fors[i as usize] = f;
        } else {
            self.ast_mut().soa_fors.push(f);
        }
    }
}

const SG_OTHER: u8 = 0;
const SG_VEC: u8 = 1;
const SG_MASK: u8 = 2;
const SG_SCALAR: u8 = 3;
const SG_PTR: u8 = 4;
const SG_UNIT: u8 = 5;

// Normalized SIMD intrinsic signature parameter/return shape (`SG_*` kind, lane count `n`,
// scalar `BuiltinType`, and pointer mutability) validated by `tc_simd_shape`.
struct SigTy {
    pub(package) k: u8,
    pub(package) n: u64,
    pub(package) bt: BuiltinType,
    pub(package) mutp: bool,
}

extend SigTy {
    pub(module) const fn same(self: &Self, o: &SigTy) bool {
        return self.k == o.k && self.n == o.n && self.bt == o.bt;
    }

    const fn lanes_of(self: &Self, v: &SigTy) bool {
        return self.k == SG_VEC && self.n == v.n && bt_is_unsigned(self.bt) && bt_bytes(self.bt) == bt_bytes(v.bt);
    }
}

const fn bt_bytes(bt: BuiltinType) u64 {
    return switch bt {
        BT_I8 | BT_U8 => 1,
        BT_I16 | BT_U16 => 2,
        BT_I32 | BT_U32 | BT_F32 => 4,
        BT_I64 | BT_U64 | BT_F64 => 8,
        _ => 0,
    };
}
