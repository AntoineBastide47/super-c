// Statement and terminator C11 emission: compound assignments, aggregate/array/dyn/asm stores,
// assert helpers and forwarded asserts, terminators, and proved bounds calls.
import emit::cemit::core as *;
import emit::cemit::dyn_glue as *;
import emit::cemit::symbols as *;
import emit::cemit::expr as *;
import emit::cemit::simd as *;
import emit::cemit::analysis as *;
import ast::ast as *;
import emit::mangle as mbe;
import ir::core as ir;
import lexer::token_type as tt;
import ir::cpu_features as cf;
import ir::inline as inl;
import build_system::ext as ext;

extend CEmit {
    fn try_compound_assign(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement) bool {
        if s.kind != ir::ST_ASSIGN {
            return false;
        }
        let pl = b.place(s.place);
        let mut rvid = s.rvalue;
        let rv0 = b.rvalue(rvid);
        if rv0.kind == ir::RV_USE {
            let op = b.operand(rv0.a);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                let p = b.place(op.data);
                if p.proj_len == 0 && *self.sx_inline.at(p.base as usize) != ir::IR_NONE {
                    rvid = *self.sx_inline.at(p.base as usize);
                }
            }
        }
        let rv = b.rvalue(rvid);
        if rv.kind != ir::RV_BINARY || !self.is_scalar(b, pl.ty) {
            return false;
        }
        let opstr = CEmit::compound_op(rv.c as tt::TokenType);
        let mut abt = BuiltinType::BT_VOID;
        if opstr.len() == 0 || self.arith_fn(b, &rv, &mut abt).len() != 0 {
            return false;
        }
        let la = b.operand(rv.a);
        if la.kind != ir::OP_COPY && la.kind != ir::OP_MOVE {
            return false;
        }
        if !self.places_equal(b, s.place, la.data) {
            return false;
        }
        let mut am = b.module;
        let mut at = TYPE_NONE;
        let _ = self.bin_op_ty(b, rv.a, &mut am, &mut at);
        if at != TYPE_NONE {
            let ay = *self.p().module_ast_const(am).type_at(at);
            if ay.kind == TypeKind::TYPE_POINTER {
                let mut em = am;
                let mut et = ay.as_data.elem;
                if !self.mg.resolve(am, ay.as_data.elem, &mut em, &mut et) {
                    em = am;
                    et = ay.as_data.elem;
                }
                self.mg.need_ty(em, et);
                if self.mg.is_zst(em, et) {
                    return false;
                }
            }
        }
        let mut bm = b.module;
        let mut bt = TYPE_NONE;
        let bref = self.bin_op_ty(b, rv.b, &mut bm, &mut bt);
        o.push_str("  ");
        if self.emit_place(b, s.place, o) {
            o.push_str(" ");
            o.push_str(opstr);
            o.push_str(" ");
            let _ = self.emit_op_d(b, rv.b, bref, o);
        }
        o.push_str(";\n");
        return true;
    }

    fn emit_struct_store_arrays(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let sdecl = self.agg_decl(b, rv.target);
        if sdecl == NODE_NONE {
            return self.fail("agg-struct");
        }
        let am = self.agg_module(b, rv.target);
        let sa = self.p().module_ast_const(am);
        let is_tuple = sa.ext_agg(sdecl).is_tuple;
        let ms = sa.ext(sdecl).aggregate.members;
        if ms.len != rv.b {
            return self.fail("agg-arity");
        }
        let mut lhs = self.sget();
        let mut ok = self.emit_place(b, s.place, &mut lhs);
        let mut post = self.sget();
        let mut fnm = self.sget();
        if ok {
            o.push_str("  ");
            o.push_string(&lhs);
            o.push_str(" = (");
            ok = self.ty_c(b.module, rv.target, "", o);
        }
        if ok {
            o.push_str("){ ");
            let mut emitted: u32 = 0;
            for i in 0..rv.b {
                if !ok {
                    break;
                }
                let opid = b.oper_arg((rv.a + i) as usize);
                if opid == ir::IR_NONE {
                    continue;
                }
                {
                    let aty9 = b.operand(opid).ty;
                    if aty9 != TYPE_NONE && self.erased(b, aty9) {
                        continue;
                    }
                }
                let fid = sa.list(ms)[i as usize];
                fnm.clear();
                if is_tuple {
                    fnm.push_str("_");
                    fnm.push_u64(i);
                } else {
                    self.mg.field_ident(am, fid, &mut fnm);
                }
                let op = b.operand(opid);
                if op.kind == ir::OP_CONST && b.constant(op.data).kind == ir::CK_UNDEF {
                    continue;
                }
                let y = self.rty_y(b, op.ty);
                let is_arr = (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && y.kind == TypeKind::TYPE_ARRAY;
                if is_arr {
                    let mut dst_a = self.sget();
                    dst_a.push_string(&lhs);
                    dst_a.push_str(".");
                    dst_a.push_string(&fnm);
                    ok = self.emit_array_copy(&mut post, b, &dst_a, op.data);
                    self.sput(dst_a);
                    continue;
                }
                if emitted != 0 {
                    o.push_str(", ");
                }
                o.push_str(".");
                o.push_string(&fnm);
                o.push_str(" = ");
                ok = self.emit_operand(b, opid, o);
                emitted += 1;
            }
            if emitted == 0 {
                o.push_str("0");
            }
            o.push_str(" };\n");
            o.push_string(&post);
        }
        self.sput(lhs);
        self.sput(post);
        self.sput(fnm);
        return ok;
    }

    fn emit_variant_store_arrays(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let edecl = self.agg_decl(b, rv.target);
        if edecl == NODE_NONE {
            return self.fail("agg-enum");
        }
        let am = self.agg_module(b, rv.target);
        let ea = self.p().module_ast_const(am);
        let vn = ea.at_const(rv.item.node);
        let pl = vn.as_data.variant.payload;
        if pl.len != rv.b {
            return self.fail("agg-arity");
        }
        let mut lhs = self.sget();
        let mut ok = self.emit_place(b, s.place, &mut lhs);
        if ok {
            o.push_str("  ");
            o.push_string(&lhs);
            o.push_str(" = (");
            ok = self.ty_c(b.module, rv.target, "", o);
            o.push_str("){ .tag = ");
            self.mg.enum_tag(am, edecl, rv.item.node, o);
            o.push_str(" };\n");
        }
        let mut mem = self.sget();
        for i in 0..rv.b {
            if !ok {
                break;
            }
            let opid = b.oper_arg((rv.a + i) as usize);
            let aty = b.operand(opid).ty;
            if aty != TYPE_NONE && self.erased(b, aty) {
                continue;
            }
            mem.clear();
            mem.push_string(&lhs);
            mem.push_str(".payload.");
            self.mg.ident(am, ea.at_const(vn.as_data.variant.name).as_data.name.text, &mut mem);
            mem.push_str(".");
            let pid = ea.list(pl)[i as usize];
            if vn.as_variant().struct_payload && ea.at_const(pid).kind == NodeKind::NODE_FIELD {
                self.mg.ident(am, ea.at_const(ea.at_const(pid).as_data.field.name).as_data.name.text, &mut mem);
            } else {
                mem.push_str("_");
                mem.push_u64(i);
            }
            ok = self.emit_member_store(o, b, &mem, opid);
        }
        self.sput(lhs);
        self.sput(mem);
        return ok;
    }

    fn emit_array_init(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let pl = b.place(s.place);
        if pl.proj_len != 0 {
            return false;
        }
        let root = *self.sx_coal.at(pl.base as usize);
        if !*self.sx_fuse.at(root as usize) || *self.sx_declared.at(root as usize) {
            return false;
        }
        let mut name = self.sget();
        self.lspell(root, &mut name);
        o.push_str("  ");
        let okd = self.ty_c(b.module, b.local(root).ty, &name, o);
        self.sput(name);
        if !okd {
            return false;
        }
        self.sx_declared.set(root as usize, true);
        o.push_str(" = { ");
        let ok = self.emit_lit_elems(o, b, rv);
        o.push_str(" };\n");
        return ok;
    }

    // Emit one `CoreBody` statement `s` into `o`, eliding storage markers, dead/coalesced/inlined
    // stores, and ZST writes; dispatches SIMD vector stores, inline asm, and declaration-fused assigns.
    pub(module) fn emit_stmt(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement) bool {
        if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
            return true;
        }
        if s.kind == ir::ST_ASSIGN && s.place == self.sx_skip_place && s.rvalue == self.sx_skip_rvalue {
            return true;
        }
        if self.is_dead_store(b, s) {
            return true;
        }
        if self.is_coalesced_store(b, s) {
            return true;
        }
        if self.is_inlined_store(b, s) {
            return true;
        }
        if s.kind != ir::ST_ASSIGN {
            return self.fail("stmt");
        }
        {
            let rv0 = b.rvalue(s.rvalue);
            if rv0.kind == ir::RV_INTRINSIC && rv0.c as u32 == ir::IN_ASM as u32 {
                return self.emit_asm_stmt(o, b, &rv0);
            }
            if rv0.kind == ir::RV_INTRINSIC && (rv0.c == ir::IN_VOLATILE_STORE || rv0.c == ir::IN_NT_STORE) {
                return self.emit_volatile_store(o, b, &rv0);
            }
            if rv0.kind == ir::RV_INTRINSIC && rv0.c == ir::IN_SIMD_STORE_NT {
                let p = b.oper_arg(rv0.a as usize);
                let v = b.oper_arg((rv0.a + 1) as usize);
                let vt = self.operand_ty(b, v);
                o.push_str("  { ");
                let mut ok = self.ty_c(b.module, vt, "__sc_ntv", o);
                o.push_str(" = ");
                ok = ok && self.emit_operand(b, v, o);
                o.push_str("; memcpy((void *)(");
                ok = ok && self.emit_operand(b, p, o);
                o.push_str("), &__sc_ntv, sizeof(__sc_ntv)); }\n");
                return ok;
            }
            if rv0.kind == ir::RV_INTRINSIC && rv0.c == ir::IN_SIMD_LOAD_NT {
                let p = b.oper_arg(rv0.a as usize);
                let mut d = self.sget();
                let mut ok = self.emit_place(b, s.place, &mut d);
                o.format_into("  memcpy(&{}, (const void *)(", d.as_str());
                ok = ok && self.emit_operand(b, p, o);
                o.format_into("), sizeof({}));\n", d.as_str());
                self.sput(d);
                return ok;
            }
            if rv0.kind == ir::RV_INTRINSIC && (rv0.c == ir::IN_SIMD_LOAD_INTERLEAVED || rv0.c == ir::IN_SIMD_STORE_INTERLEAVED) {
                let load = rv0.c == ir::IN_SIMD_LOAD_INTERLEAVED;
                let p = b.oper_arg(rv0.a as usize);
                let aty = if load {
                    rv0.target
                } else {
                    self.operand_ty(b, b.oper_arg((rv0.a + 1) as usize))
                };
                let mut rm = b.module;
                let mut rt = aty;
                let _ = self.mg.resolve(b.module, aty, &mut rm, &mut rt);
                let ay = *self.p().module_ast_const(rm).type_at(rt);
                let k = self.mg.arr_len(rm, &ay) as u64;
                let mut vm = rm;
                let mut vt = ay.as_data.arr.elem;
                let _ = self.mg.resolve(rm, ay.as_data.arr.elem, &mut vm, &mut vt);
                let vy = *self.p().module_ast_const(vm).type_at(vt);
                let n = self.mg.arr_len(vm, &vy) as u64;
                let et = vy.as_data.arr.elem;
                let tot = k * n;
                o.push_str("  { ");
                let mut ok = true;
                if !load {
                    let v = b.oper_arg((rv0.a + 1) as usize);
                    ok = ok && self.ty_c(b.module, aty, "__sc_ilv", o);
                    o.push_str(" = ");
                    ok = ok && self.emit_operand(b, v, o);
                    o.push_str("; ");
                }
                let mut es = self.sget();
                ok = ok && self.ty_c(vm, et, "", &mut es);
                o.format_into("{} __sc_is[{}]; {} __sc_id[{}]; ", es.as_str(), tot, es.as_str(), tot);
                self.sput(es);
                if load {
                    let mut d = self.sget();
                    ok = ok && self.emit_place(b, s.place, &mut d);
                    o.push_str("memcpy(__sc_is, (const void *)(");
                    ok = ok && self.emit_operand(b, p, o);
                    o.format_into(
                        "), sizeof(__sc_is)); for (size_t __i = 0; __i < {}; __i++) for (size_t __c = 0; __c < {}; __c++) __sc_id[__c * {} + __i] = __sc_is[__i * {} + __c]; memcpy(&{}, __sc_id, sizeof(__sc_id)); }}\n",
                        n,
                        k,
                        n,
                        k,
                        d.as_str(),
                    );
                    self.sput(d);
                } else {
                    o.format_into(
                        "memcpy(__sc_is, &__sc_ilv, sizeof(__sc_is)); for (size_t __i = 0; __i < {}; __i++) for (size_t __c = 0; __c < {}; __c++) __sc_id[__i * {} + __c] = __sc_is[__c * {} + __i]; memcpy((void *)(",
                        n,
                        k,
                        k,
                        n,
                    );
                    ok = ok && self.emit_operand(b, p, o);
                    o.push_str("), __sc_id, sizeof(__sc_id)); }\n");
                }
                return ok;
            }
            if rv0.kind == ir::RV_INTRINSIC && (rv0.c == ir::IN_PREFETCH_READ || rv0.c == ir::IN_PREFETCH_WRITE) {
                o.push_str("  __builtin_prefetch((const void *)(");
                let ok = self.emit_operand(b, b.oper_arg(rv0.a as usize), o);
                let mut loc: i64 = 3;
                if rv0.b >= 2 {
                    let lop = b.operand(b.oper_arg((rv0.a + 1) as usize));
                    if lop.kind == ir::OP_CONST && b.constant(lop.data).kind == ir::CK_INT {
                        loc = b.constant(lop.data).val;
                    }
                }
                let loc_s = switch loc {
                    0 => "0",
                    1 => "1",
                    2 => "2",
                    _ => "3",
                };
                o.push_str(mbe::if_s(rv0.c == ir::IN_PREFETCH_READ, "), 0, ", "), 1, "));
                o.push_str(loc_s);
                o.push_str(");\n");
                return ok;
            }
            if rv0.kind == ir::RV_INTRINSIC && rv0.c == ir::IN_SFENCE {
                o.push_str("  __atomic_thread_fence(__ATOMIC_RELEASE);\n");
                return true;
            }
            let sb = b.place(s.place).base as usize;
            let lf = if self.ml_lf.len() != 0 && b.place(s.place).proj_len == 0 {
                self.ml_lf[sb].state
            } else {
                LF_NONE
            };
            if lf != LF_NONE && (rv0.kind == ir::RV_BINARY || rv0.kind == ir::RV_UNARY) {
                return self.emit_lf_op(o, b, s, &rv0);
            }
            if self.vec_rv(b, &rv0) {
                return self.emit_vec_store(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_USE && lf != LF_BITS && self.ml_chunks.len() != 0 && b.place(s.place).proj_len == 0 && self.ml_alias[sb] != ir::IR_NONE && self.ml_src(
                sb as u32,
            ) != ir::IR_NONE {
                return true;
            }
            if rv0.kind == ir::RV_INTRINSIC && rv0.c as u32 == ir::IN_SAFEPOINT as u32 {
                if self.ticks_on(b) {
                    o.push_str("  if (__builtin_expect(--__sc_spc == 0, 0)) __sc_spc = __sc_preempt_check();\n");
                }
                return true;
            }
            if rv0.kind == ir::RV_INTRINSIC && rv0.c as u32 == ir::IN_SAFEPOINT_C as u32 {
                let mut cp = self.sget();
                let okc = self.emit_place(b, s.place, &mut cp);
                if okc {
                    o.push_str("  ");
                    o.push_string(&cp);
                    o.push_str(" = 0;\n");
                    if self.ticks_on(b) {
                        o.push_str("  if (__builtin_expect(--__sc_spc == 0, 0)) { __sc_spc = __sc_preempt_check(); ");
                        o.push_string(&cp);
                        o.push_str(" = __sc_cancel_tick(); }\n");
                    }
                }
                self.sput(cp);
                return okc;
            }
            if rv0.kind == ir::RV_INTRINSIC && (rv0.c as u32 == ir::IN_VA_START as u32 || rv0.c as u32 == ir::IN_VA_END as u32) {
                let mut mac = String::from_str(
                    mbe::if_s(rv0.c as u32 == ir::IN_VA_START as u32, "  va_start(", "  va_end("),
                );
                if !self.emit_place(b, s.place, &mut mac) {
                    return false;
                }
                if rv0.c as u32 == ir::IN_VA_START as u32 && rv0.b != 0 {
                    mac.push_str(", ");
                    if !self.emit_operand(b, b.oper_arg(rv0.a as usize), &mut mac) {
                        return false;
                    }
                }
                mac.push_str(");\n");
                o.push_string(&mac);
                return true;
            }
        }
        if b.place(s.place).ty != TYPE_NONE && self.erased(b, b.place(s.place).ty) {
            return true;
        }
        if b.place(s.place).proj_len == 0 && self.pack_void(b, b.place(s.place).base) {
            return true;
        }
        {
            let rv0 = b.rvalue(s.rvalue);
            if rv0.kind == ir::RV_USE {
                let op0 = b.operand(rv0.a);
                if op0.kind == ir::OP_CONST && b.constant(op0.data).kind == ir::CK_UNIT {
                    return true;
                }
            }
        }
        {
            let rv0 = b.rvalue(s.rvalue);
            if rv0.kind == ir::RV_AGGREGATE && rv0.c == ir::AGG_ARRAY {
                let pl9 = b.place(s.place);
                let root9 = *self.sx_coal.at(pl9.base as usize);
                let root_array = self.rty_y(b, b.local(root9).ty).kind == TypeKind::TYPE_ARRAY;
                if root_array && pl9.proj_len == 0 && *self.sx_fuse.at(root9 as usize) && !*self.sx_declared.at(
                    root9 as usize,
                ) {
                    return self.emit_array_init(o, b, s, &rv0);
                }
                let mut rm_s = b.module;
                let mut rt_s = b.place(s.place).ty;
                self.rty(b, b.place(s.place).ty, &mut rm_s, &mut rt_s);
                let y_s = *self.p().module_ast_const(rm_s).type_at(rt_s);
                if y_s.kind == TypeKind::TYPE_INSTANCE {
                    let it_s = *self.p().module_ast_const(rm_s).instance(y_s.as_data.inst);
                    if (self.is_prelude(it_s.module, it_s.decl, "Slice") || self.is_prelude(
                        it_s.module,
                        it_s.decl,
                        "SliceMut",
                    )) && it_s.n >= 1 {
                        let mut lhs9 = self.sget();
                        let mut cast9 = self.sget();
                        let mut et9 = self.sget();
                        let mut ok9 = self.emit_place(b, s.place, &mut lhs9) && self.ty_c(
                            b.module,
                            b.place(s.place).ty,
                            "",
                            &mut cast9,
                        ) && self.mg.ctype(rm_s, it_s.args[0], "", &mut et9);
                        if ok9 {
                            o.push_str("  ");
                            let fuse9 = pl9.proj_len == 0 && *self.sx_fuse.at(root9 as usize) && !*self.sx_declared.at(
                                root9 as usize,
                            );
                            if fuse9 {
                                ok9 = self.ty_c(b.module, b.local(root9).ty, &lhs9, o);
                                if ok9 {
                                    self.sx_declared.set(root9 as usize, true);
                                }
                            } else {
                                o.push_string(&lhs9);
                            }
                            o.push_str(" = (");
                            o.push_string(&cast9);
                            o.push_str("){ .ptr = (");
                            o.push_string(&et9);
                            o.push_str("[");
                            o.push_u64(rv0.b);
                            o.push_str("]){ ");
                            ok9 = ok9 && self.emit_lit_elems(o, b, &rv0);
                            o.push_str(" }, .len = ");
                            o.push_u64(rv0.b);
                            o.push_str(" };\n");
                        }
                        self.sput(lhs9);
                        self.sput(cast9);
                        self.sput(et9);
                        return ok9;
                    }
                }
                return self.emit_array_stores(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_REPEAT {
                return self.emit_repeat_stores(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_AGGREGATE && (rv0.c == ir::AGG_STRUCT || rv0.c == ir::AGG_TUPLE) && self.agg_has_array_field(
                b,
                &rv0,
            ) {
                return self.emit_struct_store_arrays(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_AGGREGATE && rv0.c == ir::AGG_VARIANT && self.agg_has_array_field(b, &rv0) {
                return self.emit_variant_store_arrays(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_CLOSURE && self.closure_has_array_cap(b, &rv0) {
                return self.emit_closure_store_arrays(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_CAST && rv0.b == ir::CAST_SIMD_ARRAY {
                return self.emit_vec_cast_store(o, b, s, &rv0);
            }
        }
        return self.emit_stmt_tail(o, b, s);
    }

    fn emit_stmt_tail(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement) bool {
        {
            let rv0 = b.rvalue(s.rvalue);
            if rv0.kind == ir::RV_DYN {
                let mut om_d = b.module;
                let mut ot_d = b.operand(rv0.a).ty;
                self.rty(b, b.operand(rv0.a).ty, &mut om_d, &mut ot_d);
                if self.p().module_ast_const(om_d).type_at(ot_d).kind == TypeKind::TYPE_FUNCTION {
                    return self.emit_dyn_env_store(o, b, s, &rv0, om_d, ot_d);
                }
            }
        }
        {
            let rv0 = b.rvalue(s.rvalue);
            if rv0.kind == ir::RV_USE {
                let op0 = b.operand(rv0.a);
                if (op0.kind == ir::OP_COPY || op0.kind == ir::OP_MOVE) && op0.ty != TYPE_NONE {
                    if self.rty_y(b, op0.ty).kind == TypeKind::TYPE_NEVER {
                        return true;
                    }
                }
            }
        }
        {
            let an = self.arr_n(b, b.place(s.place).ty);
            if an > 0 {
                let rv0 = b.rvalue(s.rvalue);
                let mut zero = rv0.kind == ir::RV_INTRINSIC && rv0.c == ir::IN_ZEROED;
                if rv0.kind != ir::RV_USE && !zero {
                    return self.fail("array-store");
                }
                if !zero && b.operand(rv0.a).kind == ir::OP_CONST {
                    let c0 = b.constant(b.operand(rv0.a).data);
                    zero = c0.kind == ir::CK_INT && c0.val == 0 || c0.kind == ir::CK_UNDEF;
                }
                if zero {
                    let mut zl = self.sget();
                    let okz = self.emit_place(b, s.place, &mut zl);
                    if okz && rv0.kind == ir::RV_INTRINSIC && self.mg.holds_box(b.module, b.place(s.place).ty, 0) {
                        o.push_str("  __sc_panic_str((const uint8_t *)\"");
                        o.push_str(ZEROED_BOX_MSG);
                        o.push_str("\", ");
                        o.push_u64(ZEROED_BOX_MSG.len() as u64);
                        o.push_str(");\n");
                    }
                    if okz {
                        o.push_str("  memset(&");
                        o.push_string(&zl);
                        o.push_str(", 0, sizeof(");
                        o.push_string(&zl);
                        o.push_str("));\n");
                    }
                    self.sput(zl);
                    return okz;
                }
                let op0 = b.operand(rv0.a);
                if op0.kind != ir::OP_COPY && op0.kind != ir::OP_MOVE {
                    return self.fail("array-store");
                }
                let mut lhs2 = self.sget();
                let mut rhs2 = self.sget();
                let ok2 = self.emit_place(b, s.place, &mut lhs2) && self.emit_place(b, op0.data, &mut rhs2);
                if ok2 {
                    let mut short_src = false;
                    {
                        let sn = self.arr_n(b, b.place(op0.data).ty);
                        if sn > 0 && sn < an {
                            short_src = true;
                        }
                    }
                    if short_src {
                        o.push_str("  memset(&");
                        o.push_string(&lhs2);
                        o.push_str(", 0, sizeof(");
                        o.push_string(&lhs2);
                        o.push_str("));\n");
                    }
                    o.push_str("  memcpy(&");
                    o.push_string(&lhs2);
                    o.push_str(", ");
                    o.push_string(&rhs2);
                    o.push_str(", sizeof(");
                    if short_src {
                        o.push_string(&rhs2);
                    } else {
                        o.push_string(&lhs2);
                    }
                    o.push_str("));\n");
                }
                self.sput(lhs2);
                self.sput(rhs2);
                return ok2;
            }
        }
        if self.try_compound_assign(o, b, s) {
            return self.err.len() == 0;
        }
        let pl0 = b.place(s.place);
        let root0 = *self.sx_coal.at(pl0.base as usize);
        let fuse_decl = pl0.proj_len == 0 && *self.sx_fuse.at(root0 as usize) && !*self.sx_declared.at(root0 as usize);
        if !fuse_decl {
            o.push_str("  ");
            let mut ok = self.emit_place(b, s.place, o);
            if ok {
                o.push_str(" = ");
                ok = self.emit_rvalue(b, s.rvalue, o);
            }
            if ok {
                o.push_str(";\n");
            }
            return ok;
        }
        let mut lhs = self.sget();
        let mut rhs = self.sget();
        let ok = self.emit_place(b, s.place, &mut lhs) && self.emit_rvalue(b, s.rvalue, &mut rhs);
        if ok {
            o.push_str("  ");
            self.sx_declared.set(root0 as usize, true);
            let mut decl = self.sget();
            if !self.ty_c(b.module, b.local(root0).ty, &lhs, &mut decl) {
                return false;
            }
            o.push_string(&decl);
            self.sput(decl);
            o.push_str(" = ");
            o.push_string(&rhs);
            o.push_str(";\n");
        }
        self.sput(lhs);
        self.sput(rhs);
        return ok;
    }

    fn emit_dyn_env_store(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        s: &ir::Statement,
        rv: &ir::Rvalue,
        om: ModuleId,
        ot: TypeId,
    ) bool {
        let mut dm = b.module;
        let mut dt = rv.target;
        self.rty(b, rv.target, &mut dm, &mut dt);
        let mut envc = String::new();
        let mut tc = String::new();
        let mut pair = String::new();
        let mut lhs = String::new();
        let mut opv = String::new();
        let mut dpd = String::new();
        let mut ok = self.mg.ctype(om, ot, "", &mut envc) && self.mg.ctype(om, ot, "*__dp", &mut dpd) && self.ty_c(
            b.module,
            rv.target,
            "",
            &mut tc,
        ) && self.emit_place(b, s.place, &mut lhs) && self.emit_operand(b, rv.a, &mut opv);
        if ok {
            ok = self.dyn_pair(dm, dt, om, ot, true, 0, TYPE_NONE, &mut pair);
        }
        if ok {
            o.push_str("  { ");
            o.push_string(&dpd);
            o.push_str(" = (void *)Global__alloc(");
            self.push_global_arg(o);
            o.push_str(", sizeof(");
            o.push_string(&envc);
            o.push_str("), _Alignof(");
            o.push_string(&envc);
            o.push_str(")); *__dp = ");
            o.push_string(&opv);
            o.push_str("; ");
            o.push_string(&lhs);
            o.push_str(" = ((");
            o.push_string(&tc);
            o.push_str("){ .data = __dp, .vt = &");
            o.push_string(&pair);
            o.push_str("__vtbl }); }\n");
        }
        return ok;
    }

    fn emit_asm_stmt(self: &mut Self, o: &mut String, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let src = self.p().modules.at(rv.item.module as usize).source.as_str();
        let d = *b.asms.at(rv.item.node as usize);
        o.push_str("  __asm__ volatile (");
        if d.template.end <= d.template.start {
            o.push_str("\"\"");
        } else {
            push_c_asm_str(src.slice(d.template.start as usize, d.template.end as usize), o);
        }
        let want = d.nout != 0 || d.nin != 0 || d.nclob != 0;
        let mut ok = true;
        if want {
            o.push_str(" : ");
            for i in 0..d.nout {
                if !ok {
                    break;
                }
                if i != 0 {
                    o.push_str(", ");
                }
                let cs = *b.asm_spans.at((d.cons + i) as usize);
                push_c_asm_str(src.slice(cs.start as usize, cs.end as usize), o);
                o.push_str("(");
                let opid = b.oper_arg((rv.a + i) as usize);
                let op = b.operand(opid);
                if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                    ok = self.emit_place(b, op.data, o);
                } else {
                    ok = self.fail("asm-out");
                }
                o.push_str(")");
            }
        }
        if (d.nin != 0 || d.nclob != 0) && ok {
            o.push_str(" : ");
            for i in 0..d.nin {
                if !ok {
                    break;
                }
                if i != 0 {
                    o.push_str(", ");
                }
                let cs = *b.asm_spans.at((d.cons + d.nout + i) as usize);
                push_c_asm_str(src.slice(cs.start as usize, cs.end as usize), o);
                o.push_str("(");
                let opid = b.oper_arg((rv.a + d.nout + i) as usize);
                ok = self.emit_operand(b, opid, o);
                o.push_str(")");
            }
        }
        if d.nclob != 0 && ok {
            o.push_str(" : ");
            for k in 0..d.nclob {
                if k != 0 {
                    o.push_str(", ");
                }
                let cs = *b.asm_spans.at((d.cons + d.nout + d.nin + k) as usize);
                push_c_asm_str(src.slice(cs.start as usize, cs.end as usize), o);
            }
        }
        o.push_str(");\n");
        return ok;
    }

    const fn lit_has_holes(b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        for i in 0..rv.b {
            let opid = b.oper_arg((rv.a + i) as usize);
            if opid == ir::IR_NONE {
                return true;
            }
            let op = b.operand(opid);
            if op.kind == ir::OP_CONST && b.constant(op.data).kind == ir::CK_UNDEF {
                return true;
            }
        }
        return false;
    }

    fn emit_lit_elems(self: &mut Self, o: &mut String, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let sparse = CEmit::lit_has_holes(b, rv);
        let mut emitted: u32 = 0;
        for i in 0..rv.b {
            let op = b.oper_arg((rv.a + i) as usize);
            if op == ir::IR_NONE {
                continue;
            }
            let opv = b.operand(op);
            if opv.kind == ir::OP_CONST && b.constant(opv.data).kind == ir::CK_UNDEF {
                continue;
            }
            if emitted != 0 {
                o.push_str(", ");
            }
            if sparse {
                o.push_str("[");
                o.push_u64(i);
                o.push_str("] = ");
            }
            if !self.emit_operand(b, op, o) {
                return false;
            }
            emitted += 1;
        }
        if emitted == 0 {
            o.push_str("0");
        }
        return true;
    }

    fn emit_array_stores(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let mut base = self.sget();
        let mut ok = self.emit_place(b, s.place, &mut base);
        {
            if ok && CEmit::lit_has_holes(b, rv) {
                o.push_str("  memset(&");
                o.push_string(&base);
                o.push_str(", 0, sizeof(");
                o.push_string(&base);
                o.push_str("));\n");
            }
        }
        for i in 0..rv.b {
            if !ok {
                break;
            }
            let opid = b.oper_arg((rv.a + i) as usize);
            if opid == ir::IR_NONE {
                continue;
            }
            let opv = b.operand(opid);
            if opv.kind == ir::OP_CONST && b.constant(opv.data).kind == ir::CK_UNDEF {
                continue;
            }
            let mut elem = self.sget();
            elem.push_string(&base);
            elem.push_str("[");
            elem.push_u64(i);
            elem.push_str("]");
            ok = self.emit_member_store(o, b, &elem, opid);
            self.sput(elem);
        }
        self.sput(base);
        return ok;
    }

    fn emit_member_store(self: &mut Self, o: &mut String, b: &ir::CoreBody, dst: &String, opid: u32) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST && b.constant(op.data).kind == ir::CK_UNDEF {
            return true;
        }
        if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && self.rty_y(b, op.ty).kind == TypeKind::TYPE_ARRAY {
            return self.emit_array_copy(o, b, dst, op.data);
        }
        o.push_str("  ");
        o.push_string(dst);
        o.push_str(" = ");
        let ok = self.emit_operand(b, opid, o);
        o.push_str(";\n");
        return ok;
    }

    fn emit_repeat_stores(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let cnt = b.operand(rv.b);
        let mut cv: i64 = 0 - 1;
        if cnt.kind == ir::OP_CONST {
            let c0 = b.constant(cnt.data);
            if c0.kind == ir::CK_INT && c0.val >= 0 {
                cv = c0.val;
            }
        }
        if cv < 0 {
            let n_r = self.arr_n(b, b.place(s.place).ty);
            if n_r > 0 {
                cv = n_r;
            }
        }
        if cv < 0 {
            return self.fail("repeat-count");
        }
        let mut base = self.sget();
        let mut el = self.sget();
        let mut ok = self.emit_place(b, s.place, &mut base);
        let eop = b.operand(rv.a);
        if (eop.kind == ir::OP_COPY || eop.kind == ir::OP_MOVE) && self.arr_n(b, b.place(eop.data).ty) > 0 {
            let lim = if cv <= 16 {
                cv
            } else {
                1
            };
            if cv > 16 {
                o.push_str("  for (size_t __ri = 0; __ri < ");
                o.push_i64(cv);
                o.push_str("; __ri++) {\n");
            }
            for i in 0..lim {
                el.clear();
                el.push_string(&base);
                el.push_str("[");
                if cv <= 16 {
                    el.push_u64(i as u64);
                } else {
                    el.push_str("__ri");
                }
                el.push_str("]");
                ok = ok && self.emit_array_copy(o, b, &el, eop.data);
            }
            if cv > 16 {
                o.push_str("  }\n");
            }
            self.sput(base);
            self.sput(el);
            return ok;
        }
        ok = ok && self.emit_operand(b, rv.a, &mut el);
        if ok && cv <= 16 {
            for i in 0..cv {
                o.push_str("  ");
                o.push_string(&base);
                o.push_str("[");
                o.push_u64(i as u64);
                o.push_str("] = ");
                o.push_string(&el);
                o.push_str(";\n");
            }
        } else if ok {
            o.push_str("  for (size_t __ri = 0; __ri < ");
            o.push_i64(cv);
            o.push_str("; __ri++) { ");
            o.push_string(&base);
            o.push_str("[__ri] = ");
            o.push_string(&el);
            o.push_str("; }\n");
        }
        self.sput(base);
        self.sput(el);
        return ok;
    }

    fn assert_holds_const(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        let mut v: i64 = 0;
        return t.kind == ir::TM_ASSERT && self.const_operand_i64(b, t.a, &mut v, 0) && v != 0;
    }

    fn assert_helper_kind(self: &Self, b: &ir::CoreBody, opid: ir::OperandId) u8 {
        return switch self.int_builtin(b, b.operand(opid).ty) {
            BT_BOOL => 4,
            BT_F32 | BT_F64 => 3,
            BT_CHAR | BT_U8 | BT_U16 | BT_U32 | BT_U64 | BT_USIZE => 2,
            BT_I8 | BT_I16 | BT_I32 | BT_I64 | BT_ISIZE => 1,
            _ => 0,
        };
    }

    fn ensure_assert_helper(self: &mut Self, kind: u8) {
        let bit = 1u8 << kind;
        if !self.assert_helpers_claim(bit) {
            return;
        }
        if kind == 1 {
            self.aux.push_str(
                "static inline void __sc_assert_i64(int64_t l, int64_t r, bool eq, const char *e, const char *f, unsigned long long n) { if ((l == r) != eq) { fprintf(stderr, \"assertion failed: `%s`\\n  left:  %lld\\n  right: %lld\\n  at %s:%llu\\n\", e, (long long)l, (long long)r, f, n); fflush(NULL); abort(); } }\n",
            );
        } else if kind == 2 {
            self.aux.push_str(
                "static inline void __sc_assert_u64(uint64_t l, uint64_t r, bool eq, const char *e, const char *f, unsigned long long n) { if ((l == r) != eq) { fprintf(stderr, \"assertion failed: `%s`\\n  left:  %llu\\n  right: %llu\\n  at %s:%llu\\n\", e, (unsigned long long)l, (unsigned long long)r, f, n); fflush(NULL); abort(); } }\n",
            );
        } else if kind == 3 {
            self.aux.push_str(
                "static inline void __sc_assert_f64(double l, double r, bool eq, const char *e, const char *f, unsigned long long n) { if ((l == r) != eq) { fprintf(stderr, \"assertion failed: `%s`\\n  left:  %g\\n  right: %g\\n  at %s:%llu\\n\", e, l, r, f, n); fflush(NULL); abort(); } }\n",
            );
        } else if kind == 4 {
            self.aux.push_str(
                "static inline void __sc_assert_bool(bool l, bool r, bool eq, const char *e, const char *f, unsigned long long n) { if ((l == r) != eq) { fprintf(stderr, \"assertion failed: `%s`\\n  left:  %s\\n  right: %s\\n  at %s:%llu\\n\", e, l ? \"true\" : \"false\", r ? \"true\" : \"false\", f, n); fflush(NULL); abort(); } }\n",
            );
        }
        self.aux_mark(1u64 | bit as u64 << 1, 0xFFFF);
    }

    fn emit_forwarded_assert(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        t: &ir::Terminator,
        line: u64,
        handled: &mut bool,
    ) bool {
        *handled = false;
        if t.args_len != 4 {
            return true;
        }
        let lo = b.oper_arg(t.args_start as usize);
        let ro = b.oper_arg((t.args_start + 1) as usize);
        let mut forwarded = false;
        let lop = b.operand(lo);
        if lop.kind == ir::OP_COPY || lop.kind == ir::OP_MOVE {
            let pl = b.place(lop.data);
            forwarded = (pl.proj_len == 0 || pl.proj_len == 1 && b.proj(pl.proj_start).kind == ir::PJ_DEREF) && *self.sx_call_fwd.at(
                pl.base as usize,
            );
        }
        if !forwarded {
            let rop = b.operand(ro);
            if rop.kind == ir::OP_COPY || rop.kind == ir::OP_MOVE {
                let pl = b.place(rop.data);
                forwarded = (pl.proj_len == 0 || pl.proj_len == 1 && b.proj(pl.proj_start).kind == ir::PJ_DEREF) && *self.sx_call_fwd.at(
                    pl.base as usize,
                );
            }
        }
        let kind = self.assert_helper_kind(b, lo);
        if !forwarded || kind == 0 || self.assert_helper_kind(b, ro) != kind {
            return true;
        }
        self.ensure_assert_helper(kind);
        o.push_str("  __sc_assert_");
        o.push_str(
            if kind == 1 {
                "i64"
            } else if kind == 2 {
                "u64"
            } else if kind == 3 {
                "f64"
            } else {
                "bool"
            },
        );
        o.push_str("(");
        if !self.emit_operand(b, lo, o) {
            return false;
        }
        o.push_str(", ");
        if !self.emit_operand(b, ro, o) {
            return false;
        }
        o.push_str(", ");
        o.push_str(mbe::if_s(t.sw_len == 2, "true", "false"));
        o.push_str(", \"");
        let src = self.p().modules.at(b.module as usize).source.as_str();
        let lsp = b.constant(b.operand(b.oper_arg((t.args_start + 2) as usize)).data);
        let rsp = b.constant(b.operand(b.oper_arg((t.args_start + 3) as usize)).data);
        push_assert_src(src.slice(lsp.raw.start as usize, lsp.raw.end as usize), ESC_C, o);
        o.push_str(mbe::if_s(t.sw_len == 2, " == ", " != "));
        push_assert_src(src.slice(rsp.raw.start as usize, rsp.raw.end as usize), ESC_C, o);
        o.push_str("\", \"");
        push_c_escaped(self.p().assert_file(b.module as usize), o);
        o.push_str("\", ");
        o.push_u64(line);
        o.push_str(");\n");
        *handled = true;
        return true;
    }

    pub(module) fn emit_cond_negated(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, dst: &mut String) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            let pl = b.place(op.data);
            if pl.proj_len == 0 && *self.sx_inline.at(pl.base as usize) != ir::IR_NONE {
                let rv = b.rvalue(*self.sx_inline.at(pl.base as usize));
                if rv.kind == ir::RV_BINARY {
                    let mut x = rv.a;
                    let r = self.cmp_fold(b, &rv, &mut x);
                    if r >= 0 {
                        return self.emit_cmp_const(b, x, r == 0, dst);
                    }
                    let mut rm = b.module;
                    let mut rt = TYPE_NONE;
                    let aref = self.bin_op_ty(b, rv.a, &mut rm, &mut rt);
                    if !self.is_str_ty(rm, rt) && !self.op_dispatch_agg(rm, rt) {
                        let yk = *self.p().module_ast_const(rm).type_at(rt);
                        let is_float = yk.kind == TypeKind::TYPE_BUILTIN && (yk.builtin() == BuiltinType::BT_F32 || yk.builtin() == BuiltinType::BT_F64);
                        let t = rv.c as tt::TokenType;
                        let mut fop: str<'static> = "";
                        if t == tt::TokenType::EqualEqual {
                            fop = "!=";
                        } else if t == tt::TokenType::BangEqual {
                            fop = "==";
                        } else if !is_float {
                            if t == tt::TokenType::LessThan {
                                fop = ">=";
                            } else if t == tt::TokenType::GreaterThan {
                                fop = "<=";
                            } else if t == tt::TokenType::LessThanEqual {
                                fop = ">";
                            } else if t == tt::TokenType::GreaterThanEqual {
                                fop = "<";
                            }
                        }
                        if fop.len() != 0 {
                            let mut bm = b.module;
                            let mut bt = TYPE_NONE;
                            let bref = self.bin_op_ty(b, rv.b, &mut bm, &mut bt);
                            let pc = self.ptr_order_cast(rm, rt, t);
                            dst.push_str(pc);
                            let mut ok = self.emit_op_d(b, rv.a, aref, dst);
                            dst.push_str(" ");
                            dst.push_str(fop);
                            dst.push_str(" ");
                            dst.push_str(pc);
                            if ok {
                                ok = self.emit_op_d(b, rv.b, bref, dst);
                            }
                            return ok;
                        }
                    }
                }
            }
        }
        dst.push_str("!(");
        let ok = self.emit_operand(b, opid, dst);
        dst.push_str(")");
        return ok;
    }

    fn assert_value_line(self: &mut Self, o: &mut String, b: &ir::CoreBody, label: str, opid: ir::OperandId) bool {
        let mut ev = self.sget();
        let ok = self.emit_operand(b, opid, &mut ev);
        if ok {
            self.assert_value_line_i(o, b, label, opid, &ev);
        }
        self.sput(ev);
        return ok;
    }

    fn assert_value_line_i(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        label: str,
        opid: ir::OperandId,
        ev: &String,
    ) {
        let k = self.assert_helper_kind(b, opid);
        if k != 0 {
            o.push_str("fprintf(stderr, \"  ");
            o.push_str(label);
            o.push_str(
                switch k {
                    1 => " %lld\\n\", (long long)(",
                    2 => " %llu\\n\", (unsigned long long)(",
                    3 => " %g\\n\", (double)(",
                    _ => " %s\\n\", (",
                },
            );
            o.push_string(ev);
            o.push_str(mbe::if_s(k == 4, ") ? \"true\" : \"false\"); ", ")); "));
            return;
        }
        let y = self.rty_y(b, b.operand(opid).ty);
        if y.kind == TypeKind::TYPE_STRUCT {
            if self.is_prelude(y.module, y.as_data.decl, "str") {
                o.push_str("fprintf(stderr, \"  ");
                o.push_str(label);
                o.push_str(" \\\"%.*s\\\"\\n\", (int)(");
                o.push_string(ev);
                o.push_str(").len, (const char *)(");
                o.push_string(ev);
                o.push_str(").ptr); ");
                return;
            }
        }
    }

    fn emit_closure_store_arrays(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let mut lhs = self.sget();
        let mut post = self.sget();
        let mut ok = self.emit_place(b, s.place, &mut lhs);
        if ok {
            o.push_str("  ");
            o.push_string(&lhs);
            o.push_str(" = ");
            ok = self.emit_closure_env(b, rv, &lhs, o, &mut post);
            o.push_str(";\n");
            o.push_string(&post);
        }
        self.sput(lhs);
        self.sput(post);
        return ok;
    }

    fn emit_dyn_recv(self: &mut Self, b: &ir::CoreBody, dyn_recv: u32, dyn_stars: u32, sink: &mut String) bool {
        if dyn_stars != 0 {
            sink.push_str("(");
            for _s in 0..dyn_stars {
                sink.push_str("*");
            }
        }
        let ok = self.emit_operand(b, dyn_recv, sink);
        if dyn_stars != 0 {
            sink.push_str(")");
        }
        return ok;
    }

    // Emit the side-effecting portion of basic block `bi`'s terminator (`TM_DROP`, `TM_RETURN`,
    // `TM_UNREACHABLE`, `TM_ASSERT`, `TM_CALL`) into `o`; structured branch transfers are emitted by
    // `emit_layout`. Handles proved bounds-check elision, tail-call forwarding, coroutine cancellation
    // checks, and `dyn`/indirect/direct call ABI lowering.
    pub(module) fn emit_term_effect(self: &mut Self, o: &mut String, b: &ir::CoreBody, bi: u32) bool {
        let t = &b.block(bi).term;
        if t.kind == ir::TM_GOTO {
            return true;
        }
        // Drop-glue and return terminators (including array-return struct wrapping).
        if t.kind == ir::TM_DROP {
            if !*self.sx_drop.at(bi as usize) {
                return true;
            }
            let pl = b.place(t.a);
            let mut rm = b.module;
            let mut rt = pl.ty;
            self.rty(b, pl.ty, &mut rm, &mut rt);
            let y = *self.p().module_ast_const(rm).type_at(rt);
            if y.kind == TypeKind::TYPE_DYN {
                let mut pv = self.sget();
                let ok = self.emit_place(b, t.a, &mut pv);
                if ok {
                    CEmit::open_drop_guard(o, t);
                    o.push_string(&pv);
                    o.push_str(".vt->__free(");
                    o.push_string(&pv);
                    o.push_str(".data);");
                    o.push_str(mbe::if_s(t.args_len == 1, " }", ""));
                    o.push_str("\n");
                }
                self.sput(pv);
                return ok;
            }
            if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
                let mut em9 = rm;
                let mut et9 = y.as_data.elem;
                if self.mg.resolve(rm, y.as_data.elem, &mut em9, &mut et9) && self.is_destructible(em9, et9) {
                    if self.p().module_ast_const(em9).type_at(et9).kind == TypeKind::TYPE_ARRAY {
                        let mut pv = self.sget();
                        let mut ok = self.emit_place(b, t.a, &mut pv);
                        if ok {
                            let mut lv = String::from_str("(*");
                            lv.push_string(&pv);
                            lv.push_str(")");
                            if self.mg.ptr_wraps(em9, et9) {
                                lv.push_str(".e");
                            }
                            CEmit::open_drop_guard(o, t);
                            ok = self.array_free(em9, et9, &lv, 0, o);
                            o.push_str(mbe::if_s(t.args_len == 1, " }", ""));
                            o.push_str("\n");
                        }
                        self.sput(pv);
                        return ok;
                    }
                    CEmit::open_drop_guard(o, t);
                    if !self.free_expr(em9, et9, o) {
                        return self.fail("drop-ptr");
                    }
                    o.push_str("(");
                    let ok9 = self.emit_place(b, t.a, o);
                    o.push_str(");");
                    o.push_str(mbe::if_s(t.args_len == 1, " }", ""));
                    o.push_str("\n");
                    return ok9;
                }
            }
            if y.kind == TypeKind::TYPE_FUNCTION && !self.is_destructible(rm, rt) {
                return true;
            }
            if y.kind == TypeKind::TYPE_ARRAY {
                let mut pv = self.sget();
                let mut ok = self.emit_place(b, t.a, &mut pv);
                if ok {
                    CEmit::open_drop_guard(o, t);
                    ok = self.array_free(rm, rt, &pv, 0, o);
                    o.push_str(mbe::if_s(t.args_len == 1, " }", ""));
                    o.push_str("\n");
                }
                self.sput(pv);
                return ok;
            }
            if y.kind != TypeKind::TYPE_BUILTIN && y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                let mut fs = self.sget();
                let user = self.user_free_covers(rm, rt);
                if !self.mg.free_target(rm, rt, user, &mut fs) {
                    self.sput(fs);
                    return self.fail("drop");
                }
                if self.collect_demand {
                    self.note_free(rm, rt, &fs);
                }
                let mut pv = self.sget();
                let zdrop = self.mg.is_zst(rm, rt);
                let ok = if zdrop {
                    self.zst_sentinel_ref(rm, rt, &mut pv)
                } else {
                    self.emit_place(b, t.a, &mut pv)
                };
                if ok {
                    CEmit::open_drop_guard(o, t);
                    o.push_string(&fs);
                    o.push_str(mbe::if_s(zdrop, "(", "(&"));
                    o.push_string(&pv);
                    o.push_str(");");
                    o.push_str(mbe::if_s(t.args_len == 1, " }", ""));
                    o.push_str("\n");
                }
                self.sput(fs);
                self.sput(pv);
                return ok;
            }
            return true;
        }
        if t.kind == ir::TM_RETURN {
            if t.args_len == ir::RET_CANCEL {
                if self.noret {
                    o.push_str("  abort();\n");
                } else if b.returns == 1 && self.arr_ret {
                    o.push_str("  return (");
                    o.push_string(&self.mret);
                    o.push_str("){0};\n");
                } else if b.returns == 1 && !self.erased(b, b.local(0).ty) {
                    let k = self.c128_of(b, b.local(0).ty);
                    o.push_str(
                        mbe::if_s(
                            k == 0,
                            "  return (",
                            mbe::if_s(k == 1, "  return SC_C128_IN_S((", "  return SC_C128_IN_U(("),
                        ),
                    );
                    if !self.ty_c(b.module, b.local(0).ty, "", o) {
                        return false;
                    }
                    o.push_str("){");
                    o.push_str("0");
                    o.push_str(mbe::if_s(k == 0, "};\n", "});\n"));
                } else if b.returns > 1 {
                    let rz9 = self.stored_returns(b);
                    if rz9 == 0 {
                        o.push_str("  return;\n");
                    } else {
                        o.push_str("  return (");
                        o.push_string(&self.mret);
                        o.push_str("){0};\n");
                    }
                } else {
                    o.push_str("  return;\n");
                }
                return true;
            }
            if b.returns == 1 && self.arr_ret {
                o.push_str("  { ");
                o.push_string(&self.mret);
                o.push_str(" __ar; memcpy(__ar._a, _0, sizeof(__ar._a)); return __ar; }\n");
            } else if b.returns == 1 {
                if self.erased(b, b.local(0).ty) {
                    o.push_str("  return;\n");
                } else {
                    let k = self.c128_of(b, b.local(0).ty);
                    o.push_str(
                        mbe::if_s(
                            k == 0,
                            "  return _0;\n",
                            mbe::if_s(k == 1, "  return SC_C128_IN_S(_0);\n", "  return SC_C128_IN_U(_0);\n"),
                        ),
                    );
                }
            } else if b.returns > 1 {
                let rmat9 = self.stored_returns(b);
                if rmat9 == 0 {
                    o.push_str("  return;\n");
                    return true;
                }
                let mut has_arr = false;
                for r in 0..b.returns {
                    has_arr = has_arr || !self.erased(b, b.local(r).ty) && self.arr_n(b, b.local(r).ty) >= 0;
                }
                if has_arr {
                    o.push_str("  { ");
                    o.push_string(&self.mret);
                    o.push_str(" __ar;");
                    for r in 0..b.returns {
                        if self.erased(b, b.local(r).ty) {
                            continue;
                        }
                        if self.arr_n(b, b.local(r).ty) >= 0 {
                            o.push_str(" memcpy(__ar._");
                            o.push_u64(r);
                            o.push_str(", _");
                            o.push_u64(r);
                            o.push_str(", sizeof(__ar._");
                            o.push_u64(r);
                            o.push_str("));");
                            continue;
                        }
                        o.push_str(" __ar._");
                        o.push_u64(r);
                        o.push_str(" = ");
                        if *self.sx_inline.at(r as usize) != ir::IR_NONE {
                            if !self.emit_rvalue(b, *self.sx_inline.at(r as usize), o) {
                                return false;
                            }
                        } else {
                            o.push_str("_");
                            o.push_u64(r);
                        }
                        o.push_str(";");
                    }
                    o.push_str(" return __ar; }\n");
                    return true;
                }
                o.push_str("  return (");
                o.push_string(&self.mret);
                o.push_str("){ ");
                let mut re9: u32 = 0;
                for r in 0..b.returns {
                    if self.erased(b, b.local(r).ty) {
                        continue;
                    }
                    if re9 != 0 {
                        o.push_str(", ");
                    }
                    re9 += 1;
                    o.push_str("._");
                    o.push_u64(r);
                    o.push_str(" = ");
                    if *self.sx_inline.at(r as usize) != ir::IR_NONE {
                        if !self.emit_rvalue(b, *self.sx_inline.at(r as usize), o) {
                            return false;
                        }
                    } else {
                        o.push_str("_");
                        o.push_u64(r);
                    }
                }
                o.push_str(" };\n");
            } else if self.noret {
                o.push_str("  abort();\n");
            } else {
                o.push_str("  return;\n");
            }
            return true;
        }
        // Assertion and unreachable traps.
        if t.kind == ir::TM_UNREACHABLE {
            o.push_str("  abort();\n");
            return true;
        }
        if t.kind == ir::TM_ASSERT {
            if t.proved == ir::CP_ASSUME || self.assert_holds_const(b, t) {
                return true;
            }
            let src = self.p().modules.at(b.module as usize).source.as_str();
            let file = self.p().assert_file(b.module as usize);
            let line = self.src_line(b.module, t.span.start);
            let mut handled = false;
            if !self.emit_forwarded_assert(o, b, t, line, &mut handled) {
                return false;
            }
            if handled {
                return true;
            }
            o.push_str("  if (");
            let mut ok = self.emit_cond_negated(b, t.a, o);
            if !ok {
                return false;
            }
            o.push_str(") { ");
            if t.args_len == 4 {
                let lsp = b.constant(b.operand(b.oper_arg((t.args_start + 2) as usize)).data);
                let rsp = b.constant(b.operand(b.oper_arg((t.args_start + 3) as usize)).data);
                o.push_str("fprintf(stderr, \"assertion failed: `");
                if t.sw_len == 4 || t.sw_len == 5 {
                    o.push_str("allocs(");
                    push_assert_src(src.slice(lsp.raw.start as usize, lsp.raw.end as usize), ESC_FMT, o);
                    if t.sw_len == 4 {
                        o.push_str(") <= 0");
                    } else {
                        o.push_str(") <= ");
                        push_assert_src(src.slice(rsp.raw.start as usize, rsp.raw.end as usize), ESC_FMT, o);
                    }
                } else {
                    push_assert_src(src.slice(lsp.raw.start as usize, lsp.raw.end as usize), ESC_FMT, o);
                    if t.sw_len == 2 {
                        o.push_str(" == ");
                    } else {
                        o.push_str(" != ");
                    }
                    push_assert_src(src.slice(rsp.raw.start as usize, rsp.raw.end as usize), ESC_FMT, o);
                }
                o.push_str("`\\n\"); ");
                ok = self.assert_value_line(o, b, "left: ", b.oper_arg(t.args_start as usize)) && self.assert_value_line(
                    o,
                    b,
                    "right:",
                    b.oper_arg((t.args_start + 1) as usize),
                );
                if !ok {
                    return false;
                }
            } else {
                let msg = t.args_len == 1;
                if msg {
                    self.mg.need_name(fnv("str"), true);
                    o.push_str("const str __scm = ");
                    if !self.emit_operand(b, b.oper_arg(t.args_start as usize), o) {
                        return false;
                    }
                    o.push_str("; ");
                }
                o.push_str("__sc_assert_fail(\"assertion failed: `");
                push_assert_src(src.slice(t.span.start as usize, t.span.end as usize), ESC_TEXT, o);
                o.push_str(mbe::if_s(msg, "`: \", __scm.ptr, __scm.len, \"", "`\", 0, 0, \""));
                o.push_str("\\n  at ");
                push_fmt_escaped(file, false, o);
                o.push_str(":");
                o.push_u64(line);
                o.push_str("\\n\"); }\n");
                return true;
            }
            o.push_str("fprintf(stderr, \"  at ");
            push_fmt_escaped(file, true, o);
            o.push_str(":");
            o.push_u64(line);
            o.push_str("\\n\"); fflush(NULL); abort(); }\n");
            return true;
        }
        if t.kind == ir::TM_SWITCH {
            return true;
        }
        // Direct, indirect, `dyn`, and proved-bounds-elided function calls.
        if t.kind == ir::TM_CALL {
            let mut dyn_stars: u32 = 0;
            let mut om0 = b.module;
            let mut ot0 = TYPE_NONE;
            let dyn_recv = self.dyn_recv_of(b, t, &mut om0, &mut ot0, &mut dyn_stars);
            if dyn_recv != ir::IR_NONE && !self.dyn_request(om0, ot0) {
                return false;
            }
            if dyn_recv == ir::IR_NONE && t.proved == ir::CP_BOUNDS && t.callee.node != NODE_NONE {
                let pr = self.emit_proved_bounds_call(b, t, o);
                if pr == 1 {
                    return true;
                }
                if pr == 2 {
                    return false;
                }
            }
            if self.collect_demand && dyn_recv == ir::IR_NONE {
                self.collect_extern_proto(t.callee);
            }
            let mut fwd_r = ir::IR_NONE;
            if t.dests_len == 1 && b.place(b.dest_arg(t.dests_start as usize)).proj_len == 0 {
                let rb = b.place(b.dest_arg(t.dests_start as usize)).base;
                if *self.sx_call_fwd.at(rb as usize) {
                    fwd_r = rb;
                    self.mg.need_ty(b.module, b.local(rb).ty);
                }
            }
            let mut want = false;
            let mut arrdst = false;
            let mut arrty = self.sget();
            let mut fuse_sub = false;
            let mut droot: u32 = 0;
            if t.dests_len == 1 && fwd_r == ir::IR_NONE {
                let dp = b.dest_arg(t.dests_start as usize);
                let dty = b.place(dp).ty;
                want = !self.erased(b, dty);
                if dty == TYPE_NONE && t.callee.node != NODE_NONE {
                    let ca9 = self.p().module_ast_const(t.callee.module);
                    let fd9 = ca9.at_const(t.callee.node);
                    want = fd9.kind == NodeKind::NODE_FUNCTION && ca9.ext(t.callee.node).function.returns.len != 0 && !self.pack_void(
                        b,
                        b.place(dp).base,
                    );
                } else if dty == TYPE_NONE && t.a != ir::IR_NONE {
                    let mut pk9 = self.sget();
                    want = self.mg.fn_ret_pack(b.module, b.operand(t.a).ty, &mut pk9) && !self.pack_void(
                        b,
                        b.place(dp).base,
                    );
                    self.sput(pk9);
                }
                if want && dty != TYPE_NONE && self.arr_n(b, dty) > 0 {
                    let mut rtys = Vector::<TypeId>::new();
                    rtys.push(dty);
                    arrdst = self.mg.ret_pack(b.module, &rtys, &mut arrty);
                }
                if want && !arrdst {
                    let pl = b.place(dp);
                    droot = *self.sx_coal.at(pl.base as usize);
                    fuse_sub = pl.proj_len == 0 && *self.sx_fuse.at(droot as usize) && !*self.sx_declared.at(
                        droot as usize,
                    );
                }
            }
            let plain = fwd_r == ir::IR_NONE && !arrdst && !fuse_sub;
            let mut line = self.sget();
            let mut dplace = self.sget();
            let mut ok = true;
            {
                let sink: &mut String = if plain {
                    &mut *o
                } else {
                    &mut line
                };
                if plain {
                    sink.push_str("  ");
                }
                if t.dests_len == 1 && fwd_r == ir::IR_NONE {
                    let dp = b.dest_arg(t.dests_start as usize);
                    if want && arrdst {
                        ok = self.emit_place(b, dp, &mut dplace);
                    } else if want {
                        if fuse_sub {
                            let mut lhs = self.sget();
                            ok = self.emit_place(b, dp, &mut lhs);
                            if ok {
                                let mut decl = self.sget();
                                let lty = b.local(droot).ty;
                                if lty == TYPE_NONE {
                                    ok = self.untyped_ret_struct(b, droot, &mut decl);
                                    if ok {
                                        decl.push_str(" ");
                                        decl.push_string(&lhs);
                                    }
                                } else {
                                    ok = self.ty_c(b.module, lty, &lhs, &mut decl);
                                }
                                if ok {
                                    self.sx_declared.set(droot as usize, true);
                                    sink.push_string(&decl);
                                }
                                self.sput(decl);
                            }
                            self.sput(lhs);
                        } else {
                            ok = self.emit_place(b, dp, sink);
                        }
                        sink.push_str(" = ");
                    }
                }
                let mut env_first = false;
                let mut dyn_val = false;
                let mut split = false;
                let mut sym_end: usize = 0;
                let mut views = Vector::<usize>::new();
                let mut c128: u8 = 0;
                if ok && t.dests_len == 1 {
                    let dty = b.place(b.dest_arg(t.dests_start as usize)).ty;
                    c128 = self.c128_of(b, dty);
                    if c128 != 0 {
                        sink.push_str("SC_C128_OUT(");
                        ok = self.ty_c(b.module, dty, "", sink);
                        sink.push_str(", ");
                    }
                }
                if ok && t.callee.node == NODE_NONE {
                    let cop = b.operand(t.a);
                    let mut cm_v = b.module;
                    let mut ct_v = cop.ty;
                    let mut env_v: usize = 0;
                    if !self.mg.resolve_env(b.module, cop.ty, &mut cm_v, &mut ct_v, &mut env_v) {
                        cm_v = b.module;
                        ct_v = cop.ty;
                        env_v = self.mg.subs.len();
                    }
                    let cy = *self.p().module_ast_const(cm_v).type_at(ct_v);
                    if cy.kind == TypeKind::TYPE_DYN {
                        ok = self.dyn_request(cm_v, ct_v);
                        if ok {
                            ok = self.emit_operand(b, t.a, sink);
                        }
                        sink.push_str(".vt->call");
                        dyn_val = true;
                    } else if cy.kind == TypeKind::TYPE_FUNCTION {
                        if let Some(cf) = self.p().module_ast_const(cy.module).closure_fact_ref(cy.as_data.decl) {
                            if cf.ncaps != 0 {
                                let h0 = self.mg.hide_from(env_v, cm_v, ct_v);
                                ok = self.mg.closure_sym_ty(cm_v, &cy, sink);
                                self.mg.unhide(h0);
                                env_first = true;
                            }
                        }
                    }
                    if ok && !env_first && !dyn_val {
                        ok = self.emit_operand(b, t.a, sink);
                    }
                } else if ok && dyn_recv != ir::IR_NONE {
                    ok = self.emit_dyn_recv(b, dyn_recv, dyn_stars, sink);
                    sink.push_str(".vt->");
                    let ca0 = self.p().module_ast_const(t.callee.module);
                    let mname = ca0.at_const(ca0.ext_name(t.callee.node)).as_data.name.text;
                    if self.p().modules.at(t.callee.module as usize).source.as_str().slice(
                        mname.start as usize,
                        mname.end as usize,
                    ) == "free" {
                        sink.push_str("__free");
                    } else {
                        self.mg.ident(t.callee.module, mname, sink);
                        if ca0.ext(t.callee.node).function.generics.len != 0 {
                            let mut tsfx = self.sget();
                            ok = self.dyn_slot_targs_suffix(b, t, &mut tsfx);
                            if ok && tsfx.len() != 0 {
                                sink.push_str("__");
                                sink.push_string(&tsfx);
                            }
                            self.sput(tsfx);
                        }
                    }
                } else if ok && self.counted_call(b, t) {
                    sink.push_str("(uint32_t)");
                } else if ok {
                    if t.dests_len == 1 && self.extern_fn(t.callee) && self.wrap_ptr(
                        b,
                        b.place(b.dest_arg(t.dests_start as usize)).ty,
                    ) {
                        sink.push_str("(void *)");
                    }
                    ok = self.term_callee_sym(b, t, true, sink);
                    sym_end = sink.len();
                    split = ok && self.split_callee(t.callee);
                }
                if ok {
                    sink.push_str("(");
                    let mut na9: u32 = 0;
                    if env_first {
                        sink.push_str("&");
                        ok = self.emit_operand(b, t.a, sink);
                        na9 += 1;
                    }
                    if dyn_val {
                        ok = self.emit_operand(b, t.a, sink);
                        sink.push_str(".data");
                        na9 += 1;
                    }
                    for i in 0..t.args_len {
                        if !ok {
                            break;
                        }
                        if dyn_recv != ir::IR_NONE && i == 0 {
                            ok = self.emit_dyn_recv(b, dyn_recv, dyn_stars, sink);
                            sink.push_str(".data");
                            na9 += 1;
                            continue;
                        }
                        let opid2 = b.oper_arg((t.args_start + i) as usize);
                        if self.arg_slot_erased(b, t.callee, i, opid2) {
                            continue;
                        }
                        if na9 != 0 {
                            sink.push_str(", ");
                        }
                        na9 += 1;
                        let view = split && self.split_arg(b, t.callee, i, opid2);
                        let a0 = sink.len();
                        let f0 = self.fwd_spelled;
                        ok = self.emit_call_arg(b, t.callee, i, opid2, sink);
                        if view {
                            split = self.fwd_spelled == f0;
                            views.push(a0);
                            views.push(sink.len());
                        }
                    }
                    if ok && split && views.len() != 0 {
                        split_views(sink, &views);
                        sink.insert_str(sym_end, "__r");
                    }
                    if c128 != 0 {
                        sink.push_str(")");
                    }
                }
            }
            if ok && fwd_r != ir::IR_NONE {
                line.push_str(")");
                let off = self.sx_cs_pool.len() as u32;
                self.sx_cs_pool.push_string(&line);
                let root = *self.sx_coal.at(fwd_r as usize);
                if root != fwd_r {
                    self.sx_cs_off.set(root as usize, off);
                    self.sx_cs_len.set(root as usize, line.len() as u32);
                }
                self.sx_cs_off.set(fwd_r as usize, off);
                self.sx_cs_len.set(fwd_r as usize, line.len() as u32);
            } else if ok && arrdst {
                o.push_str("  { ");
                o.push_string(&arrty);
                o.push_str(" __ar = ");
                o.push_string(&line);
                o.push_str("); memcpy(");
                o.push_string(&dplace);
                o.push_str(", __ar._a, sizeof(__ar._a)); }\n");
            } else if ok && plain {
                o.push_str(");\n");
            } else if ok {
                o.push_str("  ");
                o.push_string(&line);
                o.push_str(");\n");
            }
            self.sput(line);
            self.sput(dplace);
            self.sput(arrty);
            return ok;
        }
        return self.fail("terminator");
    }

    // Fast-path C emission for std slice/vector/string indexing calls whose bounds check was
    // statically discharged by the verifier (`SBK_*`), emitting direct unchecked pointer indexing.
    // Returns 0 if not eligible, 1 on emitted success, or 2 on emission failure.
    fn emit_proved_bounds_call(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator, o: &mut String) u8 {
        let sbk = inl::std_bounds_kind(self.p(), t.callee, t.args_len);
        if sbk == ir::SBK_NONE {
            return 0;
        }
        let op0 = b.oper_arg(t.args_start as usize);
        let aty0 = b.operand(op0).ty;
        if aty0 != TYPE_NONE {
            let mut rm0 = b.module;
            let mut rt0 = TYPE_NONE;
            if self.mg.resolve(b.module, aty0, &mut rm0, &mut rt0) {
                let y0 = *self.p().module_ast_const(rm0).type_at(rt0);
                if y0.kind == TypeKind::TYPE_REFERENCE || y0.kind == TypeKind::TYPE_POINTER {
                    self.mg.need_ty(rm0, y0.as_data.elem);
                } else {
                    self.mg.need_ty(rm0, rt0);
                }
            }
        }
        if sbk == ir::SBK_ARR_ELEM_PTR || sbk == ir::SBK_ARR_RANGE_SLICE || sbk == ir::SBK_ARR_SET {
            let mut rm0 = b.module;
            let mut rt0 = TYPE_NONE;
            if aty0 != TYPE_NONE && self.mg.resolve(b.module, aty0, &mut rm0, &mut rt0) {
                let y0 = *self.p().module_ast_const(rm0).type_at(rt0);
                let arr_t = if y0.kind == TypeKind::TYPE_REFERENCE || y0.kind == TypeKind::TYPE_POINTER {
                    y0.as_data.elem
                } else {
                    rt0
                };
                if self.mg.is_zst(rm0, arr_t) {
                    return 0;
                }
            }
        }
        if sbk == ir::SBK_ELEM_SET || sbk == ir::SBK_SLICE_SET || sbk == ir::SBK_ARR_SET {
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let op2 = b.oper_arg((t.args_start + 2) as usize);
            let aty2 = b.operand(op2).ty;
            let mut em = b.module;
            let mut et = TYPE_NONE;
            if aty2 == TYPE_NONE || !self.mg.resolve(b.module, aty2, &mut em, &mut et) {
                return 0;
            }
            if self.is_destructible(em, et) || self.erased(b, aty2) || self.arr_n(b, aty2) > 0 {
                return 0;
            }
            let mut recv = self.sget();
            let mut idx = self.sget();
            let mut val = self.sget();
            let ok = self.emit_call_arg(b, t.callee, 0, op0, &mut recv) && self.emit_call_arg(
                b,
                t.callee,
                1,
                op1,
                &mut idx,
            ) && self.emit_call_arg_v(b, t.callee, 2, op2, &mut val);
            if ok {
                o.push_str("  (");
                o.push_string(&recv);
                if sbk == ir::SBK_SLICE_SET {
                    o.push_str(").ptr[");
                } else if sbk == ir::SBK_ARR_SET {
                    o.push_str(")->data[");
                } else {
                    o.push_str(")->ptr[");
                }
                o.push_string(&idx);
                o.push_str("] = ");
                o.push_string(&val);
                o.push_str(";\n");
            }
            self.sput(recv);
            self.sput(idx);
            self.sput(val);
            return if ok {
                1u8
            } else {
                2u8
            };
        }
        if t.dests_len != 1 {
            return 0;
        }
        let dp = b.dest_arg(t.dests_start as usize);
        let dty = b.place(dp).ty;
        if dty == TYPE_NONE || self.erased(b, dty) || self.arr_n(b, dty) > 0 {
            return 0;
        }
        self.mg.need_ty(b.module, dty);
        let pl = b.place(dp);
        let droot = *self.sx_coal.at(pl.base as usize);
        let fuse_sub = pl.proj_len == 0 && *self.sx_fuse.at(droot as usize) && !*self.sx_declared.at(droot as usize);
        let mut lhs = self.sget();
        let mut ok = self.emit_place(b, dp, &mut lhs);
        if !ok {
            self.sput(lhs);
            return 2;
        }
        let mut recv = self.sget();
        ok = self.emit_call_arg(b, t.callee, 0, op0, &mut recv);
        if !ok {
            self.sput(lhs);
            self.sput(recv);
            return 2;
        }
        if sbk == ir::SBK_ELEM_PTR || sbk == ir::SBK_ARR_ELEM_PTR || sbk == ir::SBK_STR_BYTE_AT {
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let mut idx = self.sget();
            ok = self.emit_call_arg(b, t.callee, 1, op1, &mut idx);
            if ok {
                let mut zst_elem = false;
                if sbk == ir::SBK_ELEM_PTR {
                    let mut rm = b.module;
                    let mut rt = TYPE_NONE;
                    if self.mg.resolve(b.module, dty, &mut rm, &mut rt) {
                        let ry = *self.p().module_ast_const(rm).type_at(rt);
                        if ry.kind == TypeKind::TYPE_REFERENCE || ry.kind == TypeKind::TYPE_POINTER {
                            zst_elem = self.mg.is_zst(rm, ry.as_data.elem);
                        }
                    }
                }
                o.push_str("  ");
                if fuse_sub {
                    let mut decl = self.sget();
                    ok = self.ty_c(b.module, dty, &lhs, &mut decl);
                    if ok {
                        self.sx_declared.set(droot as usize, true);
                        o.push_string(&decl);
                    }
                    self.sput(decl);
                } else {
                    o.push_string(&lhs);
                }
                if ok {
                    o.push_str(" = ");
                    if sbk == ir::SBK_STR_BYTE_AT {
                        o.push_str("((");
                        o.push_string(&recv);
                        o.push_str(")->ptr[");
                        o.push_string(&idx);
                        o.push_str("]);\n");
                    } else if sbk == ir::SBK_ARR_ELEM_PTR {
                        o.push_str("(&(");
                        o.push_string(&recv);
                        o.push_str(")->data[");
                        o.push_string(&idx);
                        o.push_str("]);\n");
                    } else if zst_elem {
                        o.push_str("((");
                        o.push_string(&recv);
                        o.push_str(")->ptr);\n");
                    } else {
                        o.push_str("((");
                        o.push_string(&recv);
                        o.push_str(")->ptr + (");
                        o.push_string(&idx);
                        o.push_str("));\n");
                    }
                }
            }
            self.sput(idx);
            self.sput(lhs);
            self.sput(recv);
            return if ok {
                1u8
            } else {
                2u8
            };
        }
        if sbk == ir::SBK_STR_SLICE {
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let op2 = b.oper_arg((t.args_start + 2) as usize);
            let mut lo = self.sget();
            let mut hi = self.sget();
            let mut rty_s = self.sget();
            ok = self.emit_call_arg(b, t.callee, 1, op1, &mut lo) && self.emit_call_arg(b, t.callee, 2, op2, &mut hi) && self.ty_c(
                b.module,
                dty,
                "",
                &mut rty_s,
            );
            if ok && fuse_sub {
                let mut decl = self.sget();
                ok = self.ty_c(b.module, dty, &lhs, &mut decl);
                if ok {
                    self.sx_declared.set(droot as usize, true);
                    o.push_str("  ");
                    o.push_string(&decl);
                    o.push_str(";\n");
                }
                self.sput(decl);
            }
            if ok {
                o.push_str("  { size_t __sc_lo = (");
                o.push_string(&lo);
                o.push_str("); size_t __sc_hi = (");
                o.push_string(&hi);
                o.push_str("); ");
                o.push_string(&lhs);
                o.push_str(" = (");
                o.push_string(&rty_s);
                o.push_str("){ .ptr = (");
                o.push_string(&recv);
                o.push_str(")->ptr + __sc_lo, .len = __sc_hi - __sc_lo }; }\n");
            }
            self.sput(lo);
            self.sput(hi);
            self.sput(rty_s);
            self.sput(lhs);
            self.sput(recv);
            return if ok {
                1u8
            } else {
                2u8
            };
        }
        if sbk == ir::SBK_RANGE_SLICE || sbk == ir::SBK_ARR_RANGE_SLICE {
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let r_ty = b.operand(op1).ty;
            self.mg.need_ty(b.module, r_ty);
            let mut zst_elem = false;
            {
                let mut rm = b.module;
                let mut rt = TYPE_NONE;
                if self.mg.resolve(b.module, dty, &mut rm, &mut rt) {
                    let ry = *self.p().module_ast_const(rm).type_at(rt);
                    if ry.kind == TypeKind::TYPE_INSTANCE {
                        let inst = self.p().module_ast_const(rm).instance(ry.as_data.inst);
                        if inst.n != 0 {
                            zst_elem = self.mg.is_zst(rm, inst.args[0]);
                        }
                    }
                }
            }
            let mut rng = self.sget();
            let mut rng_ty = self.sget();
            let mut rty_s = self.sget();
            ok = self.emit_call_arg(b, t.callee, 1, op1, &mut rng) && self.ty_c(b.module, r_ty, "", &mut rng_ty) && self.ty_c(
                b.module,
                dty,
                "",
                &mut rty_s,
            );
            if ok && fuse_sub {
                let mut decl = self.sget();
                ok = self.ty_c(b.module, dty, &lhs, &mut decl);
                if ok {
                    self.sx_declared.set(droot as usize, true);
                    o.push_str("  ");
                    o.push_string(&decl);
                    o.push_str(";\n");
                }
                self.sput(decl);
            }
            if ok {
                o.push_str("  { ");
                o.push_string(&rng_ty);
                o.push_str(" __sc_r = (");
                o.push_string(&rng);
                o.push_str("); size_t __sc_hi = __sc_r.end + (size_t)__sc_r.inclusive; ");
                o.push_string(&lhs);
                o.push_str(" = (");
                o.push_string(&rty_s);
                o.push_str("){ .ptr = (");
                o.push_string(&recv);
                if sbk == ir::SBK_ARR_RANGE_SLICE {
                    o.push_str(")->data");
                } else {
                    o.push_str(")->ptr");
                }
                if !zst_elem {
                    o.push_str(" + __sc_r.start");
                }
                o.push_str(", .len = __sc_hi - __sc_r.start }; }\n");
            }
            self.sput(rng);
            self.sput(rng_ty);
            self.sput(rty_s);
            self.sput(lhs);
            self.sput(recv);
            return if ok {
                1u8
            } else {
                2u8
            };
        }
        self.sput(lhs);
        self.sput(recv);
        return 0;
    }
}
