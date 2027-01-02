// Call argument lowering, place/operand/constant emission, range/comparison folding,
// and rvalue, slice, aggregate, and closure-environment C11 emission.
import emit::cemit::core as *;
import emit::cemit::dyn_glue as *;
import emit::cemit::symbols as *;
import ast::ast as *;
import emit::mangle as mbe;
import ir::layout as lay;
import ir::core as ir;
import lexer::token_type as tt;
import emit::simd_plan as sp;
import ir::cpu_features as cf;
import typechecker::render as rnd;
import build_system::ext as ext;

extend CEmit {
    pub(module) fn emit_call_arg(
        self: &mut Self,
        b: &ir::CoreBody,
        callee0: DefId,
        i: u32,
        opid: ir::OperandId,
        dst: &mut String,
    ) bool {
        let mut rm = b.module;
        let mut rt = b.operand(opid).ty;
        if rt != TYPE_NONE && (callee0.node == NODE_NONE || self.param_decl_kind(callee0, i) == TypeKind::TYPE_ARRAY) {
            self.rty(b, rt, &mut rm, &mut rt);
            let y = *self.p().module_ast_const(rm).type_at(rt);
            if y.kind == TypeKind::TYPE_ARRAY && self.p().module_ast_const(rm).type_at(y.as_data.arr.elem).kind == TypeKind::TYPE_ARRAY {
                dst.push_str("(");
                if !self.mg.param_ctype(rm, y.as_data.arr.elem, "(*)", dst) {
                    return self.fail("ctype");
                }
                dst.push_str(")");
            }
        }
        return self.emit_call_arg_i(b, callee0, i, opid, dst);
    }

    fn emit_call_arg_i(self: &mut Self, b: &ir::CoreBody, callee0: DefId, i: u32, opid: ir::OperandId, dst: &mut String) bool {
        let k = self.c128_arg(b, callee0, i, opid);
        if k != 0 {
            dst.push_str(mbe::if_s(k == 1, "SC_C128_IN_S(", "SC_C128_IN_U("));
        }
        let ok = self.emit_call_arg_v(b, callee0, i, opid, dst);
        if k != 0 {
            dst.push_str(")");
        }
        return ok;
    }

    // Emit argument `i` (`opid`) of a call to `callee0` into `dst`.
    // Handles C variadic default promotions, extern array decay/wrapper unwrapping, and implicit
    // pointer/slice/value ABI coercions matching `callee0`'s declared parameter type.
    pub(module) fn emit_call_arg_v(
        self: &mut Self,
        b: &ir::CoreBody,
        callee0: DefId,
        i: u32,
        opid: ir::OperandId,
        dst: &mut String,
    ) bool {
        if callee0.node == NODE_NONE {
            return self.emit_operand(b, opid, dst);
        }
        let mut callee = callee0;
        if self.mg.in_interface(callee0.module, callee0.node) != NODE_NONE && self.mg.last_method_def.node != NODE_NONE {
            callee = self.mg.last_method_def;
        }
        let fa = self.p().module_ast_const(callee.module);
        let fnn = fa.at_const(callee.node);
        if fnn.kind == NodeKind::NODE_FUNCTION && i >= fa.ext(callee.node).function.params.len && fa.ext(callee.node).function.is_variadic() {
            return self.emit_vararg(b, opid, dst);
        }
        if self.extern_fn(callee) && self.wrap_ptr(b, b.operand(opid).ty) {
            dst.push_str("(void *)(");
            let okx = self.emit_operand(b, opid, dst);
            dst.push_str(")");
            return okx;
        }
        if self.extern_fn(callee) && self.void_ptr_param(callee, i) && self.typed_ptr(b, b.operand(opid).ty) {
            dst.push_str("(void *)(");
            let okv = self.emit_operand(b, opid, dst);
            dst.push_str(")");
            return okv;
        }
        let mut want_ref = false;
        let mut want_val = false;
        let mut param_box = false;
        if fnn.kind == NodeKind::NODE_FUNCTION {
            let ps = fa.ext(callee.node).function.params;
            if i < ps.len {
                let pn = fa.at_const(fa.list(ps)[i as usize]);
                if pn.kind == NodeKind::NODE_PARAMETER && pn.as_data.parameter.ty != NODE_NONE {
                    let mut pty = fa.type_of(pn.as_data.parameter.ty);
                    let mut fap = fa;
                    if pty != TYPE_NONE && (fap.type_at(pty).kind == TypeKind::TYPE_GENERIC || fap.type_at(pty).kind == TypeKind::TYPE_ASSOC) {
                        let mut xm = callee.module;
                        let mut xt = pty;
                        let grounded = self.mg.resolve(callee.module, pty, &mut xm, &mut xt);
                        let xk = self.p().module_ast_const(xm).type_at(xt).kind;
                        if grounded && xk != TypeKind::TYPE_GENERIC && xk != TypeKind::TYPE_ASSOC {
                            pty = xt;
                            fap = self.p().module_ast_const(xm);
                        } else {
                            pty = TYPE_NONE;
                        }
                    }
                    if pty != TYPE_NONE && fap.type_at(pty).kind != TypeKind::TYPE_REFERENCE && fap.type_at(pty).kind != TypeKind::TYPE_POINTER {
                        want_val = true;
                        if fap.type_at(pty).kind == TypeKind::TYPE_BUILTIN {
                            if fap.type_at(pty).builtin() == BuiltinType::BT_F64 && self.is_f32(
                                b,
                                self.operand_ty(b, opid),
                            ) {
                                dst.push_str("(double)(");
                                let okd = self.emit_operand(b, opid, dst);
                                dst.push_str(")");
                                return okd;
                            }
                            if self.extern_fn(callee) && self.emit_int_arg(b, opid, fap.type_at(pty).builtin(), dst) {
                                return true;
                            }
                            let pbt = fap.type_at(pty).builtin();
                            let abt = self.int_builtin(b, self.operand_ty(b, opid));
                            if self.extern_fn(callee) && b.operand(opid).kind != ir::OP_CONST && abt != pbt && bt_int_width(
                                abt,
                                false,
                            ) != 0 && bt_int_width(pbt, false) != 0 {
                                dst.push_str("(");
                                dst.push_str(mbe::bt_c_decl(pbt));
                                dst.push_str(")(");
                                let okw = self.emit_operand(b, opid, dst);
                                dst.push_str(")");
                                return okw;
                            }
                            let op0 = b.operand(opid);
                            if op0.kind == ir::OP_CONST {
                                let c0 = b.constant(op0.data);
                                if c0.kind == ir::CK_WIDE {
                                    let a_w = self.p().module_ast_const(b.module);
                                    let w_w = *a_w.wide_lits.at(c0.val as usize);
                                    dst.push_str("0x");
                                    dst.push_hex(w_w.limbs[0], false);
                                    dst.push_str("ULL");
                                    return true;
                                }
                            }
                        }
                    }
                    if pty != TYPE_NONE && fap.type_at(pty).kind == TypeKind::TYPE_REFERENCE {
                        want_ref = true;
                        let pe = fap.type_at(pty).as_data.elem;
                        if pe != TYPE_NONE && fap.type_at(pe).kind == TypeKind::TYPE_GENERIC {
                            param_box = true;
                        } else if pe != TYPE_NONE && fap.type_at(pe).kind == TypeKind::TYPE_INSTANCE {
                            let pit = *fap.instance(fap.type_at(pe).as_data.inst);
                            param_box = self.is_prelude(pit.module, pit.decl, "Box");
                        }
                    }
                }
            }
        }
        if !want_ref {
            if want_val {
                let aty0 = self.operand_ty(b, opid);
                let mut rm0 = b.module;
                let mut rt0 = aty0;
                self.rty(b, aty0, &mut rm0, &mut rt0);
                if self.p().module_ast_const(rm0).type_at(rt0).kind == TypeKind::TYPE_REFERENCE {
                    dst.push_str("(*");
                    let ok0 = self.emit_operand(b, opid, dst);
                    dst.push_str(")");
                    return ok0;
                }
            }
            return self.emit_operand(b, opid, dst);
        }
        let aty = b.operand(opid).ty;
        let mut rm = b.module;
        let mut rt = aty;
        self.rty(b, aty, &mut rm, &mut rt);
        let mut ay = *self.p().module_ast_const(rm).type_at(rt);
        let mut through_ref = false;
        if ay.kind == TypeKind::TYPE_REFERENCE || ay.kind == TypeKind::TYPE_POINTER {
            let mut em2 = rm;
            let mut et2 = ay.as_data.elem;
            if self.mg.resolve(rm, ay.as_data.elem, &mut em2, &mut et2) {
                let ey = *self.p().module_ast_const(em2).type_at(et2);
                if ey.kind == TypeKind::TYPE_INSTANCE {
                    rm = em2;
                    rt = et2;
                    ay = ey;
                    through_ref = true;
                } else {
                    return self.emit_operand(b, opid, dst);
                }
            } else {
                return self.emit_operand(b, opid, dst);
            }
        }
        if ay.kind == TypeKind::TYPE_INSTANCE {
            let a2 = self.p().module_ast_const(rm);
            let it = *a2.instance(ay.as_data.inst);
            if !param_box && self.is_prelude(it.module, it.decl, "Box") {
                let op9 = b.operand(opid);
                let folded = op9.kind != ir::OP_CONST && b.place(op9.data).proj_len == 0 && *self.sx_inline.at(
                    b.place(op9.data).base as usize,
                ) != ir::IR_NONE;
                dst.push_str(mbe::if_s(folded, "(", ""));
                let ok = self.emit_operand(b, opid, dst);
                dst.push_str(mbe::if_s(folded, ")", ""));
                dst.push_str(mbe::if_s(through_ref, "->ptr", ".ptr"));
                return ok;
            }
        }
        if through_ref {
            return self.emit_operand(b, opid, dst);
        }
        if !self.is_unit(b, aty) && self.erased(b, aty) {
            return self.zst_sentinel_ref(rm, rt, dst);
        }
        dst.push_str("&");
        return self.emit_operand(b, opid, dst);
    }

    pub(module) fn emit_array_copy(self: &mut Self, o: &mut String, b: &ir::CoreBody, dst: &String, src: ir::PlaceId) bool {
        o.push_str("  memcpy(&");
        o.push_string(dst);
        o.push_str(", ");
        let mut ok = self.emit_place(b, src, o);
        o.push_str(", sizeof(");
        if self.arr_n(b, b.place(src).ty) > 0 {
            ok = ok && self.ty_c(b.module, b.place(src).ty, "", o);
        } else {
            o.push_string(dst);
        }
        o.push_str("));\n");
        return ok;
    }

    fn place_field_arrow(self: &Self, rm: &mut ModuleId, rt: &mut TypeId, dst: &mut String, mk: usize) bool {
        let levels = self.peel_refs_in(rm, rt, true);
        if levels == 0 {
            return false;
        }
        for _k in 0..levels - 1 {
            dst.insert_str(mk, "(*");
            dst.push_str(")");
        }
        return true;
    }

    const fn plain_local(self: &Self, b: &ir::CoreBody, l: u32) bool {
        return !*self.sx_call_fwd.at(l as usize) && b.local(l).storage != ir::LS_STATIC_REF && !(self.cap_on && l >= self.cap_base && l as usize < self.cap_base as usize + self.cap_off.len());
    }

    pub(module) fn emit_place(self: &mut Self, b: &ir::CoreBody, pid: ir::PlaceId, dst: &mut String) bool {
        return self.emit_place_lim(b, pid, b.place(pid).proj_len, dst);
    }

    fn call_str_spell(self: &Self, l: u32, dst: &mut String) {
        let off = self.sx_cs_off[l as usize] as usize;
        let ln = self.sx_cs_len[l as usize] as usize;
        dst.push_str(self.sx_cs_pool.as_str().slice(off, off + ln));
    }

    fn emit_place_base(self: &mut Self, b: &ir::CoreBody, base: u32, dst: &mut String) bool {
        let d0 = dst.len();
        if *self.sx_call_fwd.at(base as usize) {
            self.fwd_spelled += 1;
            dst.push_str("(");
            self.call_str_spell(base, dst);
            dst.push_str(")");
        } else if b.local(base).storage == ir::LS_STATIC_REF {
            let item = b.local(base).item;
            self.mg.need_ty(b.module, b.local(base).ty);
            let mut cv8: i64 = 0;
            let mut bt8 = BuiltinType::BT_COUNT;
            let folded = self.mg.fold_param(item.module, item.node, &mut cv8, &mut bt8);
            if folded {
                if bt_is_unsigned(bt8) && cv8 < 0 {
                    dst.push_u64(cv8 as u64);
                    dst.push_str("ULL");
                } else if cv8 as u64 == 0x8000000000000000u64 {
                    dst.push_str("(-9223372036854775807LL - 1)");
                } else {
                    dst.push_i64(cv8);
                }
            }
            if !folded && (item.node == NODE_NONE || !self.mg.const_sym(item.module, item.node, dst)) {
                return self.fail("static-sym");
            }
            if self.collect_demand && !folded {
                let h = self.stat_key(fnv(dst.as_str().slice(d0, dst.len())), item);
                if self.mg.is_zst(b.module, b.local(base).ty) {} else {
                    let fresh = !self.stat_seen.contains(&h);
                    if self.mg.rec_on && self.mg.rec_dup_once(h ^ 8) {
                        let mut ev = mbe::RecEv::blank(mbe::RK_STAT);
                        ev.h = h;
                        ev.a = b.module;
                        ev.b = item.module;
                        ev.c = item.node;
                        ev.d = b.local(base).ty;
                        ev.s1.push_str(dst.as_str().slice(d0, dst.len()));
                        self.mg.rec.push(ev);
                    }
                    if fresh {
                        let mut symb = self.sget();
                        symb.push_str(dst.as_str().slice(d0, dst.len()));
                        let none = Vector::<mbe::MSub>::new();
                        let ok = self.stat_demand(h, b.module, item, b.local(base).ty, &symb, &none);
                        self.sput(symb);
                        if !ok && self.is_tls(item) {
                            return self.fail("tls-accessor");
                        }
                    }
                }
            }
            if !folded && self.is_tls(item) {
                dst.insert_str(d0, "(*");
                dst.push_str("__tls())");
            }
        } else if self.cap_on && base >= self.cap_base && base as usize < self.cap_base as usize + self.cap_off.len() {
            let k = base - self.cap_base;
            let cs = (*self.cap_off.at(k as usize)) as usize;
            let mutated = (self.cap_mut >> k as u64 & 1u64) != 0;
            dst.push_str(mbe::if_s(mutated, "(*__env->", "__env->"));
            dst.push_str(self.cap_pool.as_str().slice(cs, cs + (*self.cap_len.at(k as usize)) as usize));
            dst.push_str(mbe::if_s(mutated, ")", ""));
        } else {
            self.lspell(base, dst);
        }
        return true;
    }

    // Emit the C lvalue expression for place `pid` truncated to its first `lim` projections into `dst`.
    // Handles folded address-of locals, pointer/reference derefs, enum variant downcasts, tuple/struct
    // fields, and array/slice indexing.
    fn emit_place_lim(self: &mut Self, b: &ir::CoreBody, pid: ir::PlaceId, lim: u32, dst: &mut String) bool {
        let pl = b.place(pid);
        let fa = self.folded_address(b, pl.base);
        if lim == 0 {
            if fa != ir::IR_NONE {
                dst.push_str("(");
                let oka = self.emit_rvalue(b, *self.sx_inline.at((*self.sx_coal.at(pl.base as usize)) as usize), dst);
                dst.push_str(")");
                return oka;
            }
            return self.emit_place_base(b, pl.base, dst);
        }
        let mk = dst.len();
        let mut i0: u32 = 0;
        let mut pre = b.local(pl.base).ty;
        if fa != ir::IR_NONE {
            if !self.emit_place(b, fa, dst) {
                return false;
            }
            i0 = 1;
            pre = b.proj(pl.proj_start).ty;
        } else if !self.emit_place_base(b, pl.base, dst) {
            return false;
        }
        let mut ok = true;
        let mut pend_arrow = false;
        for i in i0..lim {
            if !ok {
                break;
            }
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_DEREF {
                let nxt = if i + 1 < lim {
                    b.proj(pl.proj_start + i + 1).kind
                } else {
                    0 as u8
                };
                if nxt == ir::PJ_FIELD || nxt == ir::PJ_DOWNCAST {
                    pend_arrow = true;
                } else {
                    self.mg.need_ty(b.module, pj.ty);
                    dst.insert_str(mk, "(*");
                    dst.push_str(")");
                    if self.mg.ptr_wraps(b.module, pj.ty) {
                        dst.push_str(".e");
                    }
                }
            } else if pj.kind == ir::PJ_FIELD || pj.kind == ir::PJ_DOWNCAST {
                let mut arrow = pend_arrow;
                pend_arrow = false;
                let mut fm = b.module;
                let mut ft = pre;
                self.rty(b, pre, &mut fm, &mut ft);
                if !arrow {
                    arrow = self.place_field_arrow(&mut fm, &mut ft, dst, mk);
                }
                if arrow || i == 0 && !self.plain_local(b, pl.base) {
                    self.mg.need_ty(fm, ft);
                }
                dst.push_str(mbe::if_s(arrow, "->", "."));
                if pj.kind == ir::PJ_DOWNCAST {
                    dst.push_str("payload.");
                }
                if pj.sub == NODE_NONE {
                    dst.push_str("_");
                    dst.push_u64(pj.data);
                } else {
                    let am = self.agg_module_res(fm, ft);
                    let fa = self.p().module_ast_const(am);
                    let sn = fa.at_const(pj.sub);
                    if pj.kind == ir::PJ_DOWNCAST {
                        self.mg.ident(am, fa.at_const(sn.as_data.variant.name).as_data.name.text, dst);
                    } else {
                        self.mg.field_ident(am, pj.sub, dst);
                    }
                }
            } else if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                let mut rm2 = b.module;
                let mut rt2 = pre;
                self.rty(b, pre, &mut rm2, &mut rt2);
                let mut g2 = 0;
                while g2 < 4 {
                    let py2 = *self.p().module_ast_const(rm2).type_at(rt2);
                    if py2.kind == TypeKind::TYPE_POINTER {
                        break;
                    }
                    if py2.kind != TypeKind::TYPE_REFERENCE {
                        break;
                    }
                    let el2 = py2.as_data.elem;
                    let mut nm2 = rm2;
                    let mut nt2 = el2;
                    if !self.mg.resolve(rm2, el2, &mut nm2, &mut nt2) {
                        break;
                    }
                    let ek2 = self.p().module_ast_const(nm2).type_at(nt2).kind;
                    let mut hop = ek2 == TypeKind::TYPE_ARRAY || ek2 == TypeKind::TYPE_SIMD;
                    if ek2 == TypeKind::TYPE_INSTANCE {
                        let a3 = self.p().module_ast_const(nm2);
                        let it3 = *a3.instance(a3.type_at(nt2).as_data.inst);
                        hop = self.is_prelude(it3.module, it3.decl, "Array") || self.is_prelude(
                            it3.module,
                            it3.decl,
                            "Vector",
                        ) || self.is_prelude(it3.module, it3.decl, "Slice") || self.is_prelude(
                            it3.module,
                            it3.decl,
                            "SliceMut",
                        );
                    }
                    if !hop {
                        break;
                    }
                    dst.insert_str(mk, "(*");
                    dst.push_str(")");
                    rm2 = nm2;
                    rt2 = nt2;
                    g2 += 1;
                }
                self.mg.need_ty(b.module, pj.ty);
                if self.mg.is_zst(rm2, rt2) && !self.mg.is_zst(b.module, pj.ty) {
                    dst.truncate(mk);
                    dst.push_str("((");
                    ok = self.ty_c(b.module, pj.ty, "*", dst);
                    dst.push_str(")");
                    ok = ok && self.zst_sentinel_ref(rm2, rt2, dst);
                    dst.push_str(")[");
                    if pj.kind == ir::PJ_INDEX_CONST {
                        dst.push_u64(pj.data);
                    } else {
                        ok = ok && self.emit_operand(b, pj.data, dst);
                    }
                    dst.push_str("]");
                    pre = pj.ty;
                    continue;
                }
                let a2 = self.p().module_ast_const(rm2);
                let mut wrapped = a2.type_at(rt2).kind == TypeKind::TYPE_POINTER;
                if a2.type_at(rt2).kind == TypeKind::TYPE_INSTANCE {
                    let it2 = *a2.instance(a2.type_at(rt2).as_data.inst);
                    let arr_st = self.is_prelude(it2.module, it2.decl, "Array");
                    dst.push_str(mbe::if_s(arr_st, ".data", ".ptr"));
                    wrapped = !arr_st;
                } else if self.is_str_ty(rm2, rt2) {
                    dst.push_str(".ptr");
                } else if a2.type_at(rt2).kind == TypeKind::TYPE_SIMD {
                    let mut pre = String::from_str("((");
                    ok = self.ty_c(b.module, pj.ty, "*", &mut pre);
                    pre.push_str(")&");
                    dst.insert_str(mk, &pre);
                    dst.push_str(")");
                }
                dst.push_str("[");
                if pj.kind == ir::PJ_INDEX_CONST {
                    dst.push_u64(pj.data);
                } else {
                    ok = self.emit_operand(b, pj.data, dst);
                }
                dst.push_str("]");
                if wrapped && self.mg.ptr_wraps(b.module, pj.ty) {
                    dst.push_str(".e");
                }
            } else {
                ok = self.fail("projection");
            }
            pre = pj.ty;
        }
        return ok;
    }

    pub(module) fn emit_operand(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, dst: &mut String) bool {
        if self.sx_nest == RENDER_NEST_MAX {
            return self.fail("nesting");
        }
        self.sx_nest += 1;
        let ok = self.emit_operand_i(b, opid, dst);
        self.sx_nest -= 1;
        return ok;
    }

    fn emit_operand_i(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, dst: &mut String) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            let pl = b.place(op.data);
            if pl.proj_len == 0 && *self.sx_inline.at(pl.base as usize) != ir::IR_NONE {
                return self.emit_rvalue(b, *self.sx_inline.at(pl.base as usize), dst);
            }
            if pl.proj_len == 0 && *self.sx_call_fwd.at(pl.base as usize) {
                self.fwd_spelled += 1;
                self.call_str_spell(pl.base, dst);
                return true;
            }
            return self.emit_place(b, op.data, dst);
        }
        if op.kind != ir::OP_CONST {
            return self.fail("operand");
        }
        return self.emit_const(b, op.data, dst);
    }

    pub(module) fn emit_op_d(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, deref: bool, dst: &mut String) bool {
        if deref {
            dst.push_str("(*");
            let ok = self.emit_operand(b, opid, dst);
            dst.push_str(")");
            return ok;
        }
        return self.emit_operand(b, opid, dst);
    }

    fn total_key_fn(self: &Self, rv: &ir::Rvalue, rm: ModuleId, rt: TypeId) str<'static> {
        if !ir::generic_cmp(rv) {
            return "";
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return "";
        }
        let bt = y.builtin();
        return if bt == BuiltinType::BT_F32 {
            "__sc_tkey_f32"
        } else if bt == BuiltinType::BT_F64 {
            "__sc_tkey_f64"
        } else {
            ""
        };
    }

    const fn cmp_side_ty(self: &Self, bt: BuiltinType, s: &mut CmpSide) bool {
        let uns = bt_is_unsigned(bt) || bt == BuiltinType::BT_CHAR;
        if !uns && !int_signed(bt) {
            return false;
        }
        let w = if bt == BuiltinType::BT_CHAR {
            8
        } else {
            self.int_bits(bt)
        };
        s.uns = uns;
        s.konst = false;
        if uns {
            s.lo = 0;
            s.hi = if w == 64 {
                0 - 1
            } else {
                (1i64 << w) - 1
            };
        } else if w == 64 {
            s.hi = 0x7FFFFFFFFFFFFFFF;
            s.lo = 0 - s.hi - 1;
        } else {
            s.lo = 0 - (1i64 << w - 1);
            s.hi = (1i64 << w - 1) - 1;
        }
        s.c_uns = uns && w >= 32;
        s.c_w = if w < 32 {
            32u32
        } else {
            w as u32
        };
        return true;
    }

    fn cmp_side(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, s: &mut CmpSide) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            let c = b.constant(op.data);
            if c.kind != ir::CK_INT || c.ty != TYPE_NONE && self.rty_y(b, c.ty).kind != TypeKind::TYPE_BUILTIN {
                return false;
            }
            let bt = self.int_builtin(b, c.ty);
            let uns = bt_is_unsigned(bt) || bt == BuiltinType::BT_CHAR;
            if bt != BuiltinType::BT_VOID && !uns && !int_signed(bt) {
                return false;
            }
            let mut v: i64 = 0;
            if !c.int_value(self.const_src(b, &c), &mut v) {
                return false;
            }
            let sfx = self.int_suffix(bt);
            s.konst = true;
            s.lo = v;
            s.hi = v;
            s.uns = uns;
            s.c_uns = sfx != "LL";
            s.c_w = pick(sfx == "U" || bt == BuiltinType::BT_CHAR && v > 127, 32u32, 64u32);
            return true;
        }
        let pl = b.place(op.data);
        if pl.proj_len == 0 && !*self.sx_call_fwd.at(pl.base as usize) {
            let ri = *self.sx_inline.at(pl.base as usize);
            if ri != ir::IR_NONE {
                let rv = b.rvalue(ri);
                if rv.kind == ir::RV_USE {
                    return self.cmp_side(b, rv.a, s);
                }
                if rv.kind == ir::RV_UNARY && (rv.b as u8) as tt::TokenType == tt::TokenType::Tilde {
                    let ub = self.int_builtin(b, b.operand(rv.a).ty);
                    let spelled = int_signed(ub) || bt_is_unsigned(ub) && self.int_bits(ub) >= 32;
                    if spelled && self.cmp_side(b, rv.a, s) && s.konst {
                        s.lo = if s.uns && self.int_bits(ub) == 32 {
                            ~s.lo & 0xFFFFFFFFi64
                        } else {
                            ~s.lo
                        };
                        s.hi = s.lo;
                        return true;
                    }
                }
                if rv.kind == ir::RV_LEN {
                    let n = self.arr_n(b, b.place(rv.a).ty);
                    if n >= 0 {
                        s.set_dec(n, true);
                        return true;
                    }
                }
                if rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC {
                    let tb = self.int_builtin(b, rv.target);
                    if !self.cmp_side_ty(tb, s) {
                        return false;
                    }
                    let mut src = *s;
                    if !self.cmp_side(b, rv.a, &mut src) {
                        return true;
                    }
                    if src.konst {
                        let w = if tb == BuiltinType::BT_CHAR {
                            8
                        } else {
                            self.int_bits(tb)
                        };
                        s.set_val(wrap_to(src.lo, w, s.uns));
                    } else if exact_cmp(s.lo, s.uns, src.lo, src.uns) <= 0 && exact_cmp(src.hi, src.uns, s.hi, s.uns) <= 0 {
                        s.lo = src.lo;
                        s.hi = src.hi;
                        s.uns = src.uns;
                    }
                    return true;
                }
                if rv.kind == ir::RV_BINARY {
                    let mut ab = BuiltinType::BT_VOID;
                    let mut l = *s;
                    let mut r = *s;
                    if self.arith_fn(b, &rv, &mut ab).len() == 0 && self.cmp_side(b, rv.a, &mut l) && l.konst && self.cmp_side(
                        b,
                        rv.b,
                        &mut r,
                    ) && r.konst && c_const_op(rv.c as tt::TokenType, &l, &r, s) {
                        return true;
                    }
                }
            } else if b.local(pl.base).storage == ir::LS_STATIC_REF {
                let item = b.local(pl.base).item;
                let mut v: i64 = 0;
                let mut vbt = BuiltinType::BT_COUNT;
                if self.mg.fold_param(item.module, item.node, &mut v, &mut vbt) {
                    s.set_dec(v, bt_is_unsigned(vbt));
                    return true;
                }
            }
        }
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let _ = self.bin_op_ty(b, opid, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        return y.kind == TypeKind::TYPE_BUILTIN && self.cmp_side_ty(y.builtin(), s);
    }

    pub(module) fn cmp_fold(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, x: &mut ir::OperandId) i32 {
        let mut t = rv.c as tt::TokenType;
        if t != tt::TokenType::LessThan && t != tt::TokenType::LessThanEqual && t != tt::TokenType::GreaterThan && t != tt::TokenType::GreaterThanEqual && t != tt::TokenType::EqualEqual && t != tt::TokenType::BangEqual {
            return -1;
        }
        let mut xs = CmpSide { lo: 0, hi: 0, uns: false, c_uns: false, c_w: 0, konst: false };
        let mut cs = xs;
        if !self.cmp_side(b, rv.a, &mut xs) || !self.cmp_side(b, rv.b, &mut cs) {
            return -1;
        }
        *x = rv.a;
        if !xs.konst && !cs.konst {
            let ra = self.read_root(b, rv.a);
            if ra == ir::IR_NONE || ra != self.read_root(b, rv.b) {
                return -1;
            }
            return fold_result(
                t == tt::TokenType::LessThanEqual || t == tt::TokenType::GreaterThanEqual || t == tt::TokenType::EqualEqual,
                true,
            );
        }
        if xs.konst == cs.konst {
            return -1;
        }
        if xs.konst {
            let tmp = xs;
            xs = cs;
            cs = tmp;
            *x = rv.b;
            t = (switch t {
                LessThan => tt::TokenType::GreaterThan,
                LessThanEqual => tt::TokenType::GreaterThanEqual,
                GreaterThan => tt::TokenType::LessThan,
                GreaterThanEqual => tt::TokenType::LessThanEqual,
                _ => t,
            });
        }
        let common_uns = if xs.c_uns == cs.c_uns {
            xs.c_uns
        } else if xs.c_uns {
            xs.c_w >= cs.c_w
        } else {
            cs.c_w >= xs.c_w
        };
        if common_uns && (!xs.uns && xs.lo < 0 || !cs.uns && cs.lo < 0) {
            return -1;
        }
        let lo = exact_cmp(xs.lo, xs.uns, cs.lo, cs.uns);
        let hi = exact_cmp(xs.hi, xs.uns, cs.lo, cs.uns);
        return switch t {
            LessThan => fold_result(hi < 0, lo >= 0),
            LessThanEqual => fold_result(hi <= 0, lo > 0),
            GreaterThan => fold_result(lo > 0, hi <= 0),
            GreaterThanEqual => fold_result(lo >= 0, hi < 0),
            EqualEqual => fold_result(lo == 0 && hi == 0, lo > 0 || hi < 0),
            _ => fold_result(lo > 0 || hi < 0, lo == 0 && hi == 0),
        };
    }

    const fn read_root(self: &Self, b: &ir::CoreBody, opid: ir::OperandId) u32 {
        let mut o = opid;
        for _ in 0..b.locals_len() + 1 {
            let op = b.operand(o);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                return ir::IR_NONE;
            }
            let pl = b.place(op.data);
            if pl.proj_len != 0 {
                return ir::IR_NONE;
            }
            let ri = *self.sx_inline.at(pl.base as usize);
            if ri == ir::IR_NONE || *self.sx_call_fwd.at(pl.base as usize) || b.rvalue(ri).kind != ir::RV_USE {
                return pl.base;
            }
            o = b.rvalue(ri).a;
        }
        return ir::IR_NONE;
    }

    pub(module) fn emit_cmp_const(self: &mut Self, b: &ir::CoreBody, x: ir::OperandId, r: bool, dst: &mut String) bool {
        dst.push_str("((void)(");
        let ok = self.emit_operand(b, x, dst);
        dst.push_str(mbe::if_s(r, "), true)", "), false)"));
        return ok;
    }

    fn emit_const(self: &mut Self, b: &ir::CoreBody, cid: u32, dst: &mut String) bool {
        let c = b.constant(cid);
        if c.kind == ir::CK_UNDEF {
            if c.ty != TYPE_NONE {
                let kz = self.rty_y(b, c.ty).kind;
                if kz == TypeKind::TYPE_ARRAY {
                    if self.erased(b, c.ty) {
                        return self.fail("zst-zero");
                    }
                    dst.push_str("{0}");
                    return true;
                }
                if kz == TypeKind::TYPE_STRUCT || kz == TypeKind::TYPE_INSTANCE {
                    if self.erased(b, c.ty) {
                        return self.fail("zst-zero");
                    }
                    dst.push_str("(");
                    let okz = self.ty_c(b.module, c.ty, "", dst);
                    dst.push_str("){0}");
                    return okz;
                }
            }
            dst.push_str("0");
            return true;
        }
        if c.kind == ir::CK_INT || c.kind == ir::CK_BOOL {
            if c.kind == ir::CK_INT && c.ty != TYPE_NONE {
                let kz = self.rty_y(b, c.ty).kind;
                if kz == TypeKind::TYPE_STRUCT || kz == TypeKind::TYPE_INSTANCE {
                    if self.erased(b, c.ty) {
                        return self.fail("zst-zero");
                    }
                    dst.push_str("(");
                    let okz = self.ty_c(b.module, c.ty, "", dst);
                    dst.push_str("){");
                    dst.push_str("0");
                    dst.push_str("}");
                    return okz;
                }
            }
            return self.emit_int(b, &c, dst);
        }
        if c.kind == ir::CK_FLOAT {
            let srcf = self.const_src(b, &c);
            push_c_float_lit(srcf.slice(c.raw.start as usize, c.raw.end as usize), self.is_f32(b, c.ty), dst);
            return true;
        }
        if c.kind == ir::CK_FBITS {
            push_c_float_bits(c.val as u64, self.is_f32(b, c.ty), dst);
            return true;
        }
        if c.kind == ir::CK_STR || c.kind == ir::CK_BYTES {
            let mut lit = self.sget();
            let ok = self.emit_str_const(b, cid, &mut lit, dst);
            self.sput(lit);
            return ok;
        }
        if c.kind == ir::CK_ITEM {
            if c.targ_len() != 0 && self.p().module_ast_const(c.item.module).at_const(c.item.node).kind == NodeKind::NODE_CONST {
                return self.assoc_const_ref(b, &c, dst);
            }
            if self.collect_demand {
                self.collect_extern_proto(c.item);
            }
            return self.callee_sym(
                b,
                c.item,
                c.targ_start(),
                c.targ_len(),
                TYPE_NONE,
                TYPE_NONE,
                TYPE_NONE,
                TYPE_NONE,
                dst,
            );
        }
        if c.kind == ir::CK_WIDE {
            let a0 = self.p().module_ast_const(b.module);
            let w = *a0.wide_lits.at(c.val as usize);
            let mut ct = w.ty;
            if c.ty != TYPE_NONE {
                if self.rty_y(b, c.ty).kind == TypeKind::TYPE_INSTANCE {
                    ct = c.ty;
                }
            }
            dst.push_str("((");
            if !self.ty_c(b.module, ct, "", dst) {
                return false;
            }
            dst.push_str("){ .bits = { .limbs = { ");
            let mut last: usize = 0;
            for i in 0..16 {
                if w.limbs[i as usize] != 0 {
                    last = i as usize;
                }
            }
            for i in 0..last + 1 {
                if i != 0 {
                    dst.push_str(", ");
                }
                dst.push_str("0x");
                dst.push_hex(w.limbs[i], false);
                dst.push_str("ULL");
            }
            dst.push_str(" } } })");
            return true;
        }
        return self.fail("constant");
    }

    fn emit_str_const(self: &mut Self, b: &ir::CoreBody, cid: u32, lit: &mut String, dst: &mut String) bool {
        let c = b.constant(cid);
        let mut bytes = self.sget();
        if c.kind == ir::CK_BYTES {
            for k in 0..c.val & 0xFFFFFFFF {
                bytes.push_byte(b.bytes[((c.val >> 32) + k) as usize]);
            }
        } else {
            let src = self.const_src(b, &c);
            let mut tmp = self.sget();
            str_const_bytes(src.slice(c.raw.start as usize, c.raw.end as usize), c.val, &mut tmp, &mut bytes);
            self.sput(tmp);
        }
        let mut ok = true;
        if bytes.len() > STR_LIT_MAX {
            ok = self.long_lit(cid, &bytes, lit);
        } else {
            lit.push_str("\"");
            push_c_escaped(&bytes, lit);
            lit.push_str("\"");
        }
        self.sput(bytes);
        if !ok {
            return false;
        }
        if c.ty != TYPE_NONE {
            let mut rm_s = b.module;
            let mut rt_s = c.ty;
            self.rty(b, c.ty, &mut rm_s, &mut rt_s);
            if self.p().module_ast_const(rm_s).type_at(rt_s).kind == TypeKind::TYPE_POINTER {
                dst.push_str("(");
                if !self.ty_c(b.module, c.ty, "", dst) {
                    return false;
                }
                dst.push_str(")");
                dst.push_string(lit);
                return true;
            }
        }
        let is_slice = c.ty != TYPE_NONE && self.p().module_ast_const(b.module).type_at(c.ty).kind == TypeKind::TYPE_INSTANCE;
        dst.push_str("(");
        if c.ty == TYPE_NONE {
            self.mg.need_name(fnv("str"), true);
            dst.push_str("str");
        } else if !self.ty_c(b.module, c.ty, "", dst) {
            return false;
        }
        if is_slice {
            dst.push_str("){ .ptr = (const uint8_t *)");
            dst.push_string(lit);
            dst.push_str(", .len = sizeof(");
            dst.push_string(lit);
            dst.push_str(") - 1 }");
        } else {
            dst.push_str(")");
            push_c_str_view(lit.as_str(), dst);
        }
        return true;
    }

    fn long_lit(self: &mut Self, cid: u32, bytes: str, dst: &mut String) bool {
        if !self.lit_on {
            return self.fail("long-string");
        }
        dst.push_str("__sc_lit");
        dst.push_u64(cid);
        for i in 0..self.lit_ids.len() {
            if self.lit_ids[i] == cid {
                return true;
            }
        }
        self.lit_ids.push(cid);
        self.lit_decls.push_str("  static const uint8_t __sc_lit");
        self.lit_decls.push_u64(cid);
        self.lit_decls.push_str("[] = {");
        push_c_byte_list(bytes, &mut self.lit_decls);
        self.lit_decls.push_str("  };\n");
        return true;
    }

    fn emit_int(self: &mut Self, b: &ir::CoreBody, c: &ir::Constant, dst: &mut String) bool {
        let sp = c.raw;
        let mut spelled = false;
        if c.kind == ir::CK_INT {
            let s0 = self.const_src(b, c);
            if sp.end > sp.start && sp.end as usize <= s0.len() {
                let txt = s0.slice(sp.start as usize, sp.end as usize);
                let b0 = txt.byte_at(0);
                if b0 >= 48 && b0 <= 57 {
                    push_c_number(txt, dst);
                    spelled = true;
                }
            }
        }
        if spelled {
            dst.push_str(self.int_suffix(self.int_builtin(b, c.ty)));
            return true;
        }
        if c.kind == ir::CK_BOOL {
            if c.val != 0 {
                dst.push_str("true");
            } else {
                dst.push_str("false");
            }
            return true;
        }
        let bt = self.int_builtin(b, c.ty);
        if bt == BuiltinType::BT_CHAR && c.val > 127 {
            dst.push_str("(char)");
        }
        if c.val as u64 == 0x8000000000000000u64 && !bt_is_unsigned(bt) {
            dst.push_str("(-9223372036854775807LL - 1)");
            return true;
        }
        if c.val < 0 && bt_is_unsigned(bt) && self.int_suffix(bt) == "ULL" {
            dst.push_u64(c.val as u64);
        } else {
            dst.push_i64(c.val);
        }
        dst.push_str(self.int_suffix(bt));
        return true;
    }

    fn emit_int_arg(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, bt: BuiltinType, dst: &mut String) bool {
        let op = b.operand(opid);
        if op.kind != ir::OP_CONST || bt != BuiltinType::BT_I8 && bt != BuiltinType::BT_I16 && bt != BuiltinType::BT_I32 {
            return false;
        }
        let c = b.constant(op.data);
        if c.kind != ir::CK_INT {
            return false;
        }
        if c.val == -2147483648 {
            dst.push_str("(-2147483647 - 1)");
        } else {
            dst.push_i64(c.val);
        }
        return true;
    }

    fn emit_vararg(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, dst: &mut String) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            let c = b.constant(op.data);
            let bt = self.int_builtin(b, c.ty);
            if c.kind == ir::CK_INT && bt != BuiltinType::BT_VOID && bt != BuiltinType::BT_U32 {
                dst.push_str("(");
                if !self.ty_c(b.module, c.ty, "", dst) {
                    return false;
                }
                dst.push_str(")");
            }
        }
        return self.emit_operand(b, opid, dst);
    }

    fn f32_lit_sfx(self: &Self, b: &ir::CoreBody, opid: ir::OperandId, pm: ModuleId, pt: TypeId, dst: &mut String) {
        let op = b.operand(opid);
        if op.kind != ir::OP_CONST || pt == TYPE_NONE {
            return;
        }
        let c = b.constant(op.data);
        if c.kind != ir::CK_FLOAT || self.is_f32(b, c.ty) {
            return;
        }
        let py = *self.p().module_ast_const(pm).type_at(pt);
        if py.kind != TypeKind::TYPE_BUILTIN || py.builtin() != BuiltinType::BT_F32 {
            return;
        }
        let txt = self.const_src(b, &c).slice(c.raw.start as usize, c.raw.end as usize);
        let n = txt.len();
        if n > 3 && (txt.slice(n - 3, n) == "f32" || txt.slice(n - 3, n) == "f64") {
            return;
        }
        if !float_marked(txt) {
            dst.push_str(".0");
        }
        dst.push_str("f");
    }

    fn emit_intrinsic_call(self: &mut Self, b: &ir::CoreBody, callee: str, a: u32, n: u32, dst: &mut String) bool {
        dst.push_str(callee);
        for i in 0..n {
            if i != 0 {
                dst.push_str(", ");
            }
            if !self.emit_operand(b, b.oper_arg((a + i) as usize), dst) {
                return false;
            }
        }
        dst.push_str(")");
        return true;
    }

    fn emit_ref_args(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, aref: bool, bref: bool, dst: &mut String) bool {
        dst.push_str(
            if aref {
                "("
            } else {
                "(&"
            },
        );
        let mut ok = self.emit_operand(b, rv.a, dst);
        dst.push_str(
            if bref {
                ", "
            } else {
                ", &"
            },
        );
        if ok {
            ok = self.emit_operand(b, rv.b, dst);
        }
        dst.push_str(")");
        return ok;
    }

    fn volatile_lvalue(self: &mut Self, b: &ir::CoreBody, p: ir::OperandId, t: TypeId, ro: bool, dst: &mut String) bool {
        dst.push_str("(*(");
        let ok = self.ty_c(b.module, t, mbe::if_s(ro, "const volatile *", "volatile *"), dst);
        dst.push_str(")(");
        let okp = self.emit_operand(b, p, dst);
        dst.push_str("))");
        return ok && okp;
    }

    pub(module) fn emit_volatile_store(self: &mut Self, o: &mut String, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let v = b.oper_arg((rv.a + 1) as usize);
        let vt = self.operand_ty(b, v);
        if self.erased(b, vt) {
            return true;
        }
        o.push_str("  ");
        let mut ok = self.volatile_lvalue(b, b.oper_arg(rv.a as usize), vt, false, o);
        o.push_str(" = ");
        ok = ok && self.emit_operand(b, v, o);
        o.push_str(";\n");
        return ok;
    }

    fn arr_slice_wrap(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, want: TypeId, dst: &mut String) bool {
        let op_p = b.operand(opid);
        if op_p.kind != ir::OP_COPY && op_p.kind != ir::OP_MOVE {
            return false;
        }
        let n = self.arr_n(b, op_p.ty);
        let alen = if n >= 0 {
            n
        } else {
            self.place_c_arr_len(b, op_p.data)
        };
        if alen < 0 {
            return false;
        }
        let mut rm = b.module;
        let mut rt = want;
        self.rty(b, want, &mut rm, &mut rt);
        let yw = *self.p().module_ast_const(rm).type_at(rt);
        if yw.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *self.p().module_ast_const(rm).instance(yw.as_data.inst);
        if !self.is_prelude(it.module, it.decl, "Slice") && !self.is_prelude(it.module, it.decl, "SliceMut") {
            return false;
        }
        let mk = dst.len();
        dst.push_str("(");
        if !self.mg.ctype(rm, rt, "", dst) {
            dst.truncate(mk);
            return false;
        }
        dst.push_str("){ .ptr = ");
        let mut ok = true;
        if alen == 0 || self.mg.is_zst(rm, it.args[0]) {
            let mut am = b.module;
            let mut at = op_p.ty;
            self.rty(b, op_p.ty, &mut am, &mut at);
            ok = self.zst_sentinel_ref(am, at, dst);
        } else if self.mg.ptr_wraps(rm, it.args[0]) {
            dst.push_str("(void *)");
            ok = self.emit_operand(b, opid, dst);
        } else {
            ok = self.emit_operand(b, opid, dst);
        }
        dst.push_str(", .len = ");
        dst.push_i64(alen);
        dst.push_str(" }");
        return ok;
    }

    // Emit the C11 rvalue expression for `rid` in `CoreBody` `b` into `dst`.
    // Dispatches all `RV_*` kinds: operand uses (including array-to-slice wraps), ref/addr, casts,
    // checked/wrapping unary and binary ops, aggregates, slices/lengths, enum discriminants,
    // compiler intrinsics (`sizeof`/`alignof`/atomics/math/bits/reflect), closures, and `dyn` coercions.
    pub(module) fn emit_rvalue(self: &mut Self, b: &ir::CoreBody, rid: ir::RvalueId, dst: &mut String) bool {
        let rv = b.rvalue(rid);
        // Simple uses, vector arithmetic, address-of/references, and scalar/pointer casts.
        if rv.kind == ir::RV_USE {
            if rv.target != TYPE_NONE && self.arr_slice_wrap(b, rv.a, rv.target, dst) {
                return true;
            }
            if rv.b == 1 && self.rty_y(b, b.operand(rv.a).ty).kind == TypeKind::TYPE_INSTANCE {
                let mut sv = self.sget();
                let mut ok = self.emit_operand(b, rv.a, &mut sv);
                dst.push_str("(");
                ok = ok && self.ty_c(b.module, rv.target, "", dst);
                dst.format_into("){{ .ptr = ({}).ptr, .len = ({}).len }}", sv.as_str(), sv.as_str());
                self.sput(sv);
                return ok;
            }
            return self.emit_operand(b, rv.a, dst);
        }
        if (rv.kind == ir::RV_BINARY || rv.kind == ir::RV_UNARY) && self.rty_y(b, rv.target).kind == TypeKind::TYPE_MASK {
            let mut n: i64 = 0;
            let mut bt = BuiltinType::BT_VOID;
            let _ = self.vec_ty(b, rv.target, &mut n, &mut bt);
            dst.push_str("(");
            let mut ok = self.ty_c(b.module, rv.target, "", dst);
            if rv.kind == ir::RV_UNARY {
                dst.push_str(")(~(uint64_t)");
                ok = ok && self.emit_operand(b, rv.a, dst);
                dst.format_into(" & {}u)", ~0u64 >> (64 - n) as u64);
                return ok;
            }
            dst.push_str(")((uint64_t)");
            ok = ok && self.emit_operand(b, rv.a, dst);
            dst.format_into(" {} (uint64_t)", CEmit::c_binop(rv.c as tt::TokenType));
            ok = ok && self.emit_operand(b, rv.b, dst);
            dst.push_str(")");
            return ok;
        }
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
            {
                let pty9 = b.place(rv.a).ty;
                let rpl9 = b.place(rv.a);
                let cancels9 = rpl9.proj_len != 0 && b.proj(rpl9.proj_start + rpl9.proj_len - 1).kind == ir::PJ_DEREF;
                if !cancels9 && pty9 != TYPE_NONE && self.erased(b, pty9) {
                    let mut rm9 = b.module;
                    let mut rt9 = pty9;
                    self.rty(b, pty9, &mut rm9, &mut rt9);
                    let y9 = *self.p().module_ast_const(rm9).type_at(rt9);
                    let void9 = y9.kind == TypeKind::TYPE_BUILTIN && y9.builtin() == BuiltinType::BT_VOID;
                    let lastj = rpl9.proj_start as usize + rpl9.proj_len as usize;
                    if !void9 && rpl9.proj_len != 0 && b.proj((lastj - 1) as u32).kind == ir::PJ_FIELD {
                        let ownt = if rpl9.proj_len > 1 {
                            b.proj((lastj - 2) as u32).ty
                        } else {
                            b.local(rpl9.base).ty
                        };
                        let mut om = b.module;
                        let mut ot = ownt;
                        self.rty(b, ownt, &mut om, &mut ot);
                        let oa = self.p().module_ast_const(om);
                        let oy = *oa.type_at(ot);
                        let mut ostruct = oy.kind == TypeKind::TYPE_STRUCT;
                        if oy.kind == TypeKind::TYPE_INSTANCE {
                            let oi = *oa.instance(oy.as_data.inst);
                            ostruct = self.p().module_ast_const(oi.module).at_const(oi.decl).kind == NodeKind::NODE_STRUCT;
                        }
                        if ostruct && !self.erased(b, ownt) {
                            let mut gt = ot;
                            if !oa.type_concrete(ot) && !self.mg.ground(om, ot, om, &mut gt) {
                                return self.fail("zst-field-offset");
                            }
                            let off = self.mg.lay.field_offset(om, gt, b.proj((lastj - 1) as u32).sub);
                            if off < 0 {
                                return self.fail("zst-field-offset");
                            }
                            dst.push_str("((void *)((char *)&");
                            let ok = self.emit_place_lim(b, rv.a, rpl9.proj_len - 1, dst);
                            dst.format_into(" + {}))", off);
                            return ok;
                        }
                    }
                    return self.zst_sentinel_ref(rm9, rt9, dst);
                }
            }
            let rpl = b.place(rv.a);
            let cancels = rpl.proj_len != 0 && b.proj(rpl.proj_start + rpl.proj_len - 1).kind == ir::PJ_DEREF;
            let wrap = !cancels && self.mg.ptr_wraps(b.module, rpl.ty);
            if self.ref_cast_needed(b, rv.target, rv.a) {
                dst.push_str("(");
                if !self.ty_c(b.module, rv.target, "", dst) {
                    return false;
                }
                dst.push_str(")");
            }
            if cancels {
                return self.emit_place_lim(b, rv.a, rpl.proj_len - 1, dst);
            }
            let arr_arg = rpl.proj_len == 0 && b.local(rpl.base).storage == ir::LS_ARG && self.rty_y(b, rpl.ty).kind == TypeKind::TYPE_ARRAY;
            dst.push_str(mbe::if_s(wrap, "__sc_wrap(", ""));
            if !arr_arg {
                dst.push_str("&");
            }
            let okw = self.emit_place(b, rv.a, dst);
            if wrap {
                dst.push_str(")");
            }
            return okw;
        }
        if rv.kind == ir::RV_CAST {
            if rv.b == ir::CAST_COERCE_FROM {
                let cvr = b.operand(rv.a).ty;
                let cga = self.p().module_ast_const(rv.item.module);
                let has_own = cga.at_const(rv.item.node).kind == NodeKind::NODE_FUNCTION && cga.ext(rv.item.node).function.generics.len != 0;
                let k = self.c128_of(b, rv.target);
                let mut ok = true;
                if k != 0 {
                    dst.push_str("SC_C128_OUT(");
                    ok = self.ty_c(b.module, rv.target, "", dst);
                    dst.push_str(", ");
                }
                ok = ok && if has_own {
                    self.conv_sym(b, rv.item, cvr, rv.target, dst)
                } else {
                    self.callee_sym(b, rv.item, 0, 0, cvr, rv.target, TYPE_NONE, TYPE_NONE, dst)
                };
                if ok {
                    dst.push_str("(");
                    ok = self.emit_call_arg(b, rv.item, 0, rv.a, dst);
                    dst.push_str(")");
                }
                if k != 0 {
                    dst.push_str(")");
                }
                return ok;
            }
            if rv.b != ir::CAST_NUMERIC && rv.b != ir::CAST_MASK_BITS && rv.b != ir::CAST_UNCHECKED {
                return self.fail("cast");
            }
            if self.same_c_cast(b, &rv) {
                return self.emit_operand(b, rv.a, dst);
            }
            let fb = self.int_builtin(b, b.operand(rv.a).ty);
            let tb = self.int_builtin(b, rv.target);
            if rv.b != ir::CAST_UNCHECKED && (fb == BuiltinType::BT_F32 || fb == BuiltinType::BT_F64) && (int_signed(tb) || bt_is_unsigned(
                tb,
            ) || tb == BuiltinType::BT_CHAR) {
                dst.push_str("__sc_f2i_");
                dst.push_str(bt_name(tb));
                dst.push_str("(");
                let okf = self.emit_operand(b, rv.a, dst);
                dst.push_str(")");
                return okf;
            }
            dst.push_str("(");
            let mut ok = self.ty_c(b.module, rv.target, "", dst);
            dst.push_str(")");
            if ok {
                ok = self.emit_operand(b, rv.a, dst);
            }
            return ok;
        }
        // Unary and binary scalar/pointer/overflow-checked operations.
        if rv.kind == ir::RV_UNARY {
            let t = (rv.b as u8) as tt::TokenType;
            let ub = self.int_builtin(b, b.operand(rv.a).ty);
            let hop = if t == tt::TokenType::Minus && int_signed(ub) {
                "neg"
            } else if t == tt::TokenType::Tilde && (ub == BuiltinType::BT_U8 || ub == BuiltinType::BT_U16) {
                "not"
            } else {
                ""
            };
            if hop.len() != 0 {
                dst.push_str("__sc_");
                dst.push_str(hop);
                dst.push_str("_");
                dst.push_str(bt_name(ub));
                dst.push_str("(");
                let okh = self.emit_operand(b, rv.a, dst);
                dst.push_str(")");
                return okh;
            }
            if t == tt::TokenType::Minus {
                let mut ev = self.sget();
                let okm = self.emit_operand(b, rv.a, &mut ev);
                let paren = ev.len() != 0 && ev.as_str().byte_at(0) == b'-';
                dst.push_str(mbe::if_s(paren, "-(", "-"));
                dst.push_string(&ev);
                if paren {
                    dst.push_str(")");
                }
                self.sput(ev);
                return okm;
            }
            if t == tt::TokenType::Bang {
                dst.push_str("!");
            } else if t == tt::TokenType::Tilde {
                dst.push_str("~");
            } else {
                return self.fail("unary");
            }
            return self.emit_operand(b, rv.a, dst);
        }
        if rv.kind == ir::RV_BINARY {
            let t = rv.c as tt::TokenType;
            let mut rm4 = b.module;
            let mut rt4 = TYPE_NONE;
            let aref = self.bin_op_ty(b, rv.a, &mut rm4, &mut rt4);
            let mut bm4 = b.module;
            let mut bt4 = TYPE_NONE;
            let bref = self.bin_op_ty(b, rv.b, &mut bm4, &mut bt4);
            if (t == tt::TokenType::Plus || t == tt::TokenType::Minus) && rt4 != TYPE_NONE {
                let ya4 = *self.p().module_ast_const(rm4).type_at(rt4);
                if ya4.kind == TypeKind::TYPE_POINTER {
                    let mut em4 = rm4;
                    let mut et4 = ya4.as_data.elem;
                    if !self.mg.resolve(rm4, ya4.as_data.elem, &mut em4, &mut et4) {
                        em4 = rm4;
                        et4 = ya4.as_data.elem;
                    }
                    self.mg.need_ty(em4, et4);
                    if self.mg.is_zst(em4, et4) {
                        let yb4k = if bt4 != TYPE_NONE {
                            self.p().module_ast_const(bm4).type_at(bt4).kind
                        } else {
                            TypeKind::TYPE_ERROR
                        };
                        if t == tt::TokenType::Minus && yb4k == TypeKind::TYPE_POINTER {
                            dst.push_str("(__sc_zst_ptrdiff(), (intptr_t)0)");
                            return true;
                        }
                        dst.push_str("(");
                        let okp = self.emit_op_d(b, rv.a, aref, dst);
                        dst.push_str(")");
                        return okp;
                    }
                }
            }
            if t == tt::TokenType::EqualEqual || t == tt::TokenType::BangEqual {
                if self.is_str_ty(rm4, rt4) {
                    if t == tt::TokenType::BangEqual {
                        dst.push_str("!");
                    }
                    self.mg.need_ty(rm4, rt4);
                    dst.push_str("__sc_str_eq(");
                    let mut ok4 = self.emit_op_d(b, rv.a, aref, dst);
                    dst.push_str(", ");
                    if ok4 {
                        ok4 = self.emit_op_d(b, rv.b, bref, dst);
                    }
                    dst.push_str(")");
                    return ok4;
                }
                if self.op_dispatch_agg(rm4, rt4) {
                    if t == tt::TokenType::BangEqual {
                        dst.push_str("!");
                    }
                    if !self.agg_op_sym(rm4, rt4, "eq", dst) {
                        return self.fail("struct-eq");
                    }
                    return self.emit_ref_args(b, &rv, aref, bref, dst);
                }
            }
            if t == tt::TokenType::LessThan || t == tt::TokenType::LessThanEqual || t == tt::TokenType::GreaterThan || t == tt::TokenType::GreaterThanEqual {
                if self.op_dispatch_agg(rm4, rt4) {
                    dst.push_str("(");
                    if !self.agg_op_sym(rm4, rt4, "cmp", dst) {
                        return self.fail("struct-cmp");
                    }
                    let ok4 = self.emit_ref_args(b, &rv, aref, bref, dst);
                    dst.push_str(" ");
                    dst.push_str(CEmit::c_binop(t));
                    dst.push_str(" 0)");
                    return ok4;
                }
            }
            {
                let mn = t.op_method();
                if mn.len() != 0 {
                    if self.op_dispatch_agg(rm4, rt4) {
                        if !self.agg_op_sym(rm4, rt4, mn, dst) {
                            return self.fail("struct-op");
                        }
                        dst.push_str("(");
                        if !aref {
                            dst.push_str("&");
                        }
                        let mut ok5 = self.emit_operand(b, rv.a, dst);
                        dst.push_str(", ");
                        let bk5 = self.p().module_ast_const(bm4).type_at(bt4).kind;
                        let bagg5 = bk5 == TypeKind::TYPE_STRUCT || bk5 == TypeKind::TYPE_INSTANCE;
                        if bagg5 && !bref {
                            dst.push_str("&");
                        }
                        if ok5 {
                            ok5 = self.emit_op_d(b, rv.b, bref && !bagg5, dst);
                        }
                        dst.push_str(")");
                        return ok5;
                    }
                }
            }
            let mut ab = BuiltinType::BT_VOID;
            let fname = self.arith_fn(b, &rv, &mut ab);
            if fname.len() != 0 {
                let libm = fname.starts_with("fmod");
                dst.push_str(mbe::if_s(libm, "", "__sc_"));
                dst.push_str(fname);
                if !libm {
                    dst.push_str("_");
                    dst.push_str(bt_name(ab));
                }
                dst.push_str("(");
                let mut okf = self.emit_op_d(b, rv.a, aref, dst);
                dst.push_str(", ");
                if okf {
                    okf = self.emit_op_d(b, rv.b, bref, dst);
                }
                dst.push_str(")");
                return okf;
            }
            let tk = self.total_key_fn(&rv, rm4, rt4);
            if tk.len() != 0 {
                dst.push_str("(");
                dst.push_str(tk);
                dst.push_str("(");
                let mut okt = self.emit_op_d(b, rv.a, aref, dst);
                dst.push_str(") ");
                dst.push_str(CEmit::c_binop(t));
                dst.push_str(" ");
                dst.push_str(tk);
                dst.push_str("(");
                if okt {
                    okt = self.emit_op_d(b, rv.b, bref, dst);
                }
                dst.push_str("))");
                return okt;
            }
            let mut x = rv.a;
            let r = self.cmp_fold(b, &rv, &mut x);
            if r >= 0 {
                return self.emit_cmp_const(b, x, r == 1, dst);
            }
            let op = CEmit::c_binop(t);
            if op.len() == 0 {
                return self.fail("binary");
            }
            let pc = self.ptr_order_cast(rm4, rt4, t);
            dst.push_str("(");
            dst.push_str(pc);
            let mut ok = self.emit_op_d(b, rv.a, aref, dst);
            self.f32_lit_sfx(b, rv.a, bm4, bt4, dst);
            if ok {
                dst.push_str(" ");
                dst.push_str(op);
                dst.push_str(" ");
                dst.push_str(pc);
                ok = self.emit_op_d(b, rv.b, bref, dst);
                self.f32_lit_sfx(b, rv.b, rm4, rt4, dst);
            }
            dst.push_str(")");
            return ok;
        }
        // Aggregates, fat-pointer slices, lengths, and enum discriminant reads.
        if rv.kind == ir::RV_AGGREGATE {
            return self.emit_aggregate(b, &rv, dst);
        }
        if rv.kind == ir::RV_SLICE {
            return self.emit_slice(b, &rv, dst);
        }
        if rv.kind == ir::RV_LEN {
            let pl = b.place(rv.a);
            let mut rm = b.module;
            let mut rt = pl.ty;
            self.rty(b, pl.ty, &mut rm, &mut rt);
            let y = *self.p().module_ast_const(rm).type_at(rt);
            if (y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_SIMD) && self.mg.arr_len(rm, &y) >= 0 {
                dst.push_u64(self.mg.arr_len(rm, &y) as u64);
                return true;
            }
            if y.kind == TypeKind::TYPE_INSTANCE {
                let dai = self.p().module_ast_const(rm);
                let it = *dai.instance(y.as_data.inst);
                if self.is_prelude(it.module, it.decl, "Slice") || self.is_prelude(it.module, it.decl, "SliceMut") {
                    dst.push_str("(");
                    let ok = self.emit_place(b, rv.a, dst);
                    dst.push_str(").len");
                    return ok;
                }
                if self.is_prelude(it.module, it.decl, "Array") {
                    let mut pv = self.sget();
                    let ok = self.emit_place(b, rv.a, &mut pv);
                    dst.push_str("(sizeof((");
                    dst.push_string(&pv);
                    dst.push_str(").data) / sizeof((");
                    dst.push_string(&pv);
                    dst.push_str(").data[0]))");
                    self.sput(pv);
                    return ok;
                }
            }
            if self.is_str_ty(rm, rt) {
                dst.push_str("(");
                let ok = self.emit_place(b, rv.a, dst);
                dst.push_str(").len");
                return ok;
            }
            return self.fail("len");
        }
        if rv.kind == ir::RV_DISCRIMINANT {
            let pl = b.place(rv.a);
            let mut rm0 = b.module;
            let mut rt0 = pl.ty;
            self.rty(b, pl.ty, &mut rm0, &mut rt0);
            let derefs = self.peel_refs(&mut rm0, &mut rt0);
            let decl = self.agg_decl_res(rm0, rt0);
            if decl == NODE_NONE {
                return self.fail("discr");
            }
            self.mg.need_ty(rm0, rt0);
            let am = self.agg_module_res(rm0, rt0);
            let payload = self.p().module_ast_const(am).enum_has_payload(decl);
            if payload {
                let mut ndm: ModuleId = 0;
                let mut ndn = NODE_NONE;
                let mut ns = NODE_NONE;
                let mut nn = NODE_NONE;
                let nk = self.mg.niche_ty(rm0, rt0, &mut ndm, &mut ndn, &mut ns, &mut nn);
                if nk.kind != lay::NK_NONE {
                    let mut v = self.sget();
                    for _d in 0..derefs {
                        v.push_str("(*");
                    }
                    let ok = self.emit_place(b, rv.a, &mut v);
                    for _d in 0..derefs {
                        v.push_str(")");
                    }
                    if ok {
                        self.mg.niche_discr(am, decl, ns, nn, nk, &v, false, dst);
                    }
                    self.sput(v);
                    return ok;
                }
            }
            if payload && derefs == 0 && pl.proj_len != 0 && b.proj(pl.proj_start + pl.proj_len - 1).kind == ir::PJ_DEREF {
                let ok = self.emit_place_lim(b, rv.a, pl.proj_len - 1, dst);
                if ok {
                    dst.push_str("->tag");
                }
                return ok;
            }
            let arrow = payload && derefs >= 1;
            let outer = if arrow {
                derefs - 1
            } else {
                derefs
            };
            for _d in 0..outer {
                dst.push_str("(*");
            }
            let ok = self.emit_place(b, rv.a, dst);
            for _d in 0..outer {
                dst.push_str(")");
            }
            if ok && arrow {
                dst.push_str("->tag");
            } else if ok && payload {
                dst.push_str(".tag");
            }
            return ok;
        }
        // Built-in compiler intrinsics (atomics, bit ops, math, reflection, annotations, varargs).
        if rv.kind == ir::RV_INTRINSIC {
            let k = rv.c as u32;
            if k == ir::IN_SIZEOF as u32 || k == ir::IN_ALIGNOF as u32 {
                {
                    let mut rm_z = b.module;
                    let mut rt_z = rv.b;
                    self.rty(b, rv.b, &mut rm_z, &mut rt_z);
                    if self.mg.is_zst(rm_z, rt_z) {
                        if k == ir::IN_SIZEOF as u32 {
                            dst.push_str("0");
                        } else {
                            let loz = self.mg.layout_sub(rm_z, rt_z);
                            dst.push_u64(pick(loz.ok && loz.align > 1, loz.align, 1));
                        }
                        return true;
                    }
                    let yz = *self.p().module_ast_const(rm_z).type_at(rt_z);
                    if yz.kind == TypeKind::TYPE_ARRAY {
                        let nz = self.mg.arr_len(rm_z, &yz);
                        if nz < 0 {
                            return self.fail("array-length");
                        }
                        dst.push_str(mbe::if_s(k == ir::IN_SIZEOF as u32, "sizeof(", "_Alignof("));
                        let okz = self.mg.ctype(rm_z, yz.as_data.elem, "", dst);
                        dst.push_str("[");
                        dst.push_u64(nz as u64);
                        dst.push_str("])");
                        return okz;
                    }
                }
                dst.push_str(mbe::if_s(k == ir::IN_SIZEOF as u32, "sizeof(", "_Alignof("));
                let ok = self.ty_c(b.module, rv.b, "", dst);
                dst.push_str(")");
                return ok;
            }
            if k == ir::IN_TYPE_NAME as u32 {
                if rv.b == TYPE_NONE {
                    return self.fail("type-name");
                }
                let mut rm = b.module;
                let mut rt = rv.b;
                if !self.mg.ground(b.module, rv.b, b.module, &mut rt) {
                    self.rty(b, rv.b, &mut rm, &mut rt);
                }
                let mut nm = self.sget();
                rnd::render_qualified_name(self.p(), self.p().module_ast_const(rm), rt, &mut nm);
                let mut lit = self.sget();
                lit.push_str("\"");
                push_c_escaped(&nm, &mut lit);
                lit.push_str("\"");
                dst.push_str("(");
                let ok = self.ty_c(b.module, rv.target, "", dst);
                dst.push_str(")");
                push_c_str_view(&lit, dst);
                self.sput(lit);
                self.sput(nm);
                return ok;
            }
            if k == ir::IN_TYPE_INFO as u32 {
                if rv.b == TYPE_NONE {
                    return self.fail("type-info");
                }
                let mut rm = b.module;
                let mut rt = rv.b;
                self.rty(b, rv.b, &mut rm, &mut rt);
                return self.ti_need(rm, rt, dst) || self.fail("type-info");
            }
            if k == ir::IN_TYPE_ID as u32 {
                if rv.b == TYPE_NONE {
                    return self.fail("type-id");
                }
                let mut rm = b.module;
                let mut rt = rv.b;
                if !self.mg.ground(b.module, rv.b, b.module, &mut rt) {
                    self.rty(b, rv.b, &mut rm, &mut rt);
                }
                let tid = rnd::canon_type_id(self.p(), rm, rt);
                dst.push_u64(tid);
                dst.push_str("ULL");
                return true;
            }
            if k == ir::IN_SIMD_NATIVE_LANES as u32 {
                if rv.b == TYPE_NONE {
                    return self.fail("simd-native-lanes");
                }
                let mut rm = b.module;
                let mut rt = rv.b;
                self.rty(b, rv.b, &mut rm, &mut rt);
                let ry = *self.p().module_ast_const(rm).type_at(rt);
                let bt = if ry.kind == TypeKind::TYPE_BUILTIN {
                    ry.builtin()
                } else {
                    BuiltinType::BT_U32
                };
                let pb = lay::target_for(self.p().arch).ptr as u32;
                let nl = cf::native_lanes(self.fs, self.p().simd_width, cf::simd_elem_bytes(bt, pb));
                dst.push_u64(nl);
                dst.push_str("ULL");
                return true;
            }
            if k == ir::IN_CUSTOM_ATTR as u32 || k == ir::IN_CUSTOM_ATTRS as u32 || k == ir::IN_ANNOTATED as u32 || k == ir::IN_ANNOTATED_FNS as u32 {
                if rv.b == TYPE_NONE || rv.target == TYPE_NONE {
                    return self.fail("custom-attr");
                }
                let mode: u8 = if k == ir::IN_CUSTOM_ATTR as u32 {
                    0
                } else if k == ir::IN_CUSTOM_ATTRS as u32 {
                    1
                } else if k == ir::IN_ANNOTATED as u32 {
                    2
                } else {
                    3
                };
                return self.ca_need(b.module, rv.item, rv.b, rv.target, mode, dst) || self.fail("custom-attr");
            }
            if k == ir::IN_DANGLING as u32 {
                if rv.b == TYPE_NONE {
                    return self.fail("dangling");
                }
                let mut rm_d = b.module;
                let mut rt_d = rv.b;
                self.rty(b, rv.b, &mut rm_d, &mut rt_d);
                return self.zst_sentinel_ref(rm_d, rt_d, dst);
            }
            if k == ir::IN_ZEROED as u32 {
                if rv.target != TYPE_NONE && self.erased(b, rv.target) {
                    return self.fail("zst-zeroed");
                }
                let boxed = self.mg.holds_box(b.module, rv.target, 0);
                if boxed {
                    dst.push_str("(__sc_panic_str((const uint8_t *)\"");
                    dst.push_str(ZEROED_BOX_MSG);
                    dst.push_str("\", ");
                    dst.push_u64(ZEROED_BOX_MSG.len() as u64);
                    dst.push_str("), ");
                }
                dst.push_str("(");
                let ok = self.ty_c(b.module, rv.target, "", dst);
                dst.push_str("){");
                dst.push_str("0");
                dst.push_str("}");
                if boxed {
                    dst.push_str(")");
                }
                return ok;
            }
            if k == ir::IN_VA_ARG as u32 {
                let mut ts = self.sget();
                if !self.ty_c(b.module, rv.target, "", &mut ts) {
                    self.sput(ts);
                    return self.fail("va-arg");
                }
                let mut rm_a = b.module;
                let mut rt_a = rv.target;
                self.rty(b, rv.target, &mut rm_a, &mut rt_a);
                let y_a = *self.p().module_ast_const(rm_a).type_at(rt_a);
                let mut promoted = "";
                if y_a.kind == TypeKind::TYPE_BUILTIN {
                    let bt = y_a.builtin();
                    if bt == BuiltinType::BT_F32 {
                        promoted = "double";
                    } else if bt == BuiltinType::BT_BOOL || bt == BuiltinType::BT_CHAR || bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_U8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_U16 {
                        promoted = "int";
                    }
                }
                let ck = self.mg.c128_kind(rm_a, rt_a);
                if ck != 0 {
                    promoted = mbe::if_s(ck == 1, "SC_C128_S", "SC_C128_U");
                    dst.push_str("SC_C128_OUT(");
                    dst.push_string(&ts);
                    dst.push_str(", ");
                } else if promoted.len() != 0 {
                    dst.push_str("(");
                    dst.push_string(&ts);
                    dst.push_str(")");
                }
                dst.push_str("va_arg(");
                let ok = self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
                dst.push_str(", ");
                if promoted.len() != 0 {
                    dst.push_str(promoted);
                } else {
                    dst.push_string(&ts);
                }
                dst.push_str(mbe::if_s(ck != 0, "))", ")"));
                self.sput(ts);
                return ok;
            }
            if k == ir::IN_DYN_TID as u32 {
                let mut rm_t = b.module;
                let mut rt_t = rv.target;
                self.rty(b, rv.target, &mut rm_t, &mut rt_t);
                let y_t = *self.p().module_ast_const(rm_t).type_at(rt_t);
                if y_t.kind != TypeKind::TYPE_REFERENCE {
                    return self.fail("dyn-tid");
                }
                let mut spell = self.sget();
                if !self.mg.type_m(rm_t, y_t.as_data.elem, &mut spell) {
                    self.sput(spell);
                    return self.fail("dyn-tid");
                }
                dst.push_str("(strcmp((");
                let ok = self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
                dst.push_str(").vt->tid, \"");
                dst.push_string(&spell);
                dst.push_str("\") == 0)");
                self.sput(spell);
                return ok;
            }
            if k == ir::IN_DYN_DATA as u32 {
                dst.push_str("((");
                if !self.ty_c(b.module, rv.target, "", dst) {
                    return self.fail("dyn-data");
                }
                dst.push_str(")(");
                if !self.emit_operand(b, b.oper_arg(rv.a as usize), dst) {
                    return false;
                }
                dst.push_str(").data)");
                return true;
            }
            if k == ir::IN_BOUNDS as u32 {
                if rv.item.node == ir::CHECK_LANES {
                    self.mg.lane_check_use();
                }
                return self.emit_intrinsic_call(
                    b,
                    mbe::if_s(rv.item.node == ir::CHECK_LANES, "__sc_lane(", "__sc_bounds("),
                    rv.a,
                    2,
                    dst,
                );
            }
            if k == ir::IN_BOUNDS_PROVEN as u32 {
                return self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
            }
            if k == ir::IN_BOUNDS_GROUP as u32 {
                if rv.item.node == ir::CHECK_VEC {
                    self.mg.lane_check_use();
                }
                return self.emit_intrinsic_call(
                    b,
                    mbe::if_s(rv.item.node == ir::CHECK_VEC, "__sc_bounds_vec(", "__sc_bounds_group("),
                    rv.a,
                    3,
                    dst,
                );
            }
            if k == ir::IN_BOUNDS_GROUP_PROVEN as u32 {
                return self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
            }
            if k == ir::IN_GROUP_FITS as u32 {
                return self.emit_intrinsic_call(b, "__sc_fits(", rv.a, 3, dst);
            }
            if k == ir::IN_RANGE_BOUNDS as u32 {
                return self.emit_intrinsic_call(b, "__sc_range(", rv.a, 3, dst);
            }
            if k == ir::IN_RANGE_BOUNDS_PROVEN as u32 {
                return self.emit_operand(b, b.oper_arg((rv.a + 1) as usize), dst);
            }
            if k == ir::IN_RETURN_ADDRESS as u32 {
                dst.push_str(
                    mbe::if_s(
                        self.isa().return_address,
                        "__builtin_extract_return_addr(__builtin_return_address(0))",
                        "((void *)0)",
                    ),
                );
                return true;
            }
            if k == ir::IN_VOLATILE_LOAD as u32 || k == ir::IN_NT_LOAD as u32 {
                return self.volatile_lvalue(b, b.oper_arg(rv.a as usize), rv.target, true, dst);
            }
            if k == ir::IN_DECLASSIFY as u32 {
                return self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
            }
            if k == ir::IN_LIKELY as u32 || k == ir::IN_UNLIKELY as u32 {
                dst.push_str("__builtin_expect(");
                let ok = self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
                dst.push_str(mbe::if_s(k == ir::IN_LIKELY as u32, ", 1)", ", 0)"));
                return ok;
            }
            if k == ir::IN_CHUNK as u32 {
                let eop = b.oper_arg((rv.a + 1) as usize);
                if !self.ticks_on(b) {
                    return self.emit_operand(b, eop, dst);
                }
                let wide = mbe::if_s(int_signed(self.int_builtin(b, rv.target)), "(uint64_t)", "");
                dst.push_str("(");
                let mut ok = self.ty_c(b.module, rv.target, "", dst);
                dst.push_str(")__sc_chunk_end(&__sc_spc, ");
                dst.push_str(wide);
                ok = ok && self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
                dst.push_str(", ");
                dst.push_str(wide);
                ok = ok && self.emit_operand(b, eop, dst);
                dst.push_str(")");
                return ok;
            }
            return self.fail("intrinsic");
        }
        // Closure environment construction and `dyn` fat-pointer unsizing coercions.
        if rv.kind == ir::RV_CLOSURE {
            let none = String::new();
            let mut post = String::new();
            return self.emit_closure_env(b, &rv, &none, dst, &mut post);
        }
        if rv.kind == ir::RV_DYN {
            let oty = b.operand(rv.a).ty;
            let mut om = b.module;
            let mut ot = oty;
            self.rty(b, oty, &mut om, &mut ot);
            let oy = *self.p().module_ast_const(om).type_at(ot);
            let mut dm = b.module;
            let mut dt = rv.target;
            self.rty(b, rv.target, &mut dm, &mut dt);
            let mut tc = self.sget();
            let mut pair = self.sget();
            let mut ok = self.ty_c(b.module, rv.target, "", &mut tc);
            if ok && oy.kind == TypeKind::TYPE_DYN {
                let dty = *self.p().module_ast_const(dm).type_at(dt);
                ok = self.dyn_request(om, ot) && self.dyn_request(dm, dt) && self.mg.dyn_stem(dm, &dty, &mut pair);
                if ok {
                    dst.push_str("((");
                    dst.push_string(&tc);
                    dst.push_str("){ .data = (");
                    ok = self.emit_operand(b, rv.a, dst);
                    dst.push_str(").data, .vt = (");
                    ok = ok && self.emit_operand(b, rv.a, dst);
                    dst.push_str(").vt->__super_");
                    dst.push_string(&pair);
                    dst.push_str(" })");
                }
            } else if ok && (oy.kind == TypeKind::TYPE_REFERENCE || oy.kind == TypeKind::TYPE_POINTER) {
                let mut em = om;
                let mut et = oy.as_data.elem;
                if !self.mg.resolve(om, oy.as_data.elem, &mut em, &mut et) {
                    ok = self.fail("dyn-src");
                }
                if ok && self.p().module_ast_const(em).type_at(et).kind == TypeKind::TYPE_DYN {
                    dst.push_str("(*(");
                    ok = self.emit_operand(b, rv.a, dst);
                    dst.push_str("))");
                    self.sput(tc);
                    self.sput(pair);
                    return ok;
                }
                if ok {
                    ok = self.dyn_pair(dm, dt, em, et, false, 0, TYPE_NONE, &mut pair);
                }
                if ok {
                    let ey = *self.p().module_ast_const(em).type_at(et);
                    let no_env = ey.kind == TypeKind::TYPE_FUNCTION && !ey.fn_sig() && (switch self.p().module_ast_const(
                        ey.module,
                    ).closure_fact_ref(ey.as_data.decl) {
                        Some(cf) => cf.ncaps == 0,
                        None => true,
                    });
                    dst.push_str("((");
                    dst.push_string(&tc);
                    dst.push_str("){ .data = (void *)");
                    if no_env {
                        dst.push_str("0");
                    } else {
                        ok = self.emit_operand(b, rv.a, dst);
                    }
                    dst.push_str(", .vt = &");
                    dst.push_string(&pair);
                    dst.push_str("__vtbl })");
                }
            } else if ok {
                let mut boxed = false;
                if oy.kind == TypeKind::TYPE_INSTANCE {
                    let a9 = self.p().module_ast_const(om);
                    let it9 = *a9.instance(oy.as_data.inst);
                    if self.is_prelude(it9.module, it9.decl, "Box") && it9.n > 0 {
                        let mut em = om;
                        let mut et = it9.args[0];
                        if !self.mg.resolve(om, it9.args[0], &mut em, &mut et) {
                            ok = self.fail("dyn-src");
                        }
                        let mut alm = b.module;
                        let mut alt = rv.b;
                        if alt != TYPE_NONE {
                            self.rty(b, rv.b, &mut alm, &mut alt);
                            if self.mg.is_global(alm, alt) {
                                alt = TYPE_NONE;
                            }
                        }
                        if ok {
                            ok = self.dyn_pair(dm, dt, em, et, true, alm, alt, &mut pair);
                        }
                        boxed = ok;
                        if ok {
                            dst.push_str("((");
                            dst.push_string(&tc);
                            dst.push_str("){ .data = (void *)(");
                            ok = self.emit_operand(b, rv.a, dst);
                            dst.push_str(").ptr, .vt = &");
                            dst.push_string(&pair);
                            dst.push_str("__vtbl })");
                        }
                    }
                }
                if ok && !boxed {
                    ok = self.fail("dyn-owned");
                }
            }
            self.sput(tc);
            self.sput(pair);
            return ok;
        }
        return self.fail("rvalue");
    }

    fn emit_slice(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, dst: &mut String) bool {
        let bpl = b.place(rv.a);
        let mut rm = b.module;
        let mut rt = bpl.ty;
        self.rty(b, bpl.ty, &mut rm, &mut rt);
        let by = *self.p().module_ast_const(rm).type_at(rt);
        let is_arr = by.kind == TypeKind::TYPE_ARRAY;
        if !is_arr && by.kind != TypeKind::TYPE_INSTANCE && !self.is_str_ty(rm, rt) {
            return self.fail("slice-base");
        }
        let mut bv = self.sget();
        let mut sv = self.sget();
        let mut ev = self.sget();
        let mut ok = self.emit_place(b, rv.a, &mut bv);
        if ok && rv.b != ir::IR_NONE {
            ok = self.emit_operand(b, rv.b, &mut sv);
        }
        if ok && rv.item.node != ir::IR_NONE {
            ok = self.emit_operand(b, rv.item.node, &mut ev);
        }
        let mut cast = self.sget();
        if ok {
            ok = self.ty_c(b.module, rv.target, "", &mut cast);
        }
        let mut is_arri = false;
        if !is_arr && by.kind == TypeKind::TYPE_INSTANCE {
            let it_a = *self.p().module_ast_const(rm).instance(by.as_data.inst);
            is_arri = self.is_prelude(it_a.module, it_a.decl, "Array");
        }
        if ok {
            dst.push_str("(");
            dst.push_string(&cast);
            dst.push_str("){ .ptr = ");
            let ty9 = *self.p().module_ast_const(b.module).type_at(rv.target);
            let elem9 = if ty9.kind == TypeKind::TYPE_INSTANCE {
                self.p().module_ast_const(b.module).instance(ty9.as_data.inst).args[0]
            } else {
                TYPE_NONE
            };
            let zst9 = elem9 != TYPE_NONE && self.mg.is_zst(b.module, elem9);
            let wr = (is_arr || is_arri) && elem9 != TYPE_NONE && self.mg.ptr_wraps(b.module, elem9);
            if wr {
                dst.push_str("(void *)(");
            }
            if zst9 && (is_arr || is_arri) {
                ok = self.zst_sentinel_ref(b.module, elem9, dst);
            } else if (is_arr || is_arri) && elem9 != TYPE_NONE && self.mg.is_zst(rm, rt) {
                dst.push_str("((");
                ok = ok && self.ty_c(b.module, elem9, "*", dst);
                dst.push_str(")");
                ok = ok && self.zst_sentinel_ref(rm, rt, dst);
                dst.push_str(")");
            } else {
                dst.push_string(&bv);
                if is_arri {
                    dst.push_str(".data");
                } else if !is_arr {
                    dst.push_str(".ptr");
                }
            }
            if sv.len() != 0 && !zst9 {
                dst.push_str(" + ");
                dst.push_string(&sv);
                if elem9 != TYPE_NONE {
                    self.mg.need_ty(b.module, elem9);
                }
            }
            if wr {
                dst.push_str(")");
            }
            dst.push_str(", .len = ");
            if ev.len() != 0 {
                dst.push_str("(");
                dst.push_string(&ev);
                dst.push_str(")");
            } else if is_arr {
                let nb = self.mg.arr_len(rm, &by);
                ok = ok && nb >= 0;
                dst.push_u64(nb as u64);
            } else if is_arri {
                dst.push_str("sizeof(");
                dst.push_string(&bv);
                dst.push_str(".data) / sizeof(");
                dst.push_string(&bv);
                dst.push_str(".data[0])");
            } else {
                dst.push_string(&bv);
                dst.push_str(".len");
            }
            if sv.len() != 0 {
                dst.push_str(" - ");
                dst.push_string(&sv);
            }
            dst.push_str(" }");
        }
        self.sput(bv);
        self.sput(sv);
        self.sput(ev);
        self.sput(cast);
        return ok;
    }

    pub(module) fn emit_closure_env(
        self: &mut Self,
        b: &ir::CoreBody,
        rv: &ir::Rvalue,
        lhs: &String,
        dst: &mut String,
        post: &mut String,
    ) bool {
        let cm = rv.item.module;
        let cn = rv.item.node;
        let ca = self.p().module_ast_const(cm);
        if rv.b == 0 {
            self.mg.closure_sym(cm, cn, dst);
            return true;
        }
        let cf = *ca.closure_fact_ref(cn).unwrap();
        let caps = ca.caps_slice(&cf);
        if cf.ncaps != rv.b {
            return self.fail("closure-caps");
        }
        dst.push_str("(");
        let st9 = dst.len();
        self.mg.closure_sym(cm, cn, dst);
        dst.push_str("_env){ ");
        self.mg.need_name(fnv(dst.as_str().slice(st9, dst.len() - 3)), true);
        let mut ok = true;
        let mut ne9: u32 = 0;
        for i in 0..rv.b {
            if !ok {
                break;
            }
            let opid9 = b.oper_arg((rv.a + i) as usize);
            let aty9 = b.operand(opid9).ty;
            if aty9 != TYPE_NONE && self.erased(b, aty9) {
                continue;
            }
            let csp = caps[i as usize].name;
            if csp.end <= csp.start {
                ok = self.fail("closure-cap-name");
                break;
            }
            let by_ref = ((cf.mut_caps | cf.ref_caps) >> i as u64 & 1u64) != 0;
            let op = b.operand(opid9);
            if !by_ref && op.kind == ir::OP_CONST && b.constant(op.data).kind == ir::CK_UNDEF {
                continue;
            }
            if !by_ref && lhs.len() != 0 && (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && self.rty_y(b, aty9).kind == TypeKind::TYPE_ARRAY {
                let mut mem = self.sget();
                mem.push_string(lhs);
                mem.push_str(".");
                self.mg.ident(cm, csp, &mut mem);
                ok = self.emit_array_copy(post, b, &mem, op.data);
                self.sput(mem);
                continue;
            }
            if ne9 != 0 {
                dst.push_str(", ");
            }
            ne9 += 1;
            dst.push_str(".");
            self.mg.ident(cm, csp, dst);
            dst.push_str(" = ");
            if by_ref {
                if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                    ok = self.fail("closure-mut-cap");
                    break;
                }
                let pl = b.place(op.data);
                if pl.proj_len == 0 && self.restrict_param(b, pl.base) {
                    dst.push_str("(void *)");
                }
                dst.push_str("&");
                ok = self.emit_place(b, op.data, dst);
            } else {
                ok = self.emit_operand(b, opid9, dst);
            }
        }
        if ne9 == 0 {
            dst.push_str("0");
        }
        dst.push_str(" }");
        return ok;
    }

    fn emit_aggregate(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, dst: &mut String) bool {
        if rv.c == ir::AGG_VARIANT {
            let edecl = self.agg_decl(b, rv.target);
            if edecl == NODE_NONE {
                return self.fail("agg-enum");
            }
            let am = self.agg_module(b, rv.target);
            if !self.p().module_ast_const(am).enum_has_payload(edecl) {
                self.mg.enum_tag(am, edecl, rv.item.node, dst);
                return true;
            }
            let mut nrm = b.module;
            let mut nrt = rv.target;
            self.rty(b, rv.target, &mut nrm, &mut nrt);
            let mut ndm: ModuleId = 0;
            let mut ndn = NODE_NONE;
            let mut ns = NODE_NONE;
            let mut nn = NODE_NONE;
            let nk = self.mg.niche_ty(nrm, nrt, &mut ndm, &mut ndn, &mut ns, &mut nn);
            if nk.kind != lay::NK_NONE {
                dst.push_str("(");
                let mut ok = self.ty_c(b.module, rv.target, "", dst);
                if !ok {
                    return false;
                }
                if rv.item.node != ns {
                    dst.push_str("){ ");
                    if nk.none == 0 {
                        dst.push_str("0");
                    } else {
                        self.mg.niche_path(am, ns, nk, ".", dst);
                        dst.push_str(" = ");
                        mbe::niche_none(nk, dst);
                    }
                    dst.push_str(" }");
                    return true;
                }
                dst.push_str("){ .payload.");
                let ea = self.p().module_ast_const(am);
                self.mg.ident(am, ea.at_const(ea.at_const(ns).as_data.variant.name).as_data.name.text, dst);
                dst.push_str(" = { ");
                ok = self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
                dst.push_str(" } }");
                return ok;
            }
            let mut tag = self.sget();
            self.mg.enum_tag(am, edecl, rv.item.node, &mut tag);
            dst.push_str("(");
            let mut ok = self.ty_c(b.module, rv.target, "", dst);
            if ok {
                dst.push_str("){ .tag = ");
                dst.push_string(&tag);
                let mut vmat9: u32 = 0;
                for i in 0..rv.b {
                    let aty9 = b.operand(b.oper_arg((rv.a + i) as usize)).ty;
                    if !(aty9 != TYPE_NONE && self.erased(b, aty9)) {
                        vmat9 += 1;
                    }
                }
                if vmat9 != 0 {
                    dst.push_str(", .payload.");
                    let ea = self.p().module_ast_const(am);
                    let vd9 = ea.at_const(rv.item.node).as_variant();
                    self.mg.ident(am, ea.at_const(vd9.name).as_data.name.text, dst);
                    dst.push_str(" = ");
                    ok = self.emit_agg_fields(b, rv, am, vd9.payload, pick(vd9.struct_payload, 2u8, 0u8), dst);
                }
                dst.push_str(" }");
            }
            self.sput(tag);
            return ok;
        }
        if rv.c == ir::AGG_STRUCT || rv.c == ir::AGG_TUPLE {
            dst.push_str("(");
            if !self.ty_c(b.module, rv.target, "", dst) {
                return false;
            }
            dst.push_str(")");
            if rv.b == 0 {
                dst.push_str("{0}");
                return true;
            }
            if rv.c == ir::AGG_TUPLE {
                return self.emit_agg_fields(b, rv, 0, NodeList { start: 0, len: 0 }, 0, dst);
            }
            let sdecl = self.agg_decl(b, rv.target);
            if sdecl == NODE_NONE {
                return self.fail("agg-struct");
            }
            let am = self.agg_module(b, rv.target);
            let sa = self.p().module_ast_const(am);
            let ms = sa.ext(sdecl).aggregate.members;
            if ms.len != rv.b {
                return self.fail("agg-arity");
            }
            return self.emit_agg_fields(b, rv, am, ms, 1, dst);
        }
        return self.fail("agg-kind");
    }

    fn emit_agg_fields(
        self: &mut Self,
        b: &ir::CoreBody,
        rv: &ir::Rvalue,
        am: ModuleId,
        ms: NodeList,
        mode: u8,
        dst: &mut String,
    ) bool {
        let sa = if mode != 0 {
            self.p().module_ast_const(am)
        } else {
            null
        };
        dst.push_str("{ ");
        let mut ok = true;
        let mut ne: u32 = 0;
        for i in 0..rv.b {
            if !ok {
                break;
            }
            let opid = b.oper_arg((rv.a + i) as usize);
            if opid == ir::IR_NONE {
                continue;
            }
            let op_i = b.operand(opid);
            let aty = op_i.ty;
            if aty != TYPE_NONE && self.erased(b, aty) {
                continue;
            }
            if op_i.kind == ir::OP_CONST && b.constant(op_i.data).kind == ir::CK_UNDEF {
                continue;
            }
            if ne != 0 {
                dst.push_str(", ");
            }
            ne += 1;
            if mode == 0 {
                dst.push_str("._");
                dst.push_u64(i);
            } else {
                dst.push_str(".");
                let fid = sa.list(ms)[i as usize];
                if mode == 1 {
                    self.mg.field_ident(am, fid, dst);
                } else {
                    self.mg.ident(am, sa.at_const(sa.at_const(fid).as_data.field.name).as_data.name.text, dst);
                }
            }
            dst.push_str(" = ");
            ok = self.emit_operand(b, opid, dst);
        }
        if ne == 0 {
            dst.push_str("0");
        }
        dst.push_str(" }");
        return ok;
    }
}

// Known integer range `[lo, hi]` and signedness summary for one side of a comparison in `cemit`
// range/overflow folding (`konst == true` when compile-time constant with bit width `c_w`).
struct CmpSide {
    pub(package) lo: i64,
    pub(package) hi: i64,
    pub(package) uns: bool,
    pub(package) konst: bool,
    pub(package) c_uns: bool,
    pub(package) c_w: u32,
}

const fn exact_cmp(a: i64, au: bool, b: i64, bu: bool) i32 {
    let an = !au && a < 0;
    let bn = !bu && b < 0;
    if an != bn {
        return if an {
            -1
        } else {
            1
        };
    }
    if a == b {
        return 0;
    }
    let less = if an {
        a < b
    } else {
        a as u64 < b as u64
    };
    return if less {
        -1
    } else {
        1
    };
}

const fn fold_result(yes: bool, no: bool) i32 {
    if yes {
        return 1;
    }
    if no {
        return 0;
    }
    return -1;
}

const fn c_const_op(t: tt::TokenType, l: &CmpSide, r: &CmpSide, s: &mut CmpSide) bool {
    let shift = t == tt::TokenType::LeftShift || t == tt::TokenType::RightShift;
    let uns = if shift || l.c_uns == r.c_uns {
        l.c_uns
    } else if l.c_uns {
        l.c_w >= r.c_w
    } else {
        r.c_w >= l.c_w
    };
    let w = pick(shift || l.c_w >= r.c_w, l.c_w, r.c_w);
    let a = wrap_to(l.lo, w, uns);
    let bv = wrap_to(r.lo, w, uns);
    let mut v: i64 = 0;
    if shift {
        if !r.uns && r.lo < 0 || r.lo as u64 >= w as u64 {
            return false;
        }
        if t == tt::TokenType::RightShift {
            v = if uns {
                (a as u64 >> r.lo as u64) as i64
            } else {
                a >> r.lo
            };
        } else if uns {
            v = (a as u64 << r.lo as u64) as i64;
        } else {
            return false;
        }
    } else if t == tt::TokenType::Ampersand {
        v = a & bv;
    } else if t == tt::TokenType::Pipe {
        v = a | bv;
    } else if t == tt::TokenType::Caret {
        v = a ^ bv;
    } else if t == tt::TokenType::Slash || t == tt::TokenType::Percent {
        if bv == 0 || !uns && bv == 0 - 1 {
            return false;
        }
        if uns {
            v = if t == tt::TokenType::Slash {
                (a as u64 / bv as u64) as i64
            } else {
                (a as u64 % bv as u64) as i64
            };
        } else {
            v = if t == tt::TokenType::Slash {
                a / bv
            } else {
                a % bv
            };
        }
    } else {
        return false;
    }
    s.uns = uns;
    s.c_uns = uns;
    s.c_w = w;
    s.set_val(wrap_to(v, w, uns));
    return true;
}

const fn wrap_to(v: i64, w: i64, uns: bool) i64 {
    if w >= 64 {
        return v;
    }
    let m = (1i64 << w) - 1;
    if uns || (v >> w - 1 & 1) == 0 {
        return v & m;
    }
    return v | ~m;
}

extend CmpSide {
    const fn set_val(self: &mut Self, v: i64) {
        self.konst = true;
        self.lo = v;
        self.hi = v;
    }

    const fn set_dec(self: &mut Self, v: i64, uns: bool) {
        self.konst = true;
        self.lo = v;
        self.hi = v;
        self.uns = uns;
        self.c_uns = uns && v < 0;
        self.c_w = pick(v >= 0 - 2147483648i64 && v <= 2147483647 && !self.c_uns, 32u32, 64u32);
    }
}
