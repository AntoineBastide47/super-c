// Top-level function and closure emission driver (`emit_fn`, `emit_body_core`), ABI splitting,
// CFG layout and goto-chain folding, and structured control-flow/loop emission.
import emit::cemit::core as *;
import emit::cemit::dyn_glue as *;
import emit::cemit::symbols as *;
import emit::cemit::expr as *;
import emit::cemit::simd as *;
import emit::cemit::analysis as *;
import emit::cemit::stmt as *;
import ast::ast as *;
import emit::mangle as mbe;
import emit::cflow as cfl;
import emit::probe as prb;
import ir::core as ir;
import lexer::token_type as tt;
import emit::simd_plan as sp;
import ir::cpu_features as cf;
import target::assembler as asmr;
import target::ctxswitch as ctxs;
import lir::ir as lir_ir;
import build_system::ext as ext;

extend CEmit {
    /// Emit function body `b` under C symbol `name` into `self.out` (and LIR if enabled).
    /// Return false and record `self.err` when `b` uses a construct outside the supported subset.
    pub(package) fn emit_fn(self: &mut Self, b: &ir::CoreBody, name: str) bool {
        self.err = "";
        if self.inst_depth() > INST_DEPTH_MAX {
            self.noret = false;
            self.err = inst_depth_why();
            self.refuse(b);
            return false;
        }
        if !self.spells(b.module) {
            self.disp.clear();
            self.disp_k.clear();
            self.dispatch_prologue(b, name, false, false, "", false);
            let nr = self.noret;
            self.noret = false;
            if self.lir_on(b.module) {
                self.lir_body(b, name, 0, NODE_NONE, nr);
            }
            self.disp.clear();
            self.disp_k.clear();
            self.pr.count(prb::C_BODIES, 1);
            return true;
        }
        let mark = self.out.len();
        let pm = self.pr.start();
        let d0 = self.pr.ns[prb::P_DECL];
        let a0 = self.pr.an[prb::P_DECL];
        let b0 = self.pr.ab[prb::P_DECL];
        let nr = self.noret;
        let ok = self.emit_fn_inner(b, name);
        self.pr.stop_less(prb::P_RENDER, pm, prb::P_DECL, d0, a0, b0);
        self.noret = false;
        if ok && self.lir_on(b.module) {
            self.lir_body(b, name, 0, NODE_NONE, nr);
        }
        if ok && self.ct_only(b) {
            self.lir_body(b, name, 0, NODE_NONE, nr);
            self.declare_only(mark);
        }
        return self.close_body(b, mark, ok);
    }

    fn emit_ret_pack_typedef(self: &mut Self, m: ModuleId, tys: &Vector<TypeId>, name: str, fname: str) bool {
        let mut pk = self.sget();
        if !self.mg.ret_pack(m, tys, &mut pk) {
            self.sput(pk);
            return self.fail("ctype");
        }
        self.aux.push_str("typedef struct ");
        self.aux.push_string(&pk);
        self.hdr_dep(m, &pk);
        self.sput(pk);
        self.close_ret_typedef(m, name, fname);
        self.mret.truncate(0);
        self.mret.push_str(name);
        self.mret.push_str("_ret");
        return true;
    }

    fn close_ret_typedef(self: &mut Self, m: ModuleId, name: str, fname: str) {
        self.aux.push_str(" ");
        self.aux.push_str(name);
        self.aux.push_str("_ret;\n");
        self.aux_mark(0, m);
        self.out.push_str(name);
        self.out.push_str("_ret ");
        self.out.push_str(fname);
        self.out.push_str("(");
    }

    // Emit the C11 function prototype and body for `CoreBody` `b` under symbol `name`.
    // Sets up locals/coalescing/inlining, wraps array returns in value structs, attaches attributes
    // (`static`/`inline`/`cold`/`target`/`section`/`noreturn`), and builds structured `CFlow` layout.
    fn emit_fn_inner(self: &mut Self, b: &ir::CoreBody, name: str) bool {
        self.arr_ret = false;
        self.cur_tail_call = b.owner.node != NODE_NONE && self.p().module_ast_const(b.owner.module).attr_of(
            b.owner.node,
            AttrKind::ATTR_TAIL_CALL,
        ) != null;
        self.cap_on = false;
        let dm = self.pr.start();
        self.setup_locals(b);
        self.pr.stop(prb::P_DECL, dm);
        let mut ok0 = true;
        let mut hmark: usize = 0;
        let mut hdecl: usize = 0;
        let mut hty = TYPE_NONE;
        let split = self.split_abi(b);
        let mut fname = String::new();
        if split {
            fname.push_str(name);
            fname.push_str("__r");
        } else {
            self.decl_name(b, name, &mut fname);
        }
        let mut ret_void = false;
        let hstart = self.out.len();
        if self.fn_attrs.len() != 0 {
            self.out.push_string(&self.fn_attrs);
        }
        let hhead = self.out.len();
        if b.returns > 1 {
            let rmat = self.stored_returns(b);
            if rmat == 0 {
                ret_void = true;
                self.out.push_str("void ");
                self.out.push_str(&fname);
                self.out.push_str("(");
            } else {
                let mut tys = Vector::<TypeId>::new();
                for r in 0..b.returns {
                    tys.push(b.local(r).ty);
                }
                if !self.emit_ret_pack_typedef(b.module, &tys, name, &fname) {
                    return false;
                }
            }
        } else {
            let mut rty = TYPE_NONE;
            if b.returns == 1 {
                rty = b.local(0).ty;
            }
            if rty != TYPE_NONE {
                self.arr_ret = self.arr_n(b, rty) > 0;
            }
            if self.arr_ret {
                let mut tys = Vector::<TypeId>::new();
                tys.push(rty);
                if !self.emit_ret_pack_typedef(b.module, &tys, name, &fname) {
                    return false;
                }
            } else {
                if self.noret {
                    self.out.push_str("_Noreturn ");
                }
                if rty != TYPE_NONE && self.erased(b, rty) {
                    rty = TYPE_NONE;
                }
                ret_void = rty == TYPE_NONE;
                hmark = self.out.len();
                let mut out = replace(&mut self.out, String::new());
                ok0 = self.ret_c(b.module, rty, "", &mut out);
                self.out = out;
                self.out.push_str(" ");
                hdecl = self.out.len();
                self.out.push_str(&fname);
                self.out.push_str("(");
                hty = rty;
            }
        }
        if !ok0 {
            return false;
        }
        let mut arrcp = Vector::<u32>::new();
        let mut views = Vector::<u32>::new();
        let mut np9: u32 = 0;
        let mut pnames = String::new();
        let mut has_arr = false;
        for i in 0..b.args {
            let t = b.local(b.returns + i).ty;
            has_arr = has_arr || !self.erased(b, t) && self.arr_n(b, t) > 0;
        }
        for i in 0..b.args {
            let l = (b.returns + i) as usize;
            if self.erased(b, b.local(l as u32).ty) {
                continue;
            }
            if np9 != 0 {
                self.out.push_str(", ");
                pnames.push_str(", ");
            }
            np9 += 1;
            if split && self.is_view_mut(b, b.local(l as u32).ty) {
                pnames.format_into("__sc_sp{}, __sc_sn{}", l, l);
                views.push(l as u32);
                let mut out = replace(&mut self.out, String::new());
                let ok = self.split_view_param(b, b.local(l as u32).ty, l as u32, !has_arr, &mut out);
                self.out = out;
                if !ok {
                    return false;
                }
                continue;
            }
            let mut nm = self.sget();
            if !has_arr && self.restrict_param(b, l as u32) {
                nm.push_str("restrict ");
            }
            self.lspell(l as u32, &mut nm);
            if self.arr_n(b, b.local(l as u32).ty) > 0 || self.c128_of(b, b.local(l as u32).ty) != 0 {
                nm.clear();
                ap_name(l as u32, &mut nm);
                arrcp.push(l as u32);
            }
            pnames.push_str(nm.as_str().slice(pick(nm.as_str().starts_with("restrict "), 9usize, 0), nm.len()));
            let mut out = replace(&mut self.out, String::new());
            let ok = self.param_c(b.module, b.local(l as u32).ty, &nm, &mut out);
            self.out = out;
            self.sput(nm);
            if !ok {
                return false;
            }
        }
        if np9 == 0 {
            self.out.push_str("void");
        }
        {
            let on9 = self.p().module_ast_const(b.owner.module).at_const(b.owner.node);
            if on9.kind == NodeKind::NODE_FUNCTION && self.p().module_ast_const(b.owner.module).ext(b.owner.node).function.is_variadic() && np9 != 0 {
                self.out.push_str(", ...");
            }
        }
        self.out.push_str(")");
        if hdecl != 0 {
            let mut out = replace(&mut self.out, String::new());
            let okd = self.fn_decl(b.module, hty, hmark, hdecl, &mut out);
            self.out = out;
            if !okd {
                return false;
            }
        }
        if split && !self.split_entry(b, name, &fname, ret_void, hstart, hhead) {
            return false;
        }
        self.out.push_str(" {\n");
        if (self.p().module_ast_const(b.owner.module).unsafe_claims(b.owner.node) & UNSAFE_NAKED) != 0 {
            return self.emit_naked_body(b, &fname, hstart, hhead);
        }
        self.dispatch_prologue(b, name, split, ret_void, &pnames, true);
        for k in 0..views.len() {
            let l = views[k];
            let mut nm3 = self.sget();
            self.lspell(l, &mut nm3);
            self.out.push_str("  ");
            let mut out = replace(&mut self.out, String::new());
            let ok = self.ty_c(b.module, b.local(l).ty, &nm3, &mut out);
            self.out = out;
            self.sput(nm3);
            if !ok {
                return false;
            }
            self.out.push_str(" = { .ptr = __sc_sp");
            self.out.push_u64(l);
            self.out.push_str(", .len = __sc_sn");
            self.out.push_u64(l);
            self.out.push_str(" };\n");
        }
        if !self.arr_param_copies(b, &arrcp) {
            return false;
        }
        return self.emit_body_core(b);
    }

    fn arr_param_copies(self: &mut Self, b: &ir::CoreBody, arrcp: &Vector<u32>) bool {
        for k in 0..arrcp.len() {
            let l = arrcp[k];
            let mut nm2 = String::new();
            self.lspell(l, &mut nm2);
            let mut ts2 = String::new();
            if !self.ty_c(b.module, b.local(l).ty, &nm2, &mut ts2) {
                return false;
            }
            self.out.push_str("  ");
            self.out.push_string(&ts2);
            if self.c128_of(b, b.local(l).ty) != 0 {
                self.out.push_str(" = SC_C128_OUT(");
                ts2.clear();
                if !self.ty_c(b.module, b.local(l).ty, "", &mut ts2) {
                    return false;
                }
                self.out.push_string(&ts2);
                self.out.push_str(", ");
                ap_name(l, &mut self.out);
                self.out.push_str(");\n");
                continue;
            }
            self.out.push_str(";\n  memcpy(&");
            self.out.push_string(&nm2);
            self.out.push_str(", ");
            let mut ap = String::new();
            ap_name(l, &mut ap);
            self.out.push_string(&ap);
            self.out.push_str(", sizeof(");
            self.out.push_string(&nm2);
            self.out.push_str("));\n");
        }
        return true;
    }

    fn ctx_prim_of(self: &Self, b: &ir::CoreBody) u16 {
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE {
                continue;
            }
            let fa = self.p().module_ast_const(t.callee.module);
            let cn = fa.at_const(t.callee.node);
            if cn.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let sp = fa.at_const(fa.ext(t.callee.node).function.name).as_data.name.text;
            let nm = self.p().modules.at(t.callee.module as usize).source.as_str().slice(
                sp.start as usize,
                sp.end as usize,
            );
            if nm == "sc_sys_ctx_swap" {
                return lir_ir::SYS_CTXSWAP;
            }
            if nm == "sc_sys_ctx_entry" {
                return lir_ir::SYS_CTXENTRY;
            }
        }
        return NONE16;
    }

    fn emit_naked_body(self: &mut Self, b: &ir::CoreBody, fname: str, hstart: usize, hhead: usize) bool {
        let src = self.p().modules.at(b.owner.module as usize).source.as_str();
        let op = self.ctx_prim_of(b);
        if op != NONE16 {
            let head = String::from_str(self.out.as_str().slice(hhead, self.out.len() - 3));
            self.out.truncate(hstart);
            self.out.push_string(&head);
            self.out.push_str(";\n");
            let mut text = String::new();
            for k in 0..3u8 {
                self.out.push_str(
                    if k == 0 {
                        "#if defined(__APPLE__)\n"
                    } else if k == 1 {
                        "#elif defined(_WIN32)\n"
                    } else {
                        "#else\n"
                    },
                );
                text.truncate(0);
                ctxs::text(
                    op,
                    self.p().arch,
                    if k == 0 {
                        asmr::FMT_MACHO
                    } else if k == 1 {
                        asmr::FMT_COFF
                    } else {
                        asmr::FMT_ELF
                    },
                    fname,
                    &mut text,
                );
                self.out.push_str("__asm__(");
                push_c_asm_str(&text, &mut self.out);
                self.out.push_str(");\n");
            }
            self.out.push_str("#endif\n");
            return true;
        }
        for i in 0..b.asms.len() {
            let t = b.asms.at(i).template;
            self.out.push_str("  __asm__ volatile (");
            push_c_asm_str(src.slice(t.start as usize, t.end as usize), &mut self.out);
            self.out.push_str(");\n");
        }
        self.out.push_str(
            "}\n#if !defined(__clang__) && !(defined(__GNUC__) && __GNUC__ >= 8 && defined(__x86_64__))\n#error \"'@unsafe(naked)' needs Clang, or GCC 8 or later on x86-64\"\n#endif\n",
        );
        return true;
    }

    fn split_abi(self: &mut Self, b: &ir::CoreBody) bool {
        if self.no_split || self.mg.macro_on || self.ct_only(b) {
            return false;
        }
        let fnn = self.p().module_ast_const(b.owner.module).at_const(b.owner.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || self.p().module_ast_const(b.owner.module).ext(b.owner.node).function.is_extern() || self.p().module_ast_const(
            b.owner.module,
        ).ext(b.owner.node).function.is_variadic() {
            return false;
        }
        for i in 0..b.args {
            let ty = b.local(b.returns + i).ty;
            if !self.erased(b, ty) && self.is_view_mut(b, ty) {
                return true;
            }
        }
        return false;
    }

    fn split_view_param(self: &mut Self, b: &ir::CoreBody, t: TypeId, l: u32, restrict_ok: bool, o: &mut String) bool {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
        let da = self.p().module_ast_const(it.module);
        let f0 = da.list(da.ext(it.decl).aggregate.members)[0];
        let fty = da.type_of(da.at_const(f0).as_data.field.ty);
        let nb = self.mg.push_generics(it.module, da.ext(it.decl).aggregate.generics, rm, &it);
        let elem = da.type_at(fty).as_data.elem;
        let mut d = self.sget();
        d.push_str(mbe::if_s(restrict_ok && !self.mg.is_zst(it.module, elem), "restrict ", ""));
        d.push_str("__sc_sp");
        d.push_u64(l);
        let ok = self.mg.ctype(it.module, fty, &d, o);
        self.sput(d);
        self.mg.pop_subs(nb);
        o.push_str(", size_t __sc_sn");
        o.push_u64(l);
        return ok;
    }

    fn split_entry(
        self: &mut Self,
        b: &ir::CoreBody,
        name: str,
        fname: str,
        ret_void: bool,
        hstart: usize,
        hhead: usize,
    ) bool {
        let mut hdr = self.sget();
        hdr.push_str(self.out.as_str().slice(hhead, self.out.len()));
        let mut pre = self.sget();
        pre.push_string(&hdr);
        pre.push_str("; ");
        let mut fk = String::from_str(fname);
        fk.push_str("(");
        let mut i0 = 0 as usize;
        while i0 + fk.len() <= hdr.len() && hdr.as_str().slice(i0, i0 + fk.len()) != fk.as_str() {
            i0 += 1;
        }
        if i0 + fk.len() > hdr.len() {
            self.sput(hdr);
            self.sput(pre);
            return self.fail("split-entry");
        }
        let mut i1 = i0 + fk.len();
        let mut depth: u32 = 1;
        while i1 < hdr.len() && depth != 0 {
            let c = hdr.as_str().byte_at(i1);
            if c == 40 {
                depth += 1;
            } else if c == 41 {
                depth -= 1;
            }
            i1 += 1;
        }
        pre.push_str(hdr.as_str().slice(0, i0));
        self.decl_name(b, name, &mut pre);
        pre.push_str("(");
        let mut args = self.sget();
        let mut np: u32 = 0;
        for i in 0..b.args {
            let l = (b.returns + i) as usize;
            let ty = b.local(l as u32).ty;
            if self.erased(b, ty) {
                continue;
            }
            if np != 0 {
                pre.push_str(", ");
                args.push_str(", ");
            }
            let mut an = self.sget();
            an.push_str("__sc_a");
            an.push_u64(np);
            np += 1;
            if !self.param_c(b.module, ty, &an, &mut pre) {
                self.sput(an);
                self.sput(args);
                self.sput(hdr);
                self.sput(pre);
                return false;
            }
            args.push_string(&an);
            if self.is_view_mut(b, ty) {
                args.push_str(".ptr, ");
                args.push_string(&an);
                args.push_str(".len");
            }
            self.sput(an);
        }
        if np == 0 {
            pre.push_str("void");
        }
        pre.push_str(")");
        pre.push_str(hdr.as_str().slice(i1, hdr.len()));
        pre.push_str(" {\n  ");
        if !ret_void {
            pre.push_str("return ");
        }
        pre.push_str(fname);
        pre.push_str("(");
        pre.push_string(&args);
        pre.push_str(");\n}\n");
        self.out.insert_str(hstart, &pre);
        self.sput(args);
        self.sput(hdr);
        self.sput(pre);
        return true;
    }

    fn decl_name(self: &Self, b: &ir::CoreBody, name: str, o: &mut String) {
        let pinned = self.p().module_ast_const(b.owner.module).attr_of(b.owner.node, AttrKind::ATTR_EXPORT) != null;
        if pinned {
            o.push_str("(");
        }
        o.push_str(name);
        if pinned {
            o.push_str(")");
        }
    }

    fn emit_body_core(self: &mut Self, b: &ir::CoreBody) bool {
        if !self.render_all && !self.renders(b.module) {
            return true;
        }
        if self.cf_ext != null {
            // Safety: caller sets `self.cf_ext` to a live prebuilt `CFlow` only for the duration of `emit_fn`.
            return self.emit_body_core_cf(b, unsafe &*self.cf_ext);
        }
        let mut cf = self.cfget();
        let dm = self.pr.start();
        cf.build_into(b);
        self.pr.stop(prb::P_DECL, dm);
        let ok9 = self.emit_body_core_cf(b, &cf);
        self.cfput(cf);
        return ok9;
    }

    fn emit_body_core_cf(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        let mut o = replace(&mut self.out, String::new());
        self.lit_on = true;
        self.lit_ids.clear();
        self.lit_decls.truncate(0);
        let ok = self.emit_body_core_o(&mut o, b, cf);
        self.lit_on = false;
        assert(self.out.len() == 0);
        self.out = o;
        return ok;
    }

    fn decl_class(self: &mut Self, b: &ir::CoreBody, t: TypeId) u8 {
        let y = self.rty_y(b, t);
        if self.erased(b, t) {
            return 3;
        }
        if y.kind == TypeKind::TYPE_NEVER {
            return 4;
        }
        return 2;
    }

    // Emit a function's C body into `o` from `CoreBody` `b` and structured control-flow `cf`.
    // Runs loop-inline, declaration fusion, call-result forwarding, lane-fusion (`lf_scan`), dead-write
    // elimination, local declarations, and structured `emit_layout`.
    fn emit_body_core_o(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        assert(self.sx_nest == 0);
        self.ml_cf = cf;
        let dm = self.pr.start();
        self.compute_loop_inline(b, cf);
        self.compute_fusion(b, cf);
        self.compute_call_fwd(b, cf);
        self.lf_scan(b, cf);
        self.gather_loads(b, cf);
        let ret_dead = !self.ret_slot_live(b, cf);
        let dead_only = self.mark_reached_writes(b, cf);
        for i in 0..b.demands.len() {
            let mut s9 = self.sget();
            let t9 = *b.demands.at(i);
            let _ = self.term_callee_sym(b, &t9, true, &mut s9);
            self.sput(s9);
        }
        self.pr.stop(prb::P_DECL, dm);
        if b.has_safepoint() && self.ticks_on(b) {
            o.push_str("  int32_t __sc_spc = 2048;\n");
        }
        for l in 0..b.locals_len() {
            if self.ml_lf.len() != 0 && self.ml_lf[l].state != LF_NONE && self.ml_alias[l] == ir::IR_NONE {
                let f = self.ml_lf[l];
                for k in 0..f.pl.chunks {
                    o.push_str("  ");
                    if !self.entry_ty(f.pl.entry, VP_RET, format("__sc_ml{}_{}", l, k).as_str(), o) {
                        return false;
                    }
                    o.push_str(";\n");
                }
            }
            let st = b.local(l as u32).storage;
            if st == ir::LS_ARG {
                continue;
            }
            if *self.sx_coal.at(l) != l as u32 {
                continue;
            }
            if dead_only && l >= b.returns as usize && st != ir::LS_STATIC_REF && !self.sx_rw[l] && !self.sx_addr[l] {
                continue;
            }
            if l >= b.returns as usize && !*self.sx_used.at(l) {
                continue;
            }
            if *self.sx_inline.at(l) != ir::IR_NONE {
                continue;
            }
            if self.ml_lf.len() != 0 && self.ml_lf[l].state != LF_NONE {
                if self.ml_lf[l].state == LF_LANES {
                    continue;
                }
            } else {
                let ml = if self.simd_on && b.local(l as u32).ty != TYPE_NONE && self.rty_y(b, b.local(l as u32).ty).kind == TypeKind::TYPE_MASK {
                    self.lane_only(b, l as u32);
                    self.ml_root(l as u32)
                } else {
                    ir::IR_NONE
                };
                let mut to = BuiltinType::BT_VOID;
                if ml != ir::IR_NONE && self.ml_lanes(b, ml, &mut to) {
                    continue;
                }
            }
            if *self.sx_fuse.at(l) {
                continue;
            }
            if *self.sx_call_fwd.at(l) {
                continue;
            }
            if l == 0 && ret_dead {
                continue;
            }
            if b.local(l as u32).ty == TYPE_NONE {
                if self.pack_void(b, l as u32) {
                    continue;
                }
                let mut retsym = self.sget();
                let multi = self.untyped_ret_struct(b, l as u32, &mut retsym);
                if multi {
                    o.push_str("  ");
                    o.push_string(&retsym);
                    o.push_str(" _");
                    o.push_u64(l as u64);
                    o.push_str(";\n");
                }
                self.sput(retsym);
                if multi {
                    continue;
                }

                let rt0 = self.untyped_local_ty(b, l as u32);
                if rt0 != TYPE_NONE {
                    let mut nm3 = String::from_str("_");
                    nm3.push_u64(l as u64);
                    o.push_str("  ");
                    let ok3 = self.ty_c(b.module, rt0, &nm3, o);
                    o.push_str(";\n");

                    if !ok3 {
                        return false;
                    }
                    continue;
                }
                o.push_str("  int64_t _");
                o.push_u64(l as u64);
                o.push_str(";\n");
                continue;
            }
            let mut slot: u64 = 0;
            let mut md: u8 = 2;
            if self.mg.subs.len() != 0 {
                md = self.decl_class(b, b.local(l as u32).ty);
            } else {
                let dk = skey_mix(self.mg.mark_ctx as u64, b.module as u64 << 32 | b.local(l as u32).ty as u64);
                slot = (switch self.decl_memo.get(&dk) {
                    Some(v) => *v,
                    None => {
                        let mut t0 = String::new();
                        let mut md0 = self.decl_class(b, b.local(l as u32).ty);
                        let mut tx = String::new();
                        if md0 == 2 && self.ty_c(b.module, b.local(l as u32).ty, "", &mut t0) && self.ty_c(
                            b.module,
                            b.local(l as u32).ty,
                            "x",
                            &mut tx,
                        ) {
                            let mut probe = String::from_str(&t0);
                            probe.push_str("x");
                            if tx.as_str() == probe.as_str() {
                                md0 = 1;
                            } else {
                                probe.truncate(t0.len());
                                probe.push_str(" x");
                                if tx.as_str() == probe.as_str() {
                                    md0 = 0;
                                }
                            }
                        }
                        let ix = self.decl_txt.len() as u64;
                        self.decl_txt.push(t0);
                        self.decl_mode.push(md0);
                        self.decl_memo.insert(dk, ix);
                        ix
                    },
                });
                md = self.decl_mode[slot as usize];
            }
            if md == 3 {
                continue;
            }
            if md == 4 {
                o.push_str("  int64_t _");
                o.push_u64(l as u64);
                o.push_str(";\n");
                continue;
            }
            if st == ir::LS_STATIC_REF {
                continue;
            }
            let mut nm = self.sget();
            self.lspell(l as u32, &mut nm);
            let mut ok = true;
            if md != 2 {
                o.push_str("  ");
                o.push_string(self.decl_txt.at(slot as usize));
                if md == 0 {
                    o.push_str(" ");
                }
                o.push_string(&nm);
                o.push_str(";\n");
            } else {
                let mut ts = self.sget();
                ok = self.ty_c(b.module, b.local(l as u32).ty, &nm, &mut ts);
                if ok {
                    o.push_str("  ");
                    o.push_string(&ts);
                    o.push_str(";\n");
                }
                self.sput(ts);
            }
            self.sput(nm);
            if !ok {
                return false;
            }
        }
        let lit_at = o.len();
        let mut ok2 = false;
        if cf.reducible && self.plan_structured(o, b, cf) {
            ok2 = self.emit_structured(o, b, cf);
        } else {
            ok2 = self.emit_layout(o, b, cf);
        }
        if !ok2 {
            return false;
        }
        if self.lit_decls.len() != 0 {
            o.insert_str(lit_at, &self.lit_decls);
        }
        if b.returns == 1 && self.erased(b, b.local(0).ty) && o.as_str().ends_with("  return;\n") {
            o.truncate(o.len() - 10);
        }
        o.push_str("}\n");
        return self.err.len() == 0;
    }

    // Emit basic blocks in `cf.order` as structured C11 (`if`/`else`, `switch`, loops, and minimal
    // `goto` labels), folding linear else-if/switch chains and omitting unreachable labels.
    fn emit_layout(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        let m = cf.order.len();
        let mut need = self.bget();
        let mut skip = self.bget();
        let mut chain_default = self.uget();
        let mut chain_target = self.uget();
        let mut chain_kind = self.uget();
        need.resize_default(b.blocks_len());
        skip.resize_default(b.blocks_len());
        chain_kind.resize_default(b.blocks_len());
        for _i in 0..b.blocks_len() {
            chain_default.push(cfl::NONE);
            chain_target.push(cfl::NONE);
        }
        for i in 0..m {
            let x = *cf.order.at(i);
            if *skip.at(x as usize) {
                continue;
            }
            let t = b.block(x).term;
            if t.kind != ir::TM_SWITCH || t.sw_len != 1 {
                continue;
            }
            let target = cf.succ(b, x, 0);
            let mut cur = x;
            let mut d = cf.succ(b, cur, 1);
            while *cf.preds.at(d as usize) == 1 && self.block_output_empty(b, d) {
                let dt = b.block(d).term;
                if dt.kind != ir::TM_SWITCH || dt.sw_len != 1 || cf.succ(b, d, 0) != target {
                    break;
                }
                skip.set(d as usize, true);
                cur = d;
                d = cf.succ(b, cur, 1);
            }
            if cur != x {
                chain_default.set(x as usize, d);
                chain_target.set(x as usize, target);
                chain_kind.set(x as usize, 1);
            }
        }
        for i in 0..m {
            let x = *cf.order.at(i);
            if *skip.at(x as usize) {
                continue;
            }
            let t = b.block(x).term;
            if t.kind != ir::TM_SWITCH || t.sw_len != 1 {
                continue;
            }
            let mid = cf.succ(b, x, 0);
            if *cf.preds.at(mid as usize) != 1 || !self.block_output_empty(b, mid) {
                continue;
            }
            let mt = b.block(mid).term;
            let fail = cf.succ(b, x, 1);
            if mt.kind == ir::TM_SWITCH && mt.sw_len == 1 && cf.succ(b, mid, 1) == fail {
                skip.set(mid as usize, true);
                chain_default.set(x as usize, fail);
                chain_target.set(x as usize, cf.succ(b, mid, 0));
                chain_kind.set(x as usize, 2);
            }
        }
        for i in 0..m {
            let x = *cf.order.at(i);
            if *skip.at(x as usize) {
                continue;
            }
            let mut ni = i + 1;
            while ni < m && *skip.at((*cf.order.at(ni)) as usize) {
                ni += 1;
            }
            let next = if ni < m {
                *cf.order.at(ni)
            } else {
                cfl::NONE
            };
            let t = b.block(x).term;
            if t.kind == ir::TM_SWITCH {
                let mut cs = cfl::NONE;
                if self.const_switch_succ(b, cf, x, &mut cs) {
                    if cs != next {
                        need.set(cs as usize, true);
                    }
                } else if *chain_default.at(x as usize) != cfl::NONE {
                    need.set((*chain_target.at(x as usize)) as usize, true);
                    let ot = *chain_default.at(x as usize);
                    if ot != next {
                        need.set(ot as usize, true);
                    }
                } else {
                    for k in 0..t.sw_len {
                        need.set(cf.succ(b, x, k) as usize, true);
                    }
                    let ot = cf.succ(b, x, t.sw_len);
                    if ot != next {
                        need.set(ot as usize, true);
                    }
                }
            } else if t.kind != ir::TM_RETURN && t.kind != ir::TM_UNREACHABLE {
                let s = cf.succ(b, x, 0);
                if s != next {
                    need.set(s as usize, true);
                }
            }
        }
        let mut ok = true;
        for i in 0..m {
            if !ok {
                break;
            }
            let x = *cf.order.at(i);
            if *skip.at(x as usize) {
                continue;
            }
            let mut ni = i + 1;
            while ni < m && *skip.at((*cf.order.at(ni)) as usize) {
                ni += 1;
            }
            let next = if ni < m {
                *cf.order.at(ni)
            } else {
                cfl::NONE
            };
            if *need.at(x as usize) {
                o.push_str("bb_");
                o.push_u64(x);
                o.push_str(": ;\n");
            }
            let blk = b.block(x);
            if !self.emit_block_content(o, b, x) {
                ok = false;
                break;
            }
            if blk.term.kind == ir::TM_SWITCH {
                let mut cs = cfl::NONE;
                if self.const_switch_succ(b, cf, x, &mut cs) {
                    if cs != next {
                        o.push_str("  goto bb_");
                        o.push_u64(cs);
                        o.push_str(";\n");
                    }
                } else {
                    let cd = *chain_default.at(x as usize);
                    if cd != cfl::NONE {
                        ok = self.emit_switch_chain(
                            o,
                            b,
                            cf,
                            x,
                            *chain_target.at(x as usize),
                            cd,
                            *chain_kind.at(x as usize) != 1,
                        );
                        if ok && cd != next {
                            o.push_str("  goto bb_");
                            o.push_u64(cd);
                            o.push_str(";\n");
                        }
                    } else {
                        ok = self.emit_switch_gotos(o, b, cf, x, next);
                    }
                    if !ok {
                        break;
                    }
                }
            } else if blk.term.kind != ir::TM_RETURN && blk.term.kind != ir::TM_UNREACHABLE {
                let s = cf.succ(b, x, 0);
                if s != next {
                    o.push_str("  goto bb_");
                    o.push_u64(s);
                    o.push_str(";\n");
                }
            }
        }
        self.bput(need);
        self.bput(skip);
        self.uput(chain_default);
        self.uput(chain_target);
        self.uput(chain_kind);
        return ok;
    }

    fn block_output_empty(self: &mut Self, b: &ir::CoreBody, x: u32) bool {
        let blk = b.block(x);
        for i in 0..blk.stmt_len {
            let st = b.stmt(blk.stmt_start + i);
            if self.stmt_emits(b, &st) {
                return false;
            }
        }
        return true;
    }

    fn emit_switch_chain(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        x: u32,
        target: u32,
        end: u32,
        and: bool,
    ) bool {
        let mut cur = x;
        o.push_str("  if (");
        let mut d = self.sget();
        let mut n: u32 = 0;
        loop {
            let t = b.block(cur).term;
            d.clear();
            if !self.emit_operand(b, t.a, &mut d) {
                self.sput(d);
                return false;
            }
            if n != 0 {
                o.push_str(mbe::if_s(and, " && ", " || "));
            }
            n += 1;
            self.push_case_test(o, false, self.is_bool(b, b.operand(t.a).ty), &d, self.case_val(b, &t, 0));
            if and {
                if n == 2 {
                    break;
                }
                cur = cf.succ(b, cur, 0);
            } else {
                let next = cf.succ(b, cur, 1);
                if next == end {
                    break;
                }
                cur = next;
            }
        }
        self.sput(d);
        o.push_str(") goto bb_");
        o.push_u64(target);
        o.push_str(";\n");
        return !and || cf.succ(b, cur, 1) == end;
    }

    const fn const_switch_succ(self: &Self, b: &ir::CoreBody, cf: &cfl::CFlow, x: u32, out: &mut u32) bool {
        if ir::const_switch_edge(b, x) == ir::IR_NONE {
            return false;
        }
        *out = cf.succ(b, x, 0);
        return true;
    }

    fn emit_switch_gotos(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow, x: u32, next: u32) bool {
        let t = b.block(x).term;
        let mut d = self.sget();
        if !self.emit_operand(b, t.a, &mut d) {
            self.sput(d);
            return false;
        }
        let isb = self.is_bool(b, b.operand(t.a).ty);
        let ot = cf.succ(b, x, t.sw_len);
        if t.sw_len >= 2 && !isb {
            o.push_str("  switch (");
            o.push_string(&d);
            o.push_str(") {\n");
            for k in 0..t.sw_len {
                if self.case_labels(o, false, b, cf, x, k) {
                    o.push_str(" goto bb_");
                    o.push_u64(cf.succ(b, x, k));
                    o.push_str(";\n");
                }
            }
            if ot != next {
                o.push_str("  default: goto bb_");
                o.push_u64(ot);
                o.push_str(";\n  }\n");
            } else {
                o.push_str("  default: break;\n  }\n");
            }
            self.sput(d);
            return true;
        }
        let mut k: u32 = 0;
        while k < t.sw_len {
            o.push_str("  if (");
            self.push_case_test(o, false, isb, &d, self.case_val(b, &t, k));
            let target = cf.succ(b, x, k);
            let mut j = k + 1;
            while j < t.sw_len && cf.succ(b, x, j) == target {
                o.push_str(" || ");
                self.push_case_test(o, false, isb, &d, self.case_val(b, &t, j));
                j += 1;
            }
            o.push_str(") goto bb_");
            o.push_u64(target);
            o.push_str(";\n");
            k = j;
        }
        if ot != next {
            o.push_str("  goto bb_");
            o.push_u64(ot);
            o.push_str(";\n");
        }
        self.sput(d);
        return true;
    }

    fn case_labels(self: &mut Self, o: &mut String, dry: bool, b: &ir::CoreBody, cf: &cfl::CFlow, x: u32, k: u32) bool {
        let t = b.block(x).term;
        let target = cf.succ(b, x, k);
        if target == cf.succ(b, x, t.sw_len) {
            return false;
        }
        for q in 0..k {
            if cf.succ(b, x, q) == target {
                return false;
            }
        }
        let mut n: u32 = 0;
        for j in k..t.sw_len {
            if cf.succ(b, x, j) != target {
                continue;
            }
            if n % SWITCH_LINE_CASES == 0 {
                self.w(o, dry, mbe::if_s(n == 0, "  case ", "\n  case "));
            } else {
                self.w(o, dry, " case ");
            }
            if !dry {
                o.push_i64(self.case_val(b, &t, j));
            }
            self.w(o, dry, ":");
            n += 1;
        }
        return true;
    }

    fn ret_fwd_idx(self: &mut Self, b: &ir::CoreBody, blk: &ir::BasicBlock) u32 {
        if blk.term.kind != ir::TM_RETURN || blk.term.args_len == ir::RET_CANCEL || b.returns != 1 || self.arr_ret {
            return ir::IR_NONE;
        }
        if self.erased(b, b.local(0).ty) {
            return ir::IR_NONE;
        }
        let mut i = blk.stmt_len;
        while i > 0 {
            let k = b.stmt(blk.stmt_start + i - 1).kind;
            if k == ir::ST_STORAGE_LIVE || k == ir::ST_STORAGE_DEAD {
                i -= 1;
                continue;
            }
            break;
        }
        if i == 0 {
            return ir::IR_NONE;
        }
        let idx = i - 1;
        let s = b.stmt(blk.stmt_start + idx);
        if s.kind != ir::ST_ASSIGN {
            return ir::IR_NONE;
        }
        let pl = b.place(s.place);
        if pl.base != 0 || pl.proj_len != 0 {
            return ir::IR_NONE;
        }
        let rv = b.rvalue(s.rvalue);
        if rv.kind == ir::RV_INTRINSIC || rv.kind == ir::RV_REPEAT || rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_ARRAY || !self.fusable_init_rvalue(
            b,
            &rv,
        ) {
            return ir::IR_NONE;
        }
        if rv.kind == ir::RV_USE {
            let op = b.operand(rv.a);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                if b.place(op.data).base == 0 {
                    return ir::IR_NONE;
                }
            }
        }
        return idx;
    }

    fn mark_reached_writes(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        let mut dead = false;
        let mut held: usize = 0;
        for bi in 0..b.blocks_len() {
            dead = dead || !cf.reach[bi] && b.block(bi as u32).stmt_len != 0;
            held += b.block(bi as u32).stmt_len as usize;
        }
        if !dead && held >= b.stmts_len() {
            return false;
        }
        self.sx_rw.clear();
        self.sx_rw.resize_default(b.locals_len());
        for bi in 0..b.blocks_len() {
            if !cf.reach[bi] {
                continue;
            }
            let blk = b.block(bi as u32);
            for si in 0..blk.stmt_len {
                let s = b.stmt(blk.stmt_start + si);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue(s.rvalue);
                if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_ASM {
                    return false;
                }
                self.sx_rw.set(self.sx_coal[b.place(s.place).base as usize] as usize, true);
                if rv.kind == ir::RV_SLICE {
                    self.sx_rw.set(self.sx_coal[b.place(rv.a).base as usize] as usize, true);
                }
            }
            let t = blk.term;
            if t.kind == ir::TM_DROP {
                self.sx_rw.set(self.sx_coal[b.place(t.a).base as usize] as usize, true);
            }
            for d in 0..pick(t.kind == ir::TM_CALL, t.dests_len, 0) {
                let dp = b.dest_arg((t.dests_start + d) as usize);
                if dp != ir::IR_NONE {
                    self.sx_rw.set(self.sx_coal[b.place(dp).base as usize] as usize, true);
                }
            }
        }
        return true;
    }

    fn ret_slot_live(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        if b.returns != 1 || self.arr_ret || self.erased(b, b.local(0).ty) {
            return true;
        }
        for o in 0..b.operands_len() {
            let op = b.operand(o as u32);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                if b.place(op.data).base == 0 {
                    return true;
                }
            }
        }
        for bi in 0..b.blocks_len() {
            if !*cf.reach.at(bi) {
                continue;
            }
            let blk = b.block(bi as u32);
            let skip = self.ret_fwd_idx(b, &blk);
            if blk.term.kind == ir::TM_RETURN && blk.term.args_len != ir::RET_CANCEL && skip == ir::IR_NONE {
                return true;
            }
            for si in 0..blk.stmt_len {
                if si == skip {
                    continue;
                }
                let s = b.stmt(blk.stmt_start + si);
                if s.kind == ir::ST_ASSIGN && b.place(s.place).base == 0 {
                    return true;
                }
            }
        }
        return false;
    }

    fn emit_block_content(self: &mut Self, o: &mut String, b: &ir::CoreBody, bi: u32) bool {
        let blk = b.block(bi);
        let skip = self.ret_fwd_idx(b, &blk);
        for si in 0..blk.stmt_len {
            if si == skip {
                continue;
            }
            let s = b.stmt(blk.stmt_start + si);
            if !self.emit_stmt(o, b, &s) {
                return false;
            }
        }
        if skip != ir::IR_NONE {
            let k = ast::pick(b.returns == 1, self.c128_of(b, b.local(0).ty), 0);
            let rvid = b.stmt(blk.stmt_start + skip).rvalue;
            let mt = k == 0 && self.can_c_musttail(b, rvid);
            o.push_str(
                mbe::if_s(
                    mt,
                    "  SC_MUSTTAIL return ",
                    mbe::if_s(
                        k == 0,
                        "  return ",
                        mbe::if_s(k == 1, "  return SC_C128_IN_S(", "  return SC_C128_IN_U("),
                    ),
                ),
            );
            if !self.emit_rvalue(b, rvid, o) {
                return false;
            }
            o.push_str(mbe::if_s(k == 0, ";\n", ");\n"));
            return true;
        }
        return self.emit_term_effect(o, b, bi);
    }

    fn c_ty_eq(self: &mut Self, m1: ModuleId, t1: TypeId, m2: ModuleId, t2: TypeId) bool {
        if t1 == TYPE_NONE || t2 == TYPE_NONE {
            return false;
        }
        let mut s1 = self.sget();
        let mut s2 = self.sget();
        let ok = self.ty_c(m1, t1, "", &mut s1) && self.ty_c(m2, t2, "", &mut s2) && s1.as_str() == s2.as_str();
        self.sput(s1);
        self.sput(s2);
        return ok;
    }

    fn can_c_musttail(self: &mut Self, b: &ir::CoreBody, rvid: ir::RvalueId) bool {
        if !self.cur_tail_call || b.returns != 1 || self.arr_ret || self.cap_on || self.split_abi(b) || self.erased(
            b,
            b.local(0).ty,
        ) {
            return false;
        }
        let rv = b.rvalue(rvid);
        if rv.kind != ir::RV_USE {
            return false;
        }
        let op = b.operand(rv.a);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return false;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 || pl.base as usize >= self.sx_call_fwd.len() || !*self.sx_call_fwd.at(pl.base as usize) {
            return false;
        }
        if self.c128_of(b, b.local(pl.base).ty) != 0 {
            return false;
        }
        self.wx_build(b);
        let rb = pl.base as usize;
        if rb + 1 >= self.wx_coff.len() || self.wx_coff[rb + 1] != self.wx_coff[rb] + 1 {
            return false;
        }
        let cblk = self.wx_cblk[self.wx_coff[rb] as usize];
        let ct = b.block(cblk).term;
        if ct.kind != ir::TM_CALL || ct.is_variadic || ct.dests_len != 1 || ct.args_len != b.args || ct.iface != TYPE_NONE || ct.recv != TYPE_NONE || self.counted_call(
            b,
            &ct,
        ) {
            return false;
        }
        if !self.c_ty_eq(b.module, b.place(b.dest_arg(ct.dests_start as usize)).ty, b.module, b.local(0).ty) {
            return false;
        }
        for k in 0..b.args {
            let pty = b.local(b.returns + k).ty;
            if self.erased(b, pty) || !self.c_ty_eq(
                b.module,
                b.operand(b.oper_arg((ct.args_start + k) as usize)).ty,
                b.module,
                pty,
            ) {
                return false;
            }
        }
        if ct.callee.node != NODE_NONE {
            let ca = self.p().module_ast_const(ct.callee.module);
            let cn = ca.at_const(ct.callee.node);
            if cn.kind != NodeKind::NODE_FUNCTION {
                return false;
            }
            let fd = ca.ext(ct.callee.node).function;
            if fd.is_variadic() || fd.params.len != b.args || fd.returns.len != 1 {
                return false;
            }
            if fd.generics.len == 0 {
                if !self.c_ty_eq(
                    b.module,
                    b.local(0).ty,
                    ct.callee.module,
                    self.fn_ret_ty(ct.callee.module, ct.callee.node),
                ) {
                    return false;
                }
                for k in 0..b.args {
                    if !self.c_ty_eq(
                        b.module,
                        b.local(b.returns + k).ty,
                        ct.callee.module,
                        self.param_decl_ty(ct.callee, k),
                    ) {
                        return false;
                    }
                }
            } else if ct.callee.module != b.owner.module || ct.callee.node != b.owner.node {
                return false;
            }
            return true;
        }
        if ct.a == ir::IR_NONE {
            return false;
        }
        let mut cm_v = b.module;
        let mut ct_v = b.operand(ct.a).ty;
        let mut env_v: usize = 0;
        if !self.mg.resolve_env(b.module, ct_v, &mut cm_v, &mut ct_v, &mut env_v) {
            cm_v = b.module;
            ct_v = b.operand(ct.a).ty;
            env_v = self.mg.subs.len();
        }
        let cy = *self.p().module_ast_const(cm_v).type_at(ct_v);
        if !cy.fn_sig() {
            return false;
        }
        let ca = self.p().module_ast_const(cm_v);
        if ca.sig_len(&cy, false) != b.args || ca.sig_len(&cy, true) != 1 {
            return false;
        }
        let mut ok = true;
        let mut s1 = self.sget();
        let mut s2 = self.sget();
        if !self.ty_c(b.module, b.local(0).ty, "", &mut s1) {
            ok = false;
        }
        if ok {
            let h0 = self.mg.hide_from(env_v, cm_v, ct_v);
            ok = self.ty_c(cm_v, ca.sig_at(&cy, true, 0), "", &mut s2) && s1.as_str() == s2.as_str();
            self.mg.unhide(h0);
        }
        for k in 0..b.args {
            if !ok {
                break;
            }
            s1.clear();
            s2.clear();
            if !self.ty_c(b.module, b.local(b.returns + k).ty, "", &mut s1) {
                ok = false;
                break;
            }
            let h0 = self.mg.hide_from(env_v, cm_v, ct_v);
            ok = self.ty_c(cm_v, ca.sig_at(&cy, false, k), "", &mut s2) && s1.as_str() == s2.as_str();
            self.mg.unhide(h0);
        }
        self.sput(s1);
        self.sput(s2);
        return ok;
    }

    fn plan_structured(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        self.sx_emitted.clear();
        self.sx_lbl.clear();
        self.sx_emitted.resize_default(b.blocks_len());
        self.sx_lbl.resize_default(b.blocks_len());
        self.sx_goto = false;
        let err = self.err;
        if !self.emit_region(o, b, cf, cf.entry, cfl::NONE, cfl::NONE, cfl::NONE, true) {
            self.err = err;
            return false;
        }
        if self.sx_goto {
            return false;
        }
        for i in 0..b.blocks_len() {
            if *self.sx_lbl.at(i) && !*self.sx_emitted.at(i) {
                return false;
            }
        }
        return true;
    }

    fn emit_structured(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        for i in 0..b.blocks_len() {
            self.sx_emitted.set(i, false);
        }
        return self.emit_region(o, b, cf, cf.entry, cfl::NONE, cfl::NONE, cfl::NONE, false);
    }

    pub(module) const fn w(self: &mut Self, o: &mut String, dry: bool, s: str) {
        if !dry {
            o.push_str(s);
        }
    }

    const fn wu(self: &mut Self, o: &mut String, dry: bool, x: u64) {
        if !dry {
            o.push_u64(x);
        }
    }

    pub(module) const fn ws(self: &mut Self, o: &mut String, dry: bool, s: &String) {
        if !dry {
            o.push_string(s);
        }
    }

    fn is_bool(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let y = self.rty_y(b, t);
        return y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_BOOL;
    }

    fn unwrap_parens(s: &String, out: &mut String) {
        let ss = s.as_str();
        let n = ss.len();
        let mut wrapped = n >= 2 && ss.byte_at(0) == 40 && ss.byte_at(n - 1) == 41;
        if wrapped {
            let mut depth = 0;
            for i in 0..n {
                let c = ss.byte_at(i);
                if c == 34 {
                    wrapped = false;
                    break;
                }
                if c == 40 {
                    depth += 1;
                } else if c == 41 {
                    depth -= 1;
                    if depth == 0 && i + 1 != n {
                        wrapped = false;
                        break;
                    }
                }
            }
        }
        if wrapped {
            out.push_str(ss.slice(1, n - 1));
        } else {
            out.push_string(s);
        }
    }

    fn case_val(self: &Self, b: &ir::CoreBody, t: &ir::Terminator, k: u32) i64 {
        let v = (b.switch_pair((t.sw_start + k) as usize) >> 32) as i64;
        let ty = b.operand(t.a).ty;
        if v < 2147483648 || ty == TYPE_NONE {
            return v;
        }
        let y = self.rty_y(b, ty);
        if y.kind == TypeKind::TYPE_BUILTIN && y.builtin() as u8 >= BuiltinType::BT_I8 as u8 && y.builtin() as u8 <= BuiltinType::BT_ISIZE as u8 {
            return v - 4294967296;
        }
        return v;
    }

    fn push_case_test(self: &mut Self, o: &mut String, dry: bool, is_bool: bool, d: &String, value: i64) {
        if is_bool && value == 1 {
            if !dry {
                CEmit::unwrap_parens(d, o);
            }
        } else if is_bool && value == 0 {
            self.w(o, dry, "!");
            self.ws(o, dry, d);
        } else {
            self.w(o, dry, "(");
            self.ws(o, dry, d);
            self.w(o, dry, ") == ");
            if !dry {
                o.push_i64(value);
            }
        }
    }

    const fn outer_break_target(self: &Self, cf: &cfl::CFlow, current: u32, target: u32) bool {
        if current == cfl::NONE || target == cfl::NONE || *cf.rpo.at(target as usize) <= *cf.rpo.at(current as usize) {
            return false;
        }
        let mut h = *cf.loop_of.at(current as usize);
        if h == current {
            h = *cf.loop_parent.at(h as usize);
        }
        while h != cfl::NONE {
            if *cf.loop_follow.at(h as usize) == target {
                return true;
            }
            h = *cf.loop_parent.at(h as usize);
        }
        return false;
    }

    fn emit_region(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        entry: u32,
        stop: u32,
        brk: u32,
        cont: u32,
        dry: bool,
    ) bool {
        if self.sx_nest == RENDER_NEST_MAX {
            return self.fail("nesting");
        }
        self.sx_nest += 1;
        let ok = self.emit_region_i(o, b, cf, entry, stop, brk, cont, dry);
        self.sx_nest -= 1;
        return ok;
    }

    fn emit_region_i(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        mut entry: u32,
        stop: u32,
        brk: u32,
        cont: u32,
        dry: bool,
    ) bool {
        let mut node = entry;
        loop {
            if node == stop {
                self.sx_fell = true;
                return true;
            }
            if node == cont {
                self.w(o, dry, "  continue;\n");
                self.sx_fell = false;
                return true;
            }
            if node == brk && brk != self.sx_sw_brk {
                self.w(o, dry, "  break;\n");
                self.sx_fell = false;
                return true;
            }
            if node == brk || self.outer_break_target(cf, cont, node) {
                self.w(o, dry, "  goto bb_");
                self.wu(o, dry, node);
                self.w(o, dry, ";\n");
                self.sx_lbl.set(node as usize, true);
                self.sx_fell = false;
                return true;
            }
            if *self.sx_emitted.at(node as usize) || !cf.dominates(entry, node) {
                self.sx_goto = true;
                self.w(o, dry, "  goto bb_");
                self.wu(o, dry, node);
                self.w(o, dry, ";\n");
                self.sx_lbl.set(node as usize, true);
                self.sx_fell = false;
                return true;
            }
            if *cf.is_header.at(node as usize) {
                if !self.emit_loop(o, b, cf, node, dry) {
                    return false;
                }
                let lf = *cf.loop_follow.at(node as usize);
                if lf == cfl::NONE {
                    self.sx_fell = false;
                    return true;
                }
                node = lf;
                continue;
            }
            self.sx_emitted.set(node as usize, true);
            if *self.sx_lbl.at(node as usize) {
                self.w(o, dry, "bb_");
                self.wu(o, dry, node);
                self.w(o, dry, ": ;\n");
            }
            let blk = b.block(node);
            if !dry {
                if !self.emit_block_content(o, b, node) {
                    return false;
                }
            }
            if blk.term.kind == ir::TM_RETURN || blk.term.kind == ir::TM_UNREACHABLE {
                self.sx_fell = false;
                return true;
            }
            if blk.term.kind == ir::TM_SWITCH {
                let mut cs = cfl::NONE;
                if self.const_switch_succ(b, cf, node, &mut cs) {
                    node = cs;
                    continue;
                }
                let f = *cf.follow.at(node as usize);
                let mut tail = cfl::NONE;
                if !self.emit_branch(o, b, cf, node, f, stop, brk, cont, dry, &mut tail) {
                    return false;
                }
                if tail != cfl::NONE {
                    entry = tail;
                    node = tail;
                    continue;
                }
                if f == cfl::NONE {
                    return true;
                }
                node = f;
                continue;
            }
            node = cf.succ(b, node, 0);
        }
    }

    fn emit_branch(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        x: u32,
        f: u32,
        rstop: u32,
        brk: u32,
        cont: u32,
        dry: bool,
        tail: &mut u32,
    ) bool {
        let mut d = self.sget();
        let ok = self.emit_branch_i(o, b, cf, x, f, rstop, brk, cont, dry, &mut d, tail);
        self.sput(d);
        return ok;
    }

    fn emit_branch_i(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        x: u32,
        f: u32,
        rstop: u32,
        brk: u32,
        cont: u32,
        dry: bool,
        d: &mut String,
        tail: &mut u32,
    ) bool {
        let arm_stop = pick(f != cfl::NONE, f, rstop);
        let t = b.block(x).term;
        if !dry && !self.emit_operand(b, t.a, d) {
            return false;
        }
        let isb = self.is_bool(b, b.operand(t.a).ty);
        if t.sw_len >= 2 && !isb {
            let brk0 = self.sx_sw_brk;
            self.sx_sw_brk = brk;
            let ok = self.emit_native_switch(o, b, cf, x, arm_stop, brk, cont, dry, d);
            self.sx_sw_brk = brk0;
            return ok;
        }
        let mut ot = cf.succ(b, x, t.sw_len);
        let mut fell = false;
        let mut unwrap = false;
        if !dry && t.sw_len == 1 {
            let mark = o.len();
            o.push_str("  if (");
            self.push_case_test(o, false, isb, d, self.case_val(b, &t, 0));
            o.push_str(") {\n");
            let body_mark = o.len();
            if !self.emit_region(o, b, cf, cf.succ(b, x, 0), arm_stop, brk, cont, false) {
                return false;
            }
            fell = self.sx_fell;
            if fell && o.len() == body_mark && (ot == arm_stop || !self.else_if_link(b, cf, ot, arm_stop, brk, cont)) {
                o.truncate(mark);
                if ot == arm_stop {
                    self.sx_fell = true;
                    return true;
                }
                o.push_str("  if (");
                if !self.push_case_test_negated(o, b, &t, isb, d, self.case_val(b, &t, 0)) {
                    return false;
                }
                o.push_str(") {\n");
                if !self.emit_region(o, b, cf, ot, arm_stop, brk, cont, false) {
                    return false;
                }
                o.push_str("  }\n");
                self.sx_fell = true;
                return true;
            }
            o.push_str("  }");
            unwrap = true;
        } else {
            for k in 0..t.sw_len {
                if k == 0 {
                    self.w(o, dry, "  if (");
                } else {
                    self.w(o, dry, " else if (");
                }
                self.push_case_test(o, dry, isb, d, self.case_val(b, &t, k));
                self.w(o, dry, ") {\n");
                if !self.emit_region(o, b, cf, cf.succ(b, x, k), arm_stop, brk, cont, dry) {
                    return false;
                }
                if self.sx_fell {
                    fell = true;
                }
                self.w(o, dry, "  }");
            }
        }
        loop {
            if ot == arm_stop {
                self.w(o, dry, "\n");
                fell = true;
                break;
            }
            if !fell && t.sw_len == 1 && f == cfl::NONE {
                self.w(o, dry, "\n");
                *tail = ot;
                return true;
            }
            if !self.else_if_link(b, cf, ot, arm_stop, brk, cont) {
                if unwrap && !fell {
                    self.w(o, dry, "\n");
                    return self.emit_region(o, b, cf, ot, arm_stop, brk, cont, dry);
                }
                let else_mark = o.len();
                self.w(o, dry, " else {\n");
                let else_body = o.len();
                if !self.emit_region(o, b, cf, ot, arm_stop, brk, cont, dry) {
                    return false;
                }
                if self.sx_fell {
                    fell = true;
                }
                if !dry && self.sx_fell && o.len() == else_body {
                    o.truncate(else_mark);
                    o.push_str("\n");
                } else {
                    self.w(o, dry, "  }\n");
                }
                break;
            }
            self.sx_emitted.set(ot as usize, true);
            let lt = b.block(ot).term;
            d.clear();
            if !dry && !self.emit_operand(b, lt.a, d) {
                return false;
            }
            self.w(o, dry, " else if (");
            let lb = self.is_bool(b, b.operand(lt.a).ty);
            self.push_case_test(o, dry, lb, d, self.case_val(b, &lt, 0));
            self.w(o, dry, ") {\n");
            if !self.emit_region(o, b, cf, cf.succ(b, ot, 0), arm_stop, brk, cont, dry) {
                return false;
            }
            if self.sx_fell || *cf.follow.at(ot as usize) != cfl::NONE {
                fell = true;
            }
            self.w(o, dry, "  }");
            ot = cf.succ(b, ot, 1);
        }
        self.sx_fell = fell;
        return true;
    }

    fn emit_native_switch(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        x: u32,
        arm_stop: u32,
        brk: u32,
        cont: u32,
        dry: bool,
        d: &String,
    ) bool {
        let t = b.block(x).term;
        let ot = cf.succ(b, x, t.sw_len);
        self.w(o, dry, "  switch (");
        self.ws(o, dry, d);
        self.w(o, dry, ") {\n");
        let mut fell = false;
        for k in 0..t.sw_len {
            if !self.case_labels(o, dry, b, cf, x, k) {
                continue;
            }
            self.w(o, dry, " {\n");
            if !self.emit_region(o, b, cf, cf.succ(b, x, k), arm_stop, brk, cont, dry) {
                return false;
            }
            if self.sx_fell {
                self.w(o, dry, "  break;\n");
                fell = true;
            }
            self.w(o, dry, "  }\n");
        }
        self.w(o, dry, "  default: {\n");
        if !self.emit_region(o, b, cf, ot, arm_stop, brk, cont, dry) {
            return false;
        }
        if self.sx_fell {
            self.w(o, dry, "  break;\n");
            fell = true;
        }
        self.w(o, dry, "  }\n  }\n");
        self.sx_fell = fell;
        return true;
    }

    fn else_if_link(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow, ot: u32, stop: u32, brk: u32, cont: u32) bool {
        let t = b.block(ot).term;
        if t.kind != ir::TM_SWITCH || t.sw_len != 1 || *cf.preds.at(ot as usize) != 1 || ot == brk || ot == cont {
            return false;
        }
        let f = *cf.follow.at(ot as usize);
        let mut cs = cfl::NONE;
        return (f == cfl::NONE || f == stop) && !self.outer_break_target(cf, cont, ot) && !self.const_switch_succ(
            b,
            cf,
            ot,
            &mut cs,
        ) && self.block_output_empty(b, ot);
    }

    fn push_case_test_negated(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        t: &ir::Terminator,
        is_bool: bool,
        d: &String,
        value: i64,
    ) bool {
        if is_bool && value == 1 {
            if !self.emit_cond_negated(b, t.a, o) {
                return false;
            }
        } else if is_bool && value == 0 {
            CEmit::unwrap_parens(d, o);
        } else {
            o.push_str("(");
            o.push_string(d);
            o.push_str(") != ");
            o.push_i64(value);
        }
        return true;
    }

    fn counted_loop_step(
        self: &mut Self,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        h: u32,
        index_out: &mut u32,
        place: &mut u32,
        rvalue: &mut u32,
        step: &mut String,
    ) bool {
        let t = b.block(h).term;
        let cop = b.operand(t.a);
        if cop.kind != ir::OP_COPY && cop.kind != ir::OP_MOVE {
            return false;
        }
        let cp = b.place(cop.data);
        if cp.proj_len != 0 || *self.sx_inline.at(cp.base as usize) == ir::IR_NONE {
            return false;
        }
        let crv = b.rvalue(*self.sx_inline.at(cp.base as usize));
        if crv.kind != ir::RV_BINARY {
            return false;
        }
        let ct = crv.c as tt::TokenType;
        if ct != tt::TokenType::LessThan && ct != tt::TokenType::LessThanEqual && ct != tt::TokenType::GreaterThan && ct != tt::TokenType::GreaterThanEqual {
            return false;
        }
        let lo = b.operand(crv.a);
        if lo.kind != ir::OP_COPY && lo.kind != ir::OP_MOVE {
            return false;
        }
        let lp = b.place(lo.data);
        if lp.proj_len != 0 {
            return false;
        }
        let index = lp.base;
        if b.local(index).storage == ir::LS_STATIC_REF {
            return false;
        }
        let mut found = false;
        for pi in *cf.pred_start.at(h as usize)..*cf.pred_start.at((h + 1) as usize) {
            let bi = *cf.pred_list.at(pi as usize);
            if bi == h {
                continue;
            }
            let bb = b.block(bi);
            if bb.term.kind != ir::TM_GOTO {
                continue;
            }
            let mut si = bb.stmt_len;
            while si > 0 {
                si -= 1;
                let s = b.stmt(bb.stmt_start + si);
                if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
                    continue;
                }
                if s.kind != ir::ST_ASSIGN {
                    break;
                }
                let dp = b.place(s.place);
                let rv = b.rvalue(s.rvalue);
                if dp.proj_len != 0 || dp.base != index || rv.kind != ir::RV_BINARY || !self.op_is_bare_local(
                    b,
                    rv.a,
                    index,
                ) {
                    break;
                }
                let ot = rv.c as tt::TokenType;
                if ot != tt::TokenType::Plus && ot != tt::TokenType::Minus {
                    break;
                }
                let ro = b.operand(rv.b);
                if ro.kind != ir::OP_CONST {
                    break;
                }
                let c = b.constant(ro.data);
                if c.kind != ir::CK_INT || c.val != 1 {
                    break;
                }
                let ib = self.int_builtin(b, b.local(index).ty);
                if (int_signed(ib) || bt_is_unsigned(ib)) && !self.step_bounded(b, cf, h, &crv, ot, bb.stmt_start + si) {
                    break;
                }
                if found {
                    return false;
                }
                found = true;
                *index_out = index;
                *place = s.place;
                *rvalue = s.rvalue;
                self.lspell(index, step);
                step.push_str(mbe::if_s(ot == tt::TokenType::Plus, "++", "--"));
                break;
            }
        }
        return found;
    }

    fn step_bounded(
        self: &mut Self,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        h: u32,
        crv: &ir::Rvalue,
        ot: tt::TokenType,
        step: u32,
    ) bool {
        let ct = crv.c as tt::TokenType;
        if !(ct == tt::TokenType::LessThan && ot == tt::TokenType::Plus || ct == tt::TokenType::GreaterThan && ot == tt::TokenType::Minus) {
            return false;
        }
        let index = b.place(b.operand(crv.a).data).base as usize;
        if self.int_builtin(b, b.operand(crv.b).ty) != self.int_builtin(b, b.local(index as u32).ty) {
            return false;
        }
        if self.sx_addr[index] {
            return false;
        }
        self.wx_build(b);
        for k in self.wx_woff[index]..self.wx_woff[index + 1] {
            let si = self.wx_wst[k as usize];
            if si != step && CEmit::in_loop(cf, self.wx_sblk[si as usize], h) {
                return false;
            }
        }
        for k in self.wx_coff[index]..self.wx_coff[index + 1] {
            if CEmit::in_loop(cf, self.wx_cblk[k as usize], h) {
                return false;
            }
        }
        return true;
    }

    const fn in_loop(cf: &cfl::CFlow, x: u32, h: u32) bool {
        if x == ir::IR_NONE {
            return false;
        }
        let mut l = *cf.loop_of.at(x as usize);
        for _ in 0..cf.n {
            if l == h {
                return true;
            }
            if l == cfl::NONE {
                return false;
            }
            l = *cf.loop_parent.at(l as usize);
        }
        return false;
    }

    const fn place_uses_coal(self: &Self, b: &ir::CoreBody, p: u32, root: u32) bool {
        let pl = b.place(p);
        if *self.sx_coal.at(pl.base as usize) == root {
            return true;
        }
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP && self.op_uses_coal(b, pj.data, root) {
                return true;
            }
        }
        return false;
    }

    const fn op_uses_coal(self: &Self, b: &ir::CoreBody, opid: u32, root: u32) bool {
        if opid == ir::IR_NONE {
            return false;
        }
        let op = b.operand(opid);
        return op.kind != ir::OP_CONST && self.place_uses_coal(b, op.data, root);
    }

    const fn rvalue_uses_coal(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue, root: u32) bool {
        if ir::has_op_range(rv) {
            for i in 0..rv.b {
                if self.op_uses_coal(b, b.oper_arg((rv.a + i) as usize), root) {
                    return true;
                }
            }
            return false;
        }
        if rv.kind == ir::RV_INTRINSIC {
            return false;
        }
        if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            return self.op_uses_coal(b, rv.a, root) || self.op_uses_coal(b, rv.b, root);
        }
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            return self.op_uses_coal(b, rv.a, root);
        }
        if rv.kind == ir::RV_SLICE {
            return self.place_uses_coal(b, rv.a, root) || self.op_uses_coal(b, rv.b, root) || self.op_uses_coal(
                b,
                rv.item.node,
                root,
            );
        }
        return self.place_uses_coal(b, rv.a, root);
    }

    const fn local_used_outside_loop(self: &Self, b: &ir::CoreBody, cf: &cfl::CFlow, h: u32, index: u32, init_si: u32) bool {
        let root = *self.sx_coal.at(index as usize);
        for oi in 0..cf.order.len() {
            let bi = *cf.order.at(oi);
            if CEmit::in_loop(cf, bi, h) {
                continue;
            }
            let blk = b.block(bi);
            for k in 0..blk.stmt_len {
                let si = blk.stmt_start + k;
                if si == init_si {
                    continue;
                }
                let s = b.stmt(si);
                if s.kind == ir::ST_ASSIGN {
                    let rv = b.rvalue(s.rvalue);
                    if self.place_uses_coal(b, s.place, root) || self.rvalue_uses_coal(b, &rv, root) {
                        return true;
                    }
                }
            }
            let t = blk.term;
            if t.kind == ir::TM_SWITCH {
                if self.op_uses_coal(b, t.a, root) {
                    return true;
                }
            } else if t.kind == ir::TM_ASSERT {
                if self.op_uses_coal(b, t.a, root) {
                    return true;
                }
                for i in 0..t.args_len {
                    if self.op_uses_coal(b, b.oper_arg((t.args_start + i) as usize), root) {
                        return true;
                    }
                }
            } else if t.kind == ir::TM_CALL {
                if t.callee.node == NODE_NONE && self.op_uses_coal(b, t.a, root) {
                    return true;
                }
                for i in 0..t.args_len {
                    if self.op_uses_coal(b, b.oper_arg((t.args_start + i) as usize), root) {
                        return true;
                    }
                }
                for i in 0..t.dests_len {
                    if self.place_uses_coal(b, b.dest_arg((t.dests_start + i) as usize), root) {
                        return true;
                    }
                }
            } else if t.kind == ir::TM_DROP {
                if self.place_uses_coal(b, t.a, root) {
                    return true;
                }
                if t.args_len == 1 && *self.sx_coal.at(t.args_start as usize) == root {
                    return true;
                }
            } else if t.kind == ir::TM_RETURN && t.args_len != ir::RET_CANCEL {
                for r in 0..b.returns {
                    if *self.sx_coal.at(r as usize) == root {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    fn take_loop_init(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        h: u32,
        index: u32,
        init: &mut String,
    ) bool {
        let local = b.local(index);
        if local.dkind != ir::LK_FOR && local.dkind != ir::LK_NONE {
            return false;
        }
        if !*self.sx_fuse.at(index as usize) || !*self.sx_declared.at(index as usize) {
            return false;
        }
        let mut rid = ir::IR_NONE;
        let mut init_si = ir::IR_NONE;
        self.wx_build(b);
        for k in self.wx_woff[index as usize]..self.wx_woff[index as usize + 1] {
            let si = self.wx_wst[k as usize];
            let s = b.stmt(si);
            if b.place(s.place).proj_len != 0 {
                continue;
            }
            let rv = b.rvalue(s.rvalue);
            if rv.kind != ir::RV_USE {
                continue;
            }
            let op = b.operand(rv.a);
            if op.kind != ir::OP_CONST || b.constant(op.data).kind != ir::CK_INT || b.constant(op.data).val != 0 || rid != ir::IR_NONE {
                return false;
            }
            rid = s.rvalue;
            init_si = si;
        }
        if rid == ir::IR_NONE || self.local_used_outside_loop(b, cf, h, index, init_si) {
            return false;
        }
        let mut name = self.sget();
        self.lspell(index, &mut name);
        let okd = self.ty_c(b.module, local.ty, &name, init);
        self.sput(name);
        if !okd {
            return false;
        }
        init.push_str(" = ");
        if !self.emit_rvalue(b, rid, init) {
            return false;
        }
        let n = init.len() + 4;
        if o.len() < n {
            return false;
        }
        let start = o.len() - n;
        let tail = o.as_str().slice(start, o.len());
        if tail.slice(0, 2) != "  " || tail.slice(2, n - 2) != init.as_str() || tail.slice(n - 2, n) != ";\n" {
            return false;
        }
        o.truncate(start);
        return true;
    }

    fn do_loop_latch(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow, h: u32, out: &mut u32) bool {
        if b.block(h).term.kind != ir::TM_GOTO {
            return false;
        }
        let lf = *cf.loop_follow.at(h as usize);
        let mut found = cfl::NONE;
        for p in 0..cf.n {
            if !*cf.reach.at(p as usize) || *cf.loop_of.at(p as usize) != h {
                continue;
            }
            let t = b.block(p).term;
            if t.kind != ir::TM_SWITCH || t.sw_len != 1 || !self.block_output_empty(b, p) {
                continue;
            }
            let raw_case = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
            let case_t = *cf.thread.at(raw_case as usize);
            let other = *cf.thread.at(t.t0 as usize);
            if !(case_t == h && other == lf || case_t == lf && other == h) {
                continue;
            }
            if found != cfl::NONE {
                return false;
            }
            found = p;
        }
        *out = found;
        return found != cfl::NONE;
    }

    fn emit_loop(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow, h: u32, dry: bool) bool {
        self.sx_emitted.set(h as usize, true);
        if *self.sx_lbl.at(h as usize) {
            self.w(o, dry, "bb_");
            self.wu(o, dry, h);
            self.w(o, dry, ": ;\n");
        }
        let lf = *cf.loop_follow.at(h as usize);
        let blk = b.block(h);
        let t = blk.term;
        let mut latch = cfl::NONE;
        if self.do_loop_latch(b, cf, h, &mut latch) {
            self.sx_emitted.set(latch as usize, true);
            self.w(o, dry, "  do {\n");
            if !dry && !self.emit_block_content(o, b, h) {
                return false;
            }
            if !self.emit_region(o, b, cf, cf.succ(b, h, 0), latch, lf, latch, dry) {
                return false;
            }
            let lt = b.block(latch).term;
            let mut d = self.sget();
            if !dry && !self.emit_operand(b, lt.a, &mut d) {
                self.sput(d);
                return false;
            }
            self.w(o, dry, "  } while (");
            let raw_case = (b.switch_pair(lt.sw_start as usize) & 0xFFFFFFFFu64) as u32;
            let case_t = *cf.thread.at(raw_case as usize);
            let isb = self.is_bool(b, b.operand(lt.a).ty);
            let mut ok = true;
            if case_t == h {
                self.push_case_test(o, dry, isb, &d, self.case_val(b, &lt, 0));
            } else if !dry {
                ok = self.push_case_test_negated(o, b, &lt, isb, &d, self.case_val(b, &lt, 0));
            }
            self.sput(d);
            if !ok {
                return false;
            }
            self.w(o, dry, ");\n");
            return true;
        }
        if t.kind == ir::TM_SWITCH && t.sw_len == 1 && self.block_output_empty(b, h) {
            let body = cf.succ(b, h, 0);
            let exit_tgt = cf.succ(b, h, 1);
            if exit_tgt == lf && body != lf {
                let mut d = self.sget();
                if !dry && !self.emit_operand(b, t.a, &mut d) {
                    self.sput(d);
                    return false;
                }
                let isb = self.is_bool(b, b.operand(t.a).ty);
                let mut loop_index = ir::IR_NONE;
                let mut skip_place = ir::IR_NONE;
                let mut skip_rvalue = ir::IR_NONE;
                let mut step = self.sget();
                let counted = self.counted_loop_step(
                    b,
                    cf,
                    h,
                    &mut loop_index,
                    &mut skip_place,
                    &mut skip_rvalue,
                    &mut step,
                );
                let mut init = self.sget();
                let took_init = counted && !dry && self.take_loop_init(o, b, cf, h, loop_index, &mut init);
                if counted {
                    self.w(o, dry, "  for (");
                    if took_init {
                        self.ws(o, dry, &init);
                    }
                    self.w(o, dry, "; ");
                } else {
                    self.w(o, dry, "  while (");
                }
                self.push_case_test(o, dry, isb, &d, self.case_val(b, &t, 0));
                if counted {
                    self.w(o, dry, "; ");
                    self.ws(o, dry, &step);
                }
                self.w(o, dry, ") {\n");
                self.sput(d);
                self.sput(step);
                self.sput(init);
                let old_place = self.sx_skip_place;
                let old_rvalue = self.sx_skip_rvalue;
                if counted {
                    self.sx_skip_place = skip_place;
                    self.sx_skip_rvalue = skip_rvalue;
                }
                let body_ok = self.emit_region(o, b, cf, body, h, lf, h, dry);
                self.sx_skip_place = old_place;
                self.sx_skip_rvalue = old_rvalue;
                if !body_ok {
                    return false;
                }
                self.w(o, dry, "  }\n");
                return true;
            }
        }
        self.w(o, dry, "  while (1) {\n");
        if !dry && !self.emit_block_content(o, b, h) {
            return false;
        }
        if t.kind == ir::TM_SWITCH && t.sw_len == 1 {
            let mut d = self.sget();
            if !dry && !self.emit_operand(b, t.a, &mut d) {
                self.sput(d);
                return false;
            }
            let isb = self.is_bool(b, b.operand(t.a).ty);
            self.w(o, dry, "  if (");
            self.push_case_test(o, dry, isb, &d, self.case_val(b, &t, 0));
            self.sput(d);
            self.w(o, dry, ") {\n");
            if !self.emit_region(o, b, cf, cf.succ(b, h, 0), h, lf, h, dry) {
                return false;
            }
            self.w(o, dry, "  }");
            let exit_tgt = cf.succ(b, h, 1);
            if exit_tgt == lf {
                self.w(o, dry, " else {\n  break;\n  }\n");
            } else {
                self.w(o, dry, " else {\n");
                if !self.emit_region(o, b, cf, exit_tgt, h, lf, h, dry) {
                    return false;
                }
                self.w(o, dry, "  }\n");
            }
        } else if t.kind == ir::TM_SWITCH {
            let mut tail = cfl::NONE;
            if !self.emit_branch(o, b, cf, h, cfl::NONE, h, lf, h, dry, &mut tail) {
                return false;
            }
            if tail != cfl::NONE && !self.emit_region(o, b, cf, tail, h, lf, h, dry) {
                return false;
            }
        } else if t.kind != ir::TM_RETURN && t.kind != ir::TM_UNREACHABLE {
            if !self.emit_region(o, b, cf, cf.succ(b, h, 0), h, lf, h, dry) {
                return false;
            }
        }
        self.w(o, dry, "  }\n");
        return true;
    }

    pub(package) fn emit_closure(
        self: &mut Self,
        b: &ir::CoreBody,
        cm: ModuleId,
        cnode: NodeId,
        sym: str,
        env_out: &mut String,
    ) bool {
        self.fn_attrs.truncate(0);
        self.fs = self.p().features;
        self.err = "";
        if !self.spells(b.module) {
            if self.lir_on(b.module) {
                self.lir_body(b, sym, cm, cnode, false);
            }
            self.pr.count(prb::C_BODIES, 1);
            return true;
        }
        self.arr_ret = false;
        self.cur_tail_call = b.owner.node != NODE_NONE && self.p().module_ast_const(b.owner.module).attr_of(
            b.owner.node,
            AttrKind::ATTR_TAIL_CALL,
        ) != null;
        let mark = self.out.len();
        let pm = self.pr.start();
        let d0 = self.pr.ns[prb::P_DECL];
        let a0 = self.pr.an[prb::P_DECL];
        let b0 = self.pr.ab[prb::P_DECL];
        let ok = self.emit_closure_inner(b, cm, cnode, sym, env_out);
        self.pr.stop_less(prb::P_RENDER, pm, prb::P_DECL, d0, a0, b0);
        if ok && self.lir_on(b.module) {
            self.lir_body(b, sym, cm, cnode, false);
        }
        if ok && self.ct_only(b) {
            self.lir_body(b, sym, cm, cnode, false);
            self.declare_only(mark);
        }
        self.cap_base = 0;
        self.cap_on = false;
        self.cap_mut = 0;
        self.cap_pool.clear();
        self.cap_off.clear();
        self.cap_len.clear();
        return self.close_body(b, mark, ok);
    }

    fn env_written(self: &mut Self, b: &ir::CoreBody, ncaps: u32) bool {
        for si in 0..b.stmts_len() {
            let st = b.stmt(si as u32);
            if st.kind != ir::ST_ASSIGN || st.place == ir::IR_NONE {
                continue;
            }
            if self.env_place(b, st.place, ncaps) {
                return true;
            }
            let rv = b.rvalue(st.rvalue);
            let mut wp = ir::IR_NONE;
            if (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR) && rv.b == 1 || rv.kind == ir::RV_SLICE && self.is_view_mut(
                b,
                rv.target,
            ) {
                wp = rv.a;
            } else if rv.kind == ir::RV_USE && rv.b == 2 {
                let op = b.operand(rv.a);
                if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                    wp = op.data;
                }
            }
            if wp != ir::IR_NONE && self.env_place(b, wp, ncaps) {
                return true;
            }
        }
        for bi in 0..b.blocks_len() {
            let tm = b.block(bi as u32).term;
            if tm.kind != ir::TM_CALL {
                continue;
            }
            for d in 0..tm.dests_len {
                let dp = b.dest_arg((tm.dests_start + d) as usize);
                if dp != ir::IR_NONE && self.env_place(b, dp, ncaps) {
                    return true;
                }
            }
            for j in 0..pick(tm.callee.node != NODE_NONE, tm.args_len, 0) {
                let op = b.operand(b.oper_arg((tm.args_start + j) as usize));
                if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || !self.env_place(b, op.data, ncaps) {
                    continue;
                }
                let pty = self.param_decl_ty(tm.callee, j);
                if pty == TYPE_NONE {
                    continue;
                }
                let py = *self.p().module_ast_const(tm.callee.module).type_at(pty);
                if py.kind == TypeKind::TYPE_REFERENCE && py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                    return true;
                }
            }
        }
        return false;
    }

    fn env_place(self: &mut Self, b: &ir::CoreBody, pl: ir::PlaceId, ncaps: u32) bool {
        let p = b.place(pl);
        if p.base < self.cap_base || p.base >= self.cap_base + ncaps || (self.cap_mut >> (p.base - self.cap_base) as u64 & 1u64) != 0 {
            return false;
        }
        for i in 0..p.proj_len {
            if b.proj(p.proj_start + i).kind == ir::PJ_DEREF {
                return false;
            }
        }
        return !self.erased(b, b.local(p.base).ty);
    }

    // Emit a closure's environment struct (into `env_out`), static call thunk under `sym`, and
    // optional drop glue for owned captures in `ClosureFact` of `(cm, cnode)`.
    fn emit_closure_inner(
        self: &mut Self,
        b: &ir::CoreBody,
        cm: ModuleId,
        cnode: NodeId,
        sym: str,
        env_out: &mut String,
    ) bool {
        let ca = self.p().module_ast_const(cm);
        let cf = *ca.closure_fact_ref(cnode).unwrap();
        let caps = ca.caps_slice(&cf);
        let np = cf.nparams;
        let ncaps = cf.ncaps;
        if b.args != np + ncaps {
            return self.fail("closure-args");
        }
        self.cap_base = b.returns + np;
        self.cap_on = ncaps != 0;
        self.cap_mut = cf.mut_caps | cf.ref_caps;
        let dm = self.pr.start();
        self.setup_locals(b);
        self.pr.stop(prb::P_DECL, dm);
        for k in 0..ncaps {
            let csp = caps[k as usize].name;
            if csp.end <= csp.start {
                return self.fail("closure-cap-name");
            }
            let off = self.cap_pool.len();
            self.mg.ident(cm, csp, &mut self.cap_pool);
            self.cap_off.push(off as u32);
            self.cap_len.push((self.cap_pool.len() - off) as u32);
        }
        let mut env_pre = false;
        let mut eh0: u64 = 0;
        if ncaps != 0 {
            let mut enm = String::from_str(sym);
            enm.push_str("_env");
            let eh = fnv(&enm);
            env_pre = self.env_skipped(&eh);
            if !env_pre {
                self.env_skip.insert(eh, 1);
                self.env_hashes.push(eh);
            }
            eh0 = eh;
        }
        if ncaps != 0 && !env_pre {
            self.env_fwd.push_str("typedef struct ");
            self.env_fwd.push_str(sym);
            self.env_fwd.push_str("_env ");
            self.env_fwd.push_str(sym);
            self.env_fwd.push_str("_env;\n");
            env_out.push_str("struct ");
            env_out.push_str(sym);
            env_out.push_str("_env { ");
            let mut cmat9: usize = 0;
            for k in 0..ncaps {
                let l = (self.cap_base + k) as usize;
                if self.erased(b, b.local(l as u32).ty) {
                    continue;
                }
                cmat9 += 1;
                let cs = (*self.cap_off.at(k as usize)) as usize;
                let cname = self.cap_pool.as_str().slice(cs, cs + (*self.cap_len.at(k as usize)) as usize);
                if !self.mg.env_field(b.module, b.local(l as u32).ty, cname, &cf, k, env_out) {
                    return self.fail("closure-cap-ty");
                }
                env_out.push_str("; ");
            }
            if cmat9 == 0 {
                env_out.push_str("unsigned char _sc_zenv; ");
            }
            env_out.push_str("};\n");
            if self.sh_on {
                self.sh_env_k.push(eh0);
                self.sh_env_e.push(self.env_fwd.len() as u32);
            }
        }
        let mut rty = TYPE_NONE;
        if b.returns == 1 {
            rty = b.local(0).ty;
        }
        if rty != TYPE_NONE && self.erased(b, rty) {
            rty = TYPE_NONE;
        }
        let hmark = self.out.len();
        let mut out = replace(&mut self.out, String::new());
        self.arr_ret = rty != TYPE_NONE && self.arr_n(b, rty) > 0;
        let ok0 = if b.returns > 1 || self.arr_ret {
            let mut tys = Vector::<TypeId>::new();
            for r in 0..b.returns {
                tys.push(b.local(r).ty);
            }
            self.mret.truncate(0);
            let okp = self.mg.ret_pack(b.module, &tys, &mut self.mret);
            out.push_string(&self.mret);
            okp
        } else {
            self.ret_c(b.module, rty, "", &mut out)
        };
        self.out = out;
        let hdecl = self.out.len() + 1;
        if ok0 {
            self.out.push_str(" ");
            self.out.push_str(sym);
            self.out.push_str("(");
            if ncaps != 0 {
                self.mg.need_name(eh0, true);
                if !self.env_written(b, ncaps) {
                    self.out.push_str("const ");
                }
                self.out.push_str(sym);
                self.out.push_str("_env *const __env");
            }
        }

        if !ok0 {
            return false;
        }
        let mut np9: u32 = 0;
        let mut arrcp = Vector::<u32>::new();
        for i in 0..np {
            let l = (b.returns + i) as usize;
            if self.erased(b, b.local(l as u32).ty) {
                continue;
            }
            if np9 != 0 || ncaps != 0 {
                self.out.push_str(", ");
            }
            np9 += 1;
            let mut nm = self.sget();
            self.lspell(l as u32, &mut nm);
            if self.arr_n(b, b.local(l as u32).ty) > 0 || self.c128_of(b, b.local(l as u32).ty) != 0 {
                nm.clear();
                ap_name(l as u32, &mut nm);
                arrcp.push(l as u32);
            }
            let mut out = replace(&mut self.out, String::new());
            let ok = self.param_c(b.module, b.local(l as u32).ty, &nm, &mut out);
            self.out = out;
            self.sput(nm);
            if !ok {
                return false;
            }
        }
        if np9 == 0 && ncaps == 0 {
            self.out.push_str("void");
        }
        self.out.push_str(")");
        let mut out2 = replace(&mut self.out, String::new());
        let okd = self.fn_decl(b.module, pick(self.arr_ret, TYPE_NONE, rty), hmark, hdecl, &mut out2);
        self.out = out2;
        if !okd {
            return false;
        }
        self.out.push_str(" {\n");
        if !self.arr_param_copies(b, &arrcp) {
            return false;
        }
        return self.emit_body_core(b);
    }
}
