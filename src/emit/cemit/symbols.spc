// Mangled callee symbol memoization, `@target_feature` dispatch cloning, interface/keyed dispatch,
// demand/static/reflection replay, blocking wrappers, and extern prototype collection.
import emit::cemit::core as *;
import emit::cemit::dyn_glue as *;
import ast::ast as *;
import emit::mangle as mbe;
import emit::probe as prb;
import ir::core as ir;
import lexer::token_type as tt;
import emit::simd_plan as sp;
import ir::cpu_features as cf;
import ir::inline as inl;
import target::table as tgt;
import lir::lower as lw;
import lir::config as lcfg;
import emit::rt_h as rth;
import build_system::ext as ext;

extend CEmit {
    pub(module) fn split_callee(self: &mut Self, callee: DefId) bool {
        if self.no_split || self.mg.macro_on || callee.node == NODE_NONE || self.blocking_callee(callee) {
            return false;
        }
        let mut c = callee;
        if self.mg.in_interface(callee.module, callee.node) != NODE_NONE && self.mg.last_method_def.node != NODE_NONE {
            c = self.mg.last_method_def;
        }
        let ca = self.p().module_ast_const(c.module);
        let fnn = ca.at_const(c.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || ca.ext(c.node).function.is_extern() || ca.ext(c.node).function.is_variadic() || ca.ext(
            c.node,
        ).function.body == NODE_NONE || self.ct_def(c.module, c) {
            return false;
        }
        return ca.attr_of(c.node, AttrKind::ATTR_SIMD_IMPL) == null;
    }

    pub(module) fn split_arg(self: &mut Self, b: &ir::CoreBody, callee0: DefId, i: u32, opid: ir::OperandId) bool {
        if !self.is_view_mut(b, b.operand(opid).ty) {
            return false;
        }
        let mut callee = callee0;
        if self.mg.in_interface(callee0.module, callee0.node) != NODE_NONE && self.mg.last_method_def.node != NODE_NONE {
            callee = self.mg.last_method_def;
        }
        return self.param_by_value(callee, i, false);
    }

    pub(module) fn rec_demand(self: &mut Self, d9: &Demand, gate: u64, dom: u8) {
        if !self.mg.rec_on {
            return;
        }
        if dom != 0 && !self.mg.rec_dup_once(gate ^ 6) {
            return;
        }
        let mut ev = mbe::RecEv::blank(mbe::RK_DEMAND);
        ev.h = gate;
        ev.a = dom;
        ev.b = d9.def.module;
        ev.c = d9.def.node;
        ev.s1 = d9.sym.clone();
        ev.s2 = d9.sfx.clone();
        ev.subs = mbe::subs_copy(&d9.subs);
        if !cf::is_empty(d9.fs) {
            for w in d9.fs.w {
                ev.xs.push(w as u32);
                ev.xs.push((w >> 32) as u32);
            }
        }
        self.mg.rec.push(ev);
    }

    /// Replay a recorded module side-effect event from an incremental cache hit into `self`.
    pub(package) fn tuc_replay(self: &mut Self, ev: &mbe::RecEv) {
        if ev.kind == mbe::RK_DEMAND {
            if ev.a == 1 {
                if self.demand_seen.contains(&ev.h) {
                    return;
                }
                self.demand_seen.insert(ev.h);
            } else if ev.a == 2 {
                let hit = self.glue_seen.contains(&ev.h);
                if hit {
                    return;
                }
                self.glue_seen.insert(ev.h);
            }
            let snap = mbe::subs_copy(&ev.subs);
            let mut fs = cf::CpuFeatureSet { w: [0, 0] };
            if ev.xs.len() == 4 {
                fs.w = [ev.xs[0] as u64 | ev.xs[1] as u64 << 32, ev.xs[2] as u64 | ev.xs[3] as u64 << 32];
            }
            self.demand.push(
                Demand {
                    def: DefId { module: ev.b as ModuleId, node: ev.c },
                    sym: ev.s1.clone(),
                    subs: snap,
                    sfx: ev.s2.clone(),
                    fs: fs,
                },
            );
            return;
        }
        if ev.kind == mbe::RK_GLUE {
            let hit = self.glue_seen.contains(&ev.h);
            if hit {
                return;
            }
            self.glue_seen.insert(ev.h);
            let ge = GlueEnv { subs: mbe::subs_copy(&ev.subs) };
            self.glue_envs.push(ge);
            self.glue.push(
                StatRef {
                    em: ev.a as ModuleId,
                    def: DefId { module: 0, node: NODE_NONE },
                    sym: ev.s1.clone(),
                    ty: ev.d,
                    args: Vector::<mbe::MSub>::new(),
                },
            );
            return;
        }
        if ev.kind == mbe::RK_STAT {
            let _ = self.stat_demand(
                ev.h,
                ev.a as ModuleId,
                DefId { module: ev.b as ModuleId, node: ev.c },
                ev.d,
                &ev.s1,
                &ev.subs,
            );
            return;
        }
        if ev.kind == mbe::RK_EXT {
            let hit = self.extern_seen.contains(&ev.h);
            if hit {
                return;
            }
            self.extern_seen.insert(ev.h);
            self.extern_protos.push_string(&ev.s1);
            return;
        }
        if ev.kind == mbe::RK_DYNREQ {
            let _ = self.dyn_request(ev.a as ModuleId, ev.b);
            return;
        }
        if ev.kind == mbe::RK_DYNTAB {
            let mut pair9 = String::new();
            let mut am9: ModuleId = 0;
            let mut at9 = TYPE_NONE;
            if ev.subs.len() != 0 {
                am9 = ev.subs.at(0).am;
                at9 = ev.subs.at(0).at;
            }
            let _ = self.dyn_pair(ev.a as ModuleId, ev.b, ev.c as ModuleId, ev.d, ev.h != 0, am9, at9, &mut pair9);
            return;
        }
        if ev.kind == mbe::RK_TI {
            let mut mg9 = String::new();
            if !self.mg.type_m(ev.a as ModuleId, ev.b, &mut mg9) {
                return;
            }
            let mut sym = String::from_str("__sc_ti__");
            sym.push_string(&mg9);
            let h = fnv(&sym);
            let hit = self.ti_seen.contains(&h);
            if hit {
                return;
            }
            self.ti_seen.insert(h);
            self.ti_reqs.push(
                StatRef {
                    em: ev.a as ModuleId,
                    def: DefId { module: 0, node: NODE_NONE },
                    sym: sym,
                    ty: ev.b,
                    args: Vector::<mbe::MSub>::new(),
                },
            );
            return;
        }
        if ev.kind == mbe::RK_CA {
            if ev.xs.len() == 0 {
                return;
            }
            let h = fnv(&ev.s1);
            if self.ca_seen.contains(&h) {
                return;
            }
            self.ca_seen.insert(h);
            self.ca_reqs.push(
                CustomAttrReq {
                    em: ev.a as ModuleId,
                    def: DefId { module: ev.b as ModuleId, node: ev.c },
                    attr_ty: ev.xs[0],
                    res_ty: ev.d,
                    mode: ev.h as u8,
                    sym: ev.s1.clone(),
                },
            );
            return;
        }
        if ev.kind == mbe::RK_BLK {
            let _ = self.blk_wrapper(DefId { module: ev.a as ModuleId, node: ev.b });
            return;
        }
        if ev.kind == mbe::RK_AGG {
            self.mg.tuc_replay_agg(ev);
            return;
        }
        if ev.kind == mbe::RK_WRAP {
            self.mg.wrap_take(mbe::WrapReq { h: ev.h, elem: ev.s1.clone(), body: ev.s2.clone() });
            return;
        }
        if ev.kind == mbe::RK_PACK {
            self.mg.pack_take(mbe::WrapReq { h: ev.h, elem: ev.s1.clone(), body: ev.s2.clone() });
            return;
        }
        if ev.kind == mbe::RK_MDYN {
            self.mg.dyn_reqs.push(mbe::DynReq { pm: ev.a as ModuleId, t: ev.b });
            return;
        }
        if ev.kind == mbe::RK_EDEF {
            self.env_skip.insert(ev.h, 1);
            self.env_hashes.push(ev.h);
            return;
        }
        if ev.kind == mbe::RK_ZST {
            let mut sc9 = String::new();
            self.sentinel(ev.a, &mut sc9);
            return;
        }
    }

    pub(package) fn lir_stat_need(self: &mut Self, em: ModuleId, item: DefId, ty: TypeId, sym: str) bool {
        if !self.p().native || self.mg.is_zst(em, ty) {
            return true;
        }
        let h = self.stat_key(fnv(sym), item);
        if self.mg.rec_on && self.mg.rec_dup_once(h ^ 8) {
            let mut ev = mbe::RecEv::blank(mbe::RK_STAT);
            ev.h = h;
            ev.a = em;
            ev.b = item.module;
            ev.c = item.node;
            ev.d = ty;
            ev.s1.push_str(sym);
            self.mg.rec.push(ev);
        }
        let none = Vector::<mbe::MSub>::new();
        return self.stat_demand(h, em, item, ty, sym, &none);
    }

    pub(package) fn ti_need(self: &mut Self, rm: ModuleId, rt: TypeId, dst: &mut String) bool {
        let mut sym = self.sget();
        sym.push_str("__sc_ti__");
        if !self.mg.type_m(rm, rt, &mut sym) {
            self.sput(sym);
            return false;
        }
        let od9 = self.mg.owner_dep(rm, rt);
        self.mg.mark_used(
            if od9 >= 0 {
                od9 as ModuleId
            } else {
                self.p().core_module
            },
        );
        let h = fnv(&sym);
        let fresh = !self.ti_seen.contains(&h);
        let mut gt = rt;
        if !self.mg.ground(rm, rt, rm, &mut gt) {
            gt = rt;
        }
        if self.mg.rec_on && self.mg.rec_dup_once(h ^ 12) {
            let mut ev = mbe::RecEv::blank(mbe::RK_TI);
            ev.a = rm;
            ev.b = gt;
            self.mg.rec.push(ev);
        }
        if fresh {
            self.ti_seen.insert(h);
            self.ti_reqs.push(
                StatRef {
                    em: rm,
                    def: DefId { module: 0, node: NODE_NONE },
                    sym: sym.clone(),
                    ty: gt,
                    args: Vector::<mbe::MSub>::new(),
                },
            );
            if self.sh_on {
                self.sh_ti_k.push(h);
                self.sh_ti_v.push(self.ti_reqs.len() as u32);
            }
        }
        dst.push_string(&sym);
        self.sput(sym);
        return true;
    }

    pub(package) fn ca_need(
        self: &mut Self,
        em: ModuleId,
        target: DefId,
        attr_ty: TypeId,
        res_ty: TypeId,
        mode: u8,
        dst: &mut String,
    ) bool {
        let mut gt_at = attr_ty;
        if !self.mg.ground(em, attr_ty, em, &mut gt_at) {
            gt_at = attr_ty;
        }
        let mut gt_rt = res_ty;
        if !self.mg.ground(em, res_ty, em, &mut gt_rt) {
            gt_rt = res_ty;
        }
        let mut sym = self.sget();
        if mode == 0 {
            sym.push_str("__sc_ca__");
        } else if mode == 1 {
            sym.push_str("__sc_cas__");
        } else if mode == 2 {
            sym.push_str("__sc_ann__");
        } else {
            sym.push_str("__sc_annf__");
        }
        if mode == 0 || mode == 1 {
            if target.node != NODE_NONE {
                self.mg.modpfx(target.module, &mut sym);
                sym.push_u64(target.node);
            } else {
                sym.push_str("none");
            }
            sym.push_str("__");
        }
        if !self.mg.type_m(em, gt_at, &mut sym) {
            self.sput(sym);
            return false;
        }
        if mode == 3 {
            sym.push_str("__");
            if !self.mg.type_m(em, gt_rt, &mut sym) {
                self.sput(sym);
                return false;
            }
        }
        let own = if target.node != NODE_NONE {
            target.module
        } else {
            em
        };
        self.mg.mark_used(own);
        let h = fnv(&sym);
        let fresh = !self.ca_seen.contains(&h);
        if self.mg.rec_on && self.mg.rec_dup_once(h ^ 24) {
            let mut ev = mbe::RecEv::blank(mbe::RK_CA);
            ev.a = em;
            ev.b = target.module;
            ev.c = target.node;
            ev.d = gt_rt;
            ev.h = mode;
            ev.xs.push(gt_at);
            ev.s1.push_string(&sym);
            self.mg.rec.push(ev);
        }
        if fresh {
            self.ca_seen.insert(h);
            self.ca_reqs.push(
                CustomAttrReq { em: em, def: target, attr_ty: gt_at, res_ty: gt_rt, mode: mode, sym: sym.clone() },
            );
            if self.sh_on {
                self.sh_ca_k.push(h);
                self.sh_ca_v.push(self.ca_reqs.len() as u32);
            }
        }
        dst.push_string(&sym);
        self.sput(sym);
        return true;
    }

    pub(module) fn stat_demand(
        self: &mut Self,
        h: u64,
        em: ModuleId,
        item: DefId,
        ty: TypeId,
        sym: str,
        args: &Vector<mbe::MSub>,
    ) bool {
        if self.stat_seen.contains(&h) {
            return true;
        }
        self.stat_seen.insert(h);
        let hdr_owned = self.header_owned(item);
        if hdr_owned && self.is_tls(item) {
            let mut sd = String::new();
            if !self.tls_accessor(em, ty, sym, &mut sd) {
                return false;
            }
            self.stat_decls.push_string(&sd);
            self.stat_end.push(self.stat_decls.len() as u32);
            self.stat_items.push(
                StatRef { em: em, def: item, sym: String::from_str(sym), ty: ty, args: mbe::subs_copy(args) },
            );
        }
        if !hdr_owned {
            let mut sd = String::from_str("extern ");
            self.stat_specs(item, em, ty, &mut sd);
            if !self.ty_c(em, ty, sym, &mut sd) {
                return false;
            }
            sd.push_str(";\n");
            if self.is_tls(item) && !self.tls_accessor(em, ty, sym, &mut sd) {
                return false;
            }
            self.stat_decls.push_string(&sd);
            self.stat_end.push(self.stat_decls.len() as u32);
            self.stat_items.push(
                StatRef { em: em, def: item, sym: String::from_str(sym), ty: ty, args: mbe::subs_copy(args) },
            );
        }
        if self.sh_on {
            self.sh_stat_k.push(h);
            self.sh_stat_v.push(self.stat_items.len() as u32);
        }
        return true;
    }

    fn header_owned(self: &Self, item: DefId) bool {
        let idn = self.p().module_ast_const(item.module).at_const(item.node);
        return idn.kind == NodeKind::NODE_CONST && idn.as_const_def().is_extern && self.ext_backs(
            &skey_mix(0, item.module as u64 << 32 | item.node as u64),
        );
    }

    pub(module) fn stat_key(self: &Self, h: u64, item: DefId) u64 {
        let idn = self.p().module_ast_const(item.module).at_const(item.node);
        if idn.kind == NodeKind::NODE_CONST && idn.as_const_def().is_extern {
            return h ^ 0x9e3779b97f4a7c15;
        }
        return h;
    }

    pub(package) fn is_tls(self: &Self, item: DefId) bool {
        return item.node != NODE_NONE && self.p().module_ast_const(item.module).attr_of(
            item.node,
            AttrKind::ATTR_THREAD_LOCAL,
        ) != null;
    }

    fn tls_accessor(self: &mut Self, em: ModuleId, ty: TypeId, sym: str, out: &mut String) bool {
        out.format_into("#ifndef {}__tls_d\n#define {}__tls_d\nstatic __attribute__((noinline, unused)) ", sym, sym);
        let mut d = String::from_str("(*");
        d.push_str(sym);
        d.push_str("__tls(void))");
        if !self.ty_c(em, ty, &d, out) {
            return false;
        }
        out.format_into(" {\n  __asm__ volatile(\"\" ::: \"memory\");\n  return &{};\n}\n#endif\n", sym);
        return true;
    }

    pub(package) fn stat_specs(self: &mut Self, item: DefId, em: ModuleId, ty: TypeId, out: &mut String) {
        let a = self.p().module_ast_const(item.module);
        if a.attr_of(item.node, AttrKind::ATTR_THREAD_LOCAL) != null {
            out.push_str("_Thread_local ");
        }
        if let Some(at) = a.attr_ref(item.node, AttrKind::ATTR_ALIGN) {
            let mut v = at.arg as u64;
            if at.expr {
                let av = a.attr_value(item.node, AttrKind::ATTR_ALIGN);
                assert(av.ok, "the checker folds every '@align' argument of an emitted static");
                v = av.v;
            }
            let l = self.mg.layout_sub(em, ty);
            assert(l.ok, "a static's type lays out");
            if v > l.align {
                out.format_into("_Alignas({}) ", v);
            }
        }
        if self.stat_ro(item, em, ty) {
            out.push_str("const ");
        }
    }

    pub(package) fn stat_ro(self: &Self, item: DefId, em: ModuleId, ty: TypeId) bool {
        let cd = self.p().module_ast_const(item.module).at_const(item.node);
        if cd.kind != NodeKind::NODE_CONST || cd.as_const_def().is_static_mut || cd.as_const_def().is_extern {
            return false;
        }
        let ea = self.p().module_ast_const(em);
        let mut t = ty;
        while ea.type_at(t).kind == TypeKind::TYPE_ARRAY {
            t = ea.type_at(t).as_data.arr.elem;
        }
        let y = *ea.type_at(t);
        if y.kind == TypeKind::TYPE_BUILTIN {
            return y.builtin() != BuiltinType::BT_VOID && y.builtin() != BuiltinType::BT_VALIST;
        }
        if y.kind == TypeKind::TYPE_ENUM {
            return !self.p().module_ast_const(y.module).enum_has_payload(y.as_data.decl);
        }
        return self.is_str_ty(em, t);
    }

    pub(package) fn assoc_const_ref(self: &mut Self, b: &ir::CoreBody, c: &ir::Constant, dst: &mut String) bool {
        let tgt = self.mg.method_target(c.item.module, c.item.node);
        let n = c.targ_len();
        if n > 8 {
            return self.fail("assoc-const-inst");
        }
        let ta = self.p().module_ast_const(tgt.module);
        let tg = if tgt.node != NODE_NONE {
            ta.ext(tgt.node).aggregate.generics
        } else {
            NodeList { start: 0, len: 0 }
        };
        let mut rit = TyInstance { module: tgt.module, decl: tgt.node, n: n as u8 };
        let mut args = Vector::<mbe::MSub>::new();
        for k in 0..n {
            let t0 = b.targ_pool[(c.targ_start() + k) as usize];
            let y0 = *self.p().module_ast_const(b.module).type_at(t0);
            let mut at = TYPE_NONE;
            let local_ok = tgt.node == NODE_NONE && y0.kind == TypeKind::TYPE_GENERIC;
            if !local_ok && k >= tg.len || !self.mg.ground(b.module, t0, b.module, &mut at) {
                return self.fail("assoc-const-targ");
            }
            rit.args[k as usize] = at;
            let mut sb = mbe::MSub { pm: y0.module, pnode: y0.as_data.decl, am: b.module, at: at, lim: 0 };
            if !local_ok {
                sb.pm = tgt.module;
                sb.pnode = ta.list(tg)[k as usize];
            }
            args.push(sb);
        }
        let d0 = dst.len();
        if tgt.node == NODE_NONE {
            if !self.mg.const_sym(c.item.module, c.item.node, dst) || !self.mg.args_m(b.module, &rit, n as u8, dst) {
                return self.fail("assoc-const-inst");
            }
        } else {
            self.mg.modpfx(c.item.module, dst);
            if !self.mg.inst_name(b.module, &rit, dst) {
                return self.fail("assoc-const-inst");
            }
            dst.push_str("__");
            let ca = self.p().module_ast_const(c.item.module);
            self.mg.ident(
                c.item.module,
                ca.at_const(ca.at_const(c.item.node).as_data.const_def.name).as_data.name.text,
                dst,
            );
        }
        let tm = b.module;
        let mut tt = TYPE_NONE;
        if !self.mg.ground(b.module, c.ty, tm, &mut tt) {
            return self.fail("assoc-const-type");
        }
        if !self.collect_demand || self.mg.is_zst(tm, tt) {
            return true;
        }
        let mut sym = self.sget();
        sym.push_str(dst.as_str().slice(d0, dst.len()));
        let h = self.stat_key(fnv(&sym), c.item);
        if self.mg.rec_on && self.mg.rec_dup_once(h ^ 8) {
            let mut ev = mbe::RecEv::blank(mbe::RK_STAT);
            ev.h = h;
            ev.a = tm;
            ev.b = c.item.module;
            ev.c = c.item.node;
            ev.d = tt;
            ev.s1.push_string(&sym);
            ev.subs = mbe::subs_copy(&args);
            self.mg.rec.push(ev);
        }
        let ok = self.stat_demand(h, tm, c.item, tt, &sym, &args);
        self.sput(sym);
        return ok || self.fail("static-sym");
    }

    pub(package) fn stat_item(self: &mut Self, item: DefId) bool {
        let ty = self.p().module_ast_const(item.module).type_of(item.node);
        if ty == TYPE_NONE || self.mg.method_target(item.module, item.node).node != NODE_NONE || self.mg.is_zst(
            item.module,
            ty,
        ) {
            return false;
        }
        let mut sym = String::new();
        let _ = self.mg.const_sym(item.module, item.node, &mut sym);
        let none = Vector::<mbe::MSub>::new();
        return self.stat_demand(self.stat_key(fnv(&sym), item), item.module, item, ty, &sym, &none);
    }

    fn demand_impl_in(self: &mut Self, rm6: ModuleId, rt6: TypeId, sym: &String, has_tg: bool, tg: IfTargs) {
        let idef = self.mg.last_method_def;
        if !self.collect_demand || idef.node == NODE_NONE || !has_tg && !self.mg.in_generic_extend(
            idef.module,
            idef.node,
        ) {
            return;
        }
        let mut rit = TyInstance {};
        let has_rit = self.p().module_ast_const(rm6).targs_of(rt6, &mut rit);
        if !has_tg && !has_rit {
            return;
        }
        let ia = self.p().module_ast_const(idef.module);
        let ifd = ia.at_const(idef.node);
        if ifd.kind != NodeKind::NODE_FUNCTION || ia.ext(idef.node).function.is_extern() || ia.ext(idef.node).function.body == NODE_NONE {
            return;
        }
        if !self.mg.rec_on {
            let dk0 = def_fp(idef);
            let k0 = if has_tg {
                skey_mix(4, skey_mix(dk0, fnv(sym.as_str())))
            } else {
                skey_mix(2, self.env_fp(dk0, rm6, &rit, true))
            };
            if self.demand_seen.contains(&k0) {
                return;
            }
            self.demand_seen.insert(k0);
        }
        let mut snap = mbe::subs_copy(&self.mg.subs);
        let env = snap.len() as u32;
        let mut sfx = String::new();
        if has_rit && (!has_tg || self.mg.in_generic_extend(idef.module, idef.node)) {
            let ext = self.mg.extend_of(idef.module, idef.node);
            self.bind_recv(&mut snap, idef.module, ext, rm6, &rit);
            if !self.mg.args_m(rm6, &rit, rit.n, &mut sfx) {
                return;
            }
        } else if !self.push_targs(tg, &mut sfx) {
            return;
        }
        if has_tg {
            self.bind_targs(&mut snap, idef.module, ia.ext(idef.node).function.generics, tg, env);
        }
        let d9 = Demand { def: idef, sym: sym.clone(), dk: 0, subs: snap, sfx: sfx };
        self.rec_demand(&d9, 0, 0);
        self.demand.push(d9);
    }

    fn demand_impl(self: &mut Self, rm6: ModuleId, rt6: TypeId, sym: &String) {
        let empty_t: []TypeId = [];
        self.demand_impl_in(rm6, rt6, sym, false, IfTargs { m: 0, at: empty_t });
    }

    fn demand_impl_targs(self: &mut Self, rm6: ModuleId, rt6: TypeId, sym: &String, tg: IfTargs) {
        self.demand_impl_in(rm6, rt6, sym, true, tg);
    }

    pub(package) fn agg_op_sym(self: &mut Self, rm: ModuleId, rt: TypeId, mn: str, dst: &mut String) bool {
        let mut s = self.sget();
        let ok = if self.mg.method_by_name(rm, rt, mn, &mut s) {
            self.demand_impl(rm, rt, &s);
            true
        } else {
            self.conf_default_sym(rm, rt, mn, &mut s)
        };
        if ok {
            dst.push_string(&s);
        }
        self.sput(s);
        return ok;
    }

    pub(package) fn op_dispatch_agg(self: &mut Self, rm: ModuleId, rt: TypeId) bool {
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_INSTANCE {
            return true;
        }
        if y.kind == TypeKind::TYPE_ENUM {
            return self.p().module_ast_const(y.module).enum_has_payload(y.as_data.decl);
        }
        return false;
    }

    fn conf_default_sym(self: &mut Self, rm: ModuleId, rt: TypeId, mname: str, dst: &mut String) bool {
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        let mut dm = y.module;
        let mut dd = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dd = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            dm = it.module;
            dd = it.decl;
        }
        if dd == NODE_NONE {
            return false;
        }
        let da = self.p().module_ast_const(dm);
        let items = da.at_const(da.root).as_data.program.items;
        for i in 0..items.len {
            let iid = da.list(items)[i as usize];
            let itn = da.at_const(iid);
            if itn.kind != NodeKind::NODE_EXTEND || self.p().is_gen_tmpl_ext(dm, iid) || da.ext(iid).extend_def.target_type == NODE_NONE || da.ext(
                iid,
            ).extend_def.interface_type == NODE_NONE {
                continue;
            }
            let tg = self.mg.ext_target(dm, iid);
            if tg.module != dm || tg.node != dd {
                continue;
            }
            let ifd = da.resolution_def(da.ext(iid).extend_def.interface_type);
            if ifd.node == NODE_NONE {
                continue;
            }
            let ia = self.p().module_ast_const(ifd.module);
            if ia.at_const(ifd.node).kind != NodeKind::NODE_INTERFACE {
                continue;
            }
            let ms = ia.ext(ifd.node).interface_def.items;
            let isrc = self.p().modules.at(ifd.module as usize).source.as_str();
            for j in 0..ms.len {
                let mid = ia.list(ms)[j as usize];
                let mn = ia.at_const(mid);
                if mn.kind != NodeKind::NODE_FUNCTION || ia.ext(mid).function.body == NODE_NONE {
                    continue;
                }
                let s2 = ia.at_const(ia.ext_name(mid)).as_data.name.text;
                if isrc.slice(s2.start as usize, s2.end as usize) == mname {
                    return self.iface_target_sym(
                        rm,
                        rt,
                        DefId { module: ifd.module, node: mid },
                        DefId { module: 0, node: NODE_NONE },
                        "",
                        IfTargs { m: rm, at: [] },
                        rm,
                        null,
                        dst,
                    );
                }
            }
        }
        return false;
    }

    pub(package) fn bound_target(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator, recv: &mut TypeId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE {
            return none;
        }
        let inode = self.mg.in_interface(t.callee.module, t.callee.node);
        if inode == NODE_NONE {
            return none;
        }
        let mut rt = t.recv;
        if rt == TYPE_NONE && t.args_len > 0 && self.p().self_typed_param0(t.callee) {
            rt = b.operand(b.oper_arg(t.args_start as usize)).ty;
        }
        let mut g = TYPE_NONE;
        if rt == TYPE_NONE || !self.mg.ground(b.module, rt, b.module, &mut g) {
            return none;
        }
        let ba = self.p().module_ast_const(b.module);
        for _ in 0..4 {
            let y = *ba.type_at(g);
            if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            g = y.as_data.elem;
        }
        let mut em: ModuleId = 0;
        let mut ext = NODE_NONE;
        if t.iface != TYPE_NONE {
            let iit = *ba.instance(ba.type_at(t.iface).as_data.inst);
            let conf = self.conf_for_args(b.module, g, b.module, &iit);
            em = conf.module;
            ext = conf.node;
        }
        if ext == NODE_NONE {
            ext = self.mg.conform_ext(b.module, g, DefId { module: t.callee.module, node: inode }, &mut em);
        }
        let ea = self.p().module_ast_const(em);
        if ext == NODE_NONE || ext_keyed(ea, ext) {
            return none;
        }
        let ca = self.p().module_ast_const(t.callee.module);
        let mn = ca.at_const(ca.ext_name(t.callee.node)).as_data.name.text;
        let mname = self.p().modules.at(t.callee.module as usize).source.as_str().slice(
            mn.start as usize,
            mn.end as usize,
        );
        let esrc = self.p().modules.at(em as usize).source.as_str();
        let its = ea.ext(ext).extend_def.items;
        for j in 0..its.len {
            let iid = ea.list(its)[j as usize];
            let inn = ea.at_const(iid);
            if inn.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let isp = ea.at_const(ea.ext_name(iid)).as_data.name.text;
            if esrc.slice(isp.start as usize, isp.end as usize) == mname {
                *recv = g;
                return DefId { module: em, node: iid };
            }
        }
        return none;
    }

    pub(module) fn iface_target_sym(
        self: &mut Self,
        rm6: ModuleId,
        rt6: TypeId,
        callee: DefId,
        conf: DefId,
        csfx: str,
        tg: IfTargs,
        wm: ModuleId,
        want: *const TyInstance,
        dst: &mut String,
    ) bool {
        let mut sym = self.sget();
        let ok = self.iface_target_sym_i(rm6, rt6, callee, conf, csfx, tg, wm, want, &mut sym, dst);
        self.sput(sym);
        return ok;
    }

    fn keyed_bounds_hold(self: &mut Self, snap: &Vector<mbe::MSub>, from: u32, em: ModuleId, ext: NodeId, wm: ModuleId) bool {
        let ea = self.p().module_ast_const(em);
        let gens = ea.ext(ext).extend_def.generics;
        if gens.len > 8 {
            return true;
        }
        let mut lp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
        let mut la: [TypeId; 8] = [[0] = TYPE_NONE];
        for g in 0..gens.len {
            let gid = ea.list(gens)[g as usize];
            lp[g as usize] = DefId { module: em, node: gid };
            let k = CEmit::snap_find(snap, from, em, gid);
            if k >= 0 {
                let mut gt = TYPE_NONE;
                if self.mg.ground(snap.at(k as usize).am, snap.at(k as usize).at, wm, &mut gt) {
                    la[g as usize] = gt;
                }
            }
        }
        return self.p().ext_bounds_concrete(em, ext, &lp, &la, gens.len, wm, 0);
    }

    const fn snap_find(snap: &Vector<mbe::MSub>, from: u32, pm: ModuleId, pnode: NodeId) i64 {
        let mut i = snap.len();
        while i > from as usize {
            i -= 1;
            if snap.at(i).pm == pm && snap.at(i).pnode == pnode {
                return i as i64;
            }
        }
        return -1;
    }

    fn bind_keyed(
        self: &mut Self,
        snap: &mut Vector<mbe::MSub>,
        em: ModuleId,
        ext: NodeId,
        rm: ModuleId,
        rt: TypeId,
        wm: ModuleId,
        want: *const TyInstance,
    ) bool {
        let ea = self.p().module_ast_const(em);
        let ed = ea.ext_extend(ext);
        let l0 = snap.len() as u32;
        let b = ext_blanket(ea, ea.type_of(ed.target_type), ea, em, ext);
        if b >= 0 {
            self.push_bind(snap, em, ea.list(ed.generics)[b as usize], rm, rt, l0);
        } else {
            let mut it = TyInstance {};
            if self.p().module_ast_const(rm).targs_of(rt, &mut it) {
                self.bind_recv(snap, em, ext, rm, &it);
            }
        }
        let dt = ea.type_of(ed.interface_type);
        if want != null && dt != TYPE_NONE && ea.type_at(dt).kind == TypeKind::TYPE_DYN {
            // Safety: non-null `want` points to the caller's live `TyInstance` for this conformance check.
            let wv = *unsafe &*want;
            let di = *ea.instance(ea.type_at(dt).as_data.inst);
            let mut bp = Vector::<NodeId>::new();
            let mut bm = Vector::<ModuleId>::new();
            let mut bt = Vector::<TypeId>::new();
            let mut k: u8 = 0;
            while k < di.n && k < wv.n {
                self.unify_bind(
                    em,
                    di.args[k as usize],
                    wm,
                    wv.args[k as usize],
                    em,
                    ed.generics,
                    &mut bp,
                    &mut bm,
                    &mut bt,
                    0,
                );
                k += 1;
            }
            for i in 0..bp.len() {
                if CEmit::snap_find(snap, l0, em, bp[i]) < 0 {
                    self.push_bind(snap, em, bp[i], bm[i], bt[i], l0);
                }
            }
        }
        for g in 0..ed.generics.len {
            if CEmit::snap_find(snap, l0, em, ea.list(ed.generics)[g as usize]) < 0 {
                return false;
            }
        }
        if want == null || dt == TYPE_NONE || ea.type_at(dt).kind != TypeKind::TYPE_DYN {
            return true;
        }
        for k in l0 as usize..snap.len() {
            self.mg.push_msub(snap[k]);
        }
        // Safety: non-null `want` remains valid across the conformance check above.
        let wv2 = *unsafe &*want;
        let di = *ea.instance(ea.type_at(dt).as_data.inst);
        let mut same = di.n == wv2.n;
        let mut k: u8 = 0;
        while same && k < di.n {
            let mut g1 = TYPE_NONE;
            let mut g2 = TYPE_NONE;
            same = self.mg.ground(em, di.args[k as usize], wm, &mut g1) && self.mg.ground(
                wm,
                wv2.args[k as usize],
                wm,
                &mut g2,
            ) && g1 == g2;
            k += 1;
        }
        self.mg.pop_subs(snap.len() - l0 as usize);
        return same;
    }

    fn keyed_call_sym(
        self: &mut Self,
        md: DefId,
        ext: NodeId,
        snap: Vector<mbe::MSub>,
        from: u32,
        tg: IfTargs,
        sym: &mut String,
    ) bool {
        let mut sn = snap;
        if !self.mg.keyed_sym(md.module, md.node, sym) {
            return self.fail("keyed-sym");
        }
        let st = sym.len();
        let ea = self.p().module_ast_const(md.module);
        let gens = ea.ext(ext).extend_def.generics;
        for g in 0..gens.len {
            let i = CEmit::snap_find(&sn, from, md.module, ea.list(gens)[g as usize]);
            if i < 0 {
                return self.fail("keyed-arg");
            }
            let b = *sn.at(i as usize);
            sym.push_str("__");
            if !self.mg.type_m(b.am, b.at, sym) {
                return self.fail("keyed-arg");
            }
        }
        if !self.push_targs(tg, sym) {
            return false;
        }
        self.mg.mark_used(md.module);
        if !self.collect_demand || ea.ext(md.node).function.is_extern() || ea.ext(md.node).function.body == NODE_NONE {
            return true;
        }
        if !self.mg.rec_on {
            let k0 = skey_mix(5, skey_mix(def_fp(md), fnv(sym.as_str())));
            if self.demand_seen.contains(&k0) {
                return true;
            }
            self.demand_seen.insert(k0);
        }
        self.bind_targs(&mut sn, md.module, ea.ext(md.node).function.generics, tg, from);
        let sfx = String::from_str(sym.as_str().slice(st, sym.len()));
        let d9 = Demand { def: md, sym: sym.clone(), dk: 0, subs: sn, sfx: sfx };
        self.rec_demand(&d9, 0, 0);
        self.demand.push(d9);
        return true;
    }

    fn push_targs(self: &mut Self, tg: IfTargs, sym: &mut String) bool {
        for k in 0..tg.at.len() {
            sym.push_str("__");
            if !self.mg.type_m(tg.m, tg.at[k], sym) {
                return self.fail("callee-targ");
            }
        }
        return true;
    }

    fn bind_targs(self: &Self, snap: &mut Vector<mbe::MSub>, fm: ModuleId, gens: NodeList, tg: IfTargs, lim: u32) {
        let fa = self.p().module_ast_const(fm);
        let mut k: usize = 0;
        while k < gens.len as usize && k < tg.at.len() {
            self.push_bind(snap, fm, fa.list(gens)[k], tg.m, tg.at[k], lim);
            k += 1;
        }
    }

    // Resolve an interface method call (`callee` via conformance `conf` on receiver `(rm6, rt6)`)
    // to its concrete mangled C symbol in `sym`, instantiating method-level generics `tg` and
    // queueing any needed monomorphized demand.
    fn iface_target_sym_i(
        self: &mut Self,
        rm6: ModuleId,
        rt6: TypeId,
        callee: DefId,
        conf: DefId,
        csfx: str,
        tg: IfTargs,
        wm: ModuleId,
        want: *const TyInstance,
        sym: &mut String,
        dst: &mut String,
    ) bool {
        {
            let ca8 = self.p().module_ast_const(callee.module);
            let msp8 = ca8.at_const(ca8.ext_name(callee.node)).as_data.name.text;
            let msrc8 = self.p().modules.at(callee.module as usize).source.as_str();
            let mname8 = msrc8.slice(msp8.start as usize, msp8.end as usize);
            let mut cm8: ModuleId = 0;
            let mut ce8 = conf.node;
            let ifd8 = DefId { module: callee.module, node: self.mg.in_interface(callee.module, callee.node) };
            if ce8 != NODE_NONE {
                cm8 = conf.module;
            } else {
                ce8 = self.mg.conform_ext(rm6, rt6, ifd8, &mut cm8);
            }
            let mut ksnap = mbe::subs_copy(&self.mg.subs);
            let k0 = ksnap.len() as u32;
            let mut keyed8 = ce8 != NODE_NONE && ext_keyed(self.p().module_ast_const(cm8), ce8);
            if ce8 != NODE_NONE && !keyed8 && conf.node == NODE_NONE && want != null {
                let mut chk = mbe::subs_copy(&self.mg.subs);
                if !self.bind_keyed(&mut chk, cm8, ce8, rm6, rt6, wm, want) {
                    ce8 = NODE_NONE;
                }
            }
            if keyed8 && !(self.bind_keyed(&mut ksnap, cm8, ce8, rm6, rt6, wm, want) && self.keyed_bounds_hold(
                &ksnap,
                k0,
                cm8,
                ce8,
                wm,
            )) {
                let mut kc = Vector::<DefId>::new();
                self.mg.keyed_confs(rm6, rt6, ifd8, &mut kc);
                ce8 = NODE_NONE;
                for i in 0..kc.len() {
                    ksnap.truncate(k0 as usize);
                    if self.bind_keyed(&mut ksnap, kc[i].module, kc[i].node, rm6, rt6, wm, want) && self.keyed_bounds_hold(
                        &ksnap,
                        k0,
                        kc[i].module,
                        kc[i].node,
                        wm,
                    ) {
                        cm8 = kc[i].module;
                        ce8 = kc[i].node;
                        break;
                    }
                }
                if ce8 == NODE_NONE {
                    keyed8 = false;
                    ksnap.truncate(k0 as usize);
                }
            }
            if ce8 == NODE_NONE {
                let mut bl = Vector::<DefId>::new();
                self.mg.blanket_confs(ifd8, &mut bl);
                for i in 0..bl.len() {
                    ksnap.truncate(k0 as usize);
                    if self.bind_keyed(&mut ksnap, bl[i].module, bl[i].node, rm6, rt6, wm, want) && self.keyed_bounds_hold(
                        &ksnap,
                        k0,
                        bl[i].module,
                        bl[i].node,
                        wm,
                    ) {
                        cm8 = bl[i].module;
                        ce8 = bl[i].node;
                        keyed8 = true;
                        break;
                    }
                }
            }
            if keyed8 {
                let mut km = DefId { module: 0, node: NODE_NONE };
                let ka8 = self.p().module_ast_const(cm8);
                let its = ka8.ext(ce8).extend_def.items;
                for j in 0..its.len {
                    let iid = ka8.list(its)[j as usize];
                    if ka8.at_const(iid).kind != NodeKind::NODE_FUNCTION {
                        continue;
                    }
                    let isp = ka8.at_const(ka8.ext_name(iid)).as_data.name.text;
                    if self.p().modules.at(cm8 as usize).source.as_str().slice(isp.start as usize, isp.end as usize) == mname8 {
                        km = DefId { module: cm8, node: iid };
                    }
                }
                if km.node != NODE_NONE {
                    if !self.keyed_call_sym(km, ce8, ksnap, k0, tg, sym) {
                        return false;
                    }
                    dst.push_string(sym);
                    return true;
                }
            }
            let found = if ce8 != NODE_NONE {
                self.mg.method_in_ext(rm6, rt6, cm8, ce8, mname8, sym)
            } else {
                self.mg.method_by_name(rm6, rt6, mname8, sym)
            };
            if found && (mname8 != "free" || self.user_free_covers(rm6, rt6)) {
                if tg.at.len() != 0 {
                    if !self.push_targs(tg, sym) {
                        return false;
                    }
                    self.demand_impl_targs(rm6, rt6, sym, tg);
                } else {
                    self.demand_impl(rm6, rt6, sym);
                }
                dst.push_string(sym);
                return true;
            }
            sym.clear();
            if mname8 == "free" {
                let interface_decl = self.mg.in_interface(callee.module, callee.node);
                assert(interface_decl != NODE_NONE);
                if self.is_prelude(callee.module, interface_decl, "Free") {
                    if !self.free_expr(rm6, rt6, sym) {
                        return false;
                    }
                    dst.push_string(sym);
                    return true;
                }
            }
        }
        let y7 = *self.p().module_ast_const(rm6).type_at(rt6);
        if y7.kind == TypeKind::TYPE_BUILTIN {
            self.mg.modpfx(callee.module, sym);
            if !self.mg.type_m(rm6, rt6, sym) {
                return self.fail("iface-default-recv");
            }
        } else if y7.kind == TypeKind::TYPE_INSTANCE {
            let it7 = *self.p().module_ast_const(rm6).instance(y7.as_data.inst);
            if !self.mg.inst_name(rm6, &it7, sym) {
                return self.fail("iface-default-inst");
            }
        } else {
            self.mg.modpfx(callee.module, sym);
            if y7.module != callee.module {
                self.mg.modpfx(y7.module, sym);
            }
            let da7 = self.p().module_ast_const(y7.module);
            self.mg.ident(y7.module, da7.at_const(da7.ext_name(y7.as_data.decl)).as_data.name.text, sym);
        }
        sym.push_str("__");
        let ca7 = self.p().module_ast_const(callee.module);
        self.mg.ident(callee.module, ca7.at_const(ca7.ext_name(callee.node)).as_data.name.text, sym);
        if conf.node != NODE_NONE {
            sym.push_str("__");
            sym.push_str(csfx);
        }
        if !self.push_targs(tg, sym) {
            return false;
        }
        self.mg.mark_used(callee.module);
        if self.collect_demand {
            let fd7 = ca7.at_const(callee.node);
            if fd7.kind == NodeKind::NODE_FUNCTION && !ca7.ext(callee.node).function.is_extern() && ca7.ext(callee.node).function.body != NODE_NONE {
                let idecl = self.mg.in_interface(callee.module, callee.node);
                let mut snap = mbe::subs_copy(&self.mg.subs);
                let l7 = snap.len() as u32;
                snap.push(mbe::MSub { pm: callee.module, pnode: idecl, am: rm6, at: rt6, lim: l7 });
                self.bind_conformance(&mut snap, rm6, rt6, DefId { module: callee.module, node: idecl }, conf);
                self.bind_targs(&mut snap, callee.module, ca7.ext(callee.node).function.generics, tg, l7);
                let d9 = Demand { def: callee, sym: sym.clone(), dk: 0, subs: snap, sfx: String::new() };
                self.rec_demand(&d9, 0, 0);
                self.demand.push(d9);
            }
        }
        dst.push_string(sym);
        return true;
    }

    fn blocking_callee(self: &Self, d: DefId) bool {
        let a = self.p().module_ast_const(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION || a.ext(d.node).function.is_variadic() {
            return false;
        }
        return a.attr_of(d.node, AttrKind::ATTR_BLOCKING) != null;
    }

    fn blk_wrapper(self: &mut Self, d: DefId) bool {
        if self.mg.rec_on {
            let mut ev = mbe::RecEv::blank(mbe::RK_BLK);
            ev.a = d.module;
            ev.b = d.node;
            self.mg.rec.push(ev);
        }
        let key = d.module as u64 << 32 | d.node as u64;
        let hit = self.blk_seen.contains(&key);
        if hit {
            return true;
        }
        self.blk_seen.insert(key);
        let ctx0 = self.mg.mark_ctx;
        self.mg.mark_ctx = mbe::CTX_INST | d.module as i64;
        let ok = self.blk_wrapper_defs(d, key);
        self.mg.mark_ctx = ctx0;
        return ok;
    }

    pub(module) fn blk_lir(self: &mut Self, d: DefId) {
        let ctx0 = self.mg.mark_ctx;
        self.mg.mark_ctx = mbe::CTX_INST | d.module as i64;
        let mut nm = String::new();
        let _ = self.mg.fn_sym(d.module, d.node, DefId { module: 0, node: NODE_NONE }, &mut nm);
        let mut full = String::new();
        self.blk_name(d, &mut full);
        self.mg.mark_ctx = ctx0;
        let blocking = self.blocking_callee(d);
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        if !l.deref_mut().blk_wrapper(self, d, &full, &nm, blocking) {
            l.conly.push(d.module);
            l.conly_why.push(format("the wrapper `{}` has no LIR", full.as_str()));
        }
        self.lir = Some(l);
    }

    fn blk_name(self: &mut Self, d: DefId, out: &mut String) {
        out.push_str("__sc_blk_");
        self.blk_stem(d, out);
    }

    fn blk_stem(self: &mut Self, d: DefId, out: &mut String) {
        let path = self.p().modules.at(d.module as usize).path.as_str();
        for i in 0..path.len() {
            let c = path[i];
            out.push_byte(
                if c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' {
                    c
                } else {
                    b'_'
                },
            );
        }
        out.push_str("__");
        let a = self.p().module_ast_const(d.module);
        self.mg.c_ident(d.module, a.at_const(a.ext_name(d.node)).as_data.name.text, out);
    }

    fn blk_wrapper_defs(self: &mut Self, d: DefId, key: u64) bool {
        let a = self.p().module_ast_const(d.module);
        let f = a.ext(d.node).function;
        let mut nm = String::new();
        let _ = self.mg.fn_sym(d.module, d.node, DefId { module: 0, node: NODE_NONE }, &mut nm);
        let mut wn = String::new();
        self.blk_stem(d, &mut wn);
        let mut rt = TYPE_NONE;
        if f.returns.len == 1 {
            rt = a.type_of(a.list(f.returns)[0]);
        }
        let mut rty = String::new();
        let mut is_void = rt == TYPE_NONE;
        if !is_void {
            let y = *a.type_at(rt);
            is_void = y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_VOID;
        }
        if is_void {
            rty.push_str("void");
        } else if !self.mg.ret_ctype(d.module, rt, "", &mut rty) {
            return false;
        }
        let np = f.params.len;
        let mut env = String::from_str("typedef struct { ");
        let mut wrap_params = String::new();
        for k in 0..np {
            let pid = a.list(f.params)[k as usize];
            let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
            let mut an = String::from_str("a");
            an.push_u64(k);
            if !self.mg.ret_ctype(d.module, pt, &an, &mut env) {
                return false;
            }
            env.push_str("; ");
            if k != 0 {
                wrap_params.push_str(", ");
            }
            if !self.mg.param_ctype(d.module, pt, &an, &mut wrap_params) {
                return false;
            }
        }
        if np == 0 {
            wrap_params.push_str("void");
        }
        if !is_void {
            if !self.mg.ret_ctype(d.module, rt, "r", &mut env) {
                return false;
            }
            env.push_str("; ");
        }
        env.push_str("} __sc_blk_");
        env.push_string(&wn);
        env.push_str("_env;\n");
        if self.blocking_callee(d) {
            self.blk_defs.push_string(&env);
            self.blk_defs.push_str("static void __sc_blk_");
            self.blk_defs.push_string(&wn);
            self.blk_defs.push_str("_run(void *__e) { __sc_blk_");
            self.blk_defs.push_string(&wn);
            self.blk_defs.push_str("_env *__v = (__sc_blk_");
            self.blk_defs.push_string(&wn);
            self.blk_defs.push_str("_env *)__e; ");
            if !is_void {
                self.blk_defs.push_str("__v->r = ");
                if self.wrap_ptr_in(d.module, rt) {
                    self.blk_defs.push_str("(void *)");
                }
            }
            self.blk_defs.push_string(&nm);
            if !self.emit_blk_call_args(d, f.params, np, true) {
                return false;
            }
            if !self.emit_blk_decl(d, &wn, &rty, &wrap_params, rt, false) {
                return false;
            }
            self.blk_defs.push_str(" { __sc_blk_");
            self.blk_defs.push_string(&wn);
            self.blk_defs.push_str("_env __v; ");
            for k in 0..np {
                let pid = a.list(f.params)[k as usize];
                let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
                if a.type_at(pt).kind == TypeKind::TYPE_ARRAY {
                    self.blk_defs.push_str("memcpy(__v.a");
                    self.blk_defs.push_u64(k);
                    self.blk_defs.push_str(", a");
                    self.blk_defs.push_u64(k);
                    self.blk_defs.push_str(", sizeof(__v.a");
                    self.blk_defs.push_u64(k);
                    self.blk_defs.push_str(")); ");
                    continue;
                }
                self.blk_defs.push_str("__v.a");
                self.blk_defs.push_u64(k);
                self.blk_defs.push_str(" = a");
                self.blk_defs.push_u64(k);
                self.blk_defs.push_str("; ");
            }
            self.blk_defs.push_str("__sc_blocking_run(__sc_blk_");
            self.blk_defs.push_string(&wn);
            self.blk_defs.push_str("_run, &__v); ");
            if !is_void {
                self.blk_defs.push_str("return __v.r; ");
            }
            self.blk_defs.push_str("}\n");
        } else if !self.copy_thunk_def(d, &wn, &nm, &rty, &wrap_params, rt, is_void) {
            return false;
        }
        if self.lir_on(d.module) {
            self.blk_lir(d);
        } else if !self.mg.macro_on && (self.backends[d.module as usize] & BK_LIR) != 0 {
            self.blk_due.push(d);
        }
        if !self.emit_blk_decl(d, &wn, &rty, &wrap_params, rt, true) {
            return false;
        }
        self.blk_protos.push_str(";\n");
        self.sh_blk_k.push(key);
        self.sh_blk_e.push(self.blk_defs.len() as u32);
        self.sh_blk_e2.push(self.blk_protos.len() as u32);
        return true;
    }

    fn emit_blk_decl(
        self: &mut Self,
        d: DefId,
        wn: &String,
        rty: &String,
        wrap_params: &String,
        rt: TypeId,
        proto: bool,
    ) bool {
        let mut buf = if proto {
            replace(&mut self.blk_protos, String::new())
        } else {
            replace(&mut self.blk_defs, String::new())
        };
        let bm = buf.len();
        buf.push_string(rty);
        buf.push_str(" __sc_blk_");
        buf.push_string(wn);
        buf.push_str("(");
        buf.push_string(wrap_params);
        buf.push_str(")");
        let ok = self.fn_decl(d.module, rt, bm, bm + rty.len() + 1, &mut buf);
        if proto {
            self.blk_protos = buf;
        } else {
            self.blk_defs = buf;
        }
        return ok;
    }

    fn ext_nested_cast(self: &mut Self, d: DefId, pt: TypeId, o: &mut String) bool {
        let a = self.p().module_ast_const(d.module);
        let y = *a.type_at(pt);
        if y.kind != TypeKind::TYPE_ARRAY || a.type_at(y.as_data.arr.elem).kind != TypeKind::TYPE_ARRAY || self.ext_backs(
            &skey_mix(0, d.module as u64 << 32 | d.node as u64),
        ) {
            return true;
        }
        o.push_str("(");
        let ok = self.mg.param_ctype(d.module, y.as_data.arr.elem, "(*)", o);
        o.push_str(")");
        return ok;
    }

    fn copy_thunk_def(
        self: &mut Self,
        d: DefId,
        wn: &String,
        nm: str,
        rty: &String,
        wrap_params: &String,
        rt: TypeId,
        is_void: bool,
    ) bool {
        let a = self.p().module_ast_const(d.module);
        let f = a.ext(d.node).function;
        if !self.emit_blk_decl(d, wn, rty, wrap_params, rt, false) {
            return false;
        }
        self.blk_defs.push_str(" { ");
        for k in 0..f.params.len {
            let pid = a.list(f.params)[k as usize];
            let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
            if a.type_at(pt).kind != TypeKind::TYPE_ARRAY {
                continue;
            }
            let mut cn = String::from_str("c");
            cn.push_u64(k);
            if !self.mg.ctype(d.module, pt, &cn, &mut self.blk_defs) {
                return false;
            }
            self.blk_defs.push_str("; memcpy(c");
            self.blk_defs.push_u64(k);
            self.blk_defs.push_str(", a");
            self.blk_defs.push_u64(k);
            self.blk_defs.push_str(", sizeof(c");
            self.blk_defs.push_u64(k);
            self.blk_defs.push_str(")); ");
        }
        if !is_void {
            self.blk_defs.push_str("return ");
            if self.wrap_ptr_in(d.module, rt) {
                self.blk_defs.push_str("(void *)");
            }
        }
        self.blk_defs.push_str(nm);
        return self.emit_blk_call_args(d, f.params, f.params.len, false);
    }

    fn emit_blk_call_args(self: &mut Self, d: DefId, params: NodeList, np: u32, from_env: bool) bool {
        let a = self.p().module_ast_const(d.module);
        self.blk_defs.push_str("(");
        for k in 0..np {
            if k != 0 {
                self.blk_defs.push_str(", ");
            }
            let pid = a.list(params)[k as usize];
            let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
            if self.wrap_ptr_in(d.module, pt) {
                self.blk_defs.push_str("(void *)");
            }
            let mut bd = replace(&mut self.blk_defs, String::new());
            let okc = self.ext_nested_cast(d, pt, &mut bd);
            self.blk_defs = bd;
            if !okc {
                return false;
            }
            if from_env {
                self.blk_defs.push_str("__v->a");
            } else {
                self.blk_defs.push_str(mbe::if_s(a.type_at(pt).kind == TypeKind::TYPE_ARRAY, "c", "a"));
            }
            self.blk_defs.push_u64(k);
        }
        self.blk_defs.push_str("); }\n");
        return true;
    }

    fn sym_memo_ctx_check(self: &mut Self) {
        if self.sym_memo_ctx != self.mg.mark_ctx {
            if self.sym_memo_ctx < mbe::CTX_INST || self.mg.mark_ctx < mbe::CTX_INST {
                self.sym_memo.clear();
                self.sym_pool.clear();
                self.sym_off.clear();
                self.sym_len.clear();
                self.sym_hash.clear();
            }
            self.sym_memo_ctx = self.mg.mark_ctx;
        }
    }

    const fn sym_mk(self: &Self, k: u64) u64 {
        return k ^ ((self.mg.mark_ctx + 2) as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
    }

    pub(module) fn sym_memo_hash(self: &mut Self, callee: DefId) u64 {
        self.sym_memo_ctx_check();
        let mk = self.sym_mk(skey_mix(0, callee.module as u64 << 32 | callee.node as u64));
        return switch self.sym_memo.get(&mk) {
            Some(s) => self.sym_hash[(*s) as usize],
            None => 0u64,
        };
    }

    const fn env_fp(self: &Self, h0: u64, rpm: ModuleId, rit: &TyInstance, is_minst: bool) u64 {
        let mut h = h0;
        for k in 0..self.mg.subs.len() {
            let sb = *self.mg.subs.at(k);
            h = (h ^ (sb.pm as u64 << 32 | sb.pnode as u64)).wrapping_mul(1099511628211u64);
            h = (h ^ (sb.am as u64 << 32 | sb.at as u64)).wrapping_mul(1099511628211u64);
            h = (h ^ sb.lim as u64).wrapping_mul(1099511628211u64);
        }
        if is_minst {
            h = (h ^ (rpm as u64 << 32 | rit.module as u64)).wrapping_mul(1099511628211u64);
            h = (h ^ (rit.decl as u64 << 32 | rit.n as u64)).wrapping_mul(1099511628211u64);
            for k in 0..rit.n {
                h = (h ^ rit.args[k as usize] as u64).wrapping_mul(1099511628211u64);
            }
        }
        return h;
    }

    const fn call_fp(
        self: &Self,
        h0: u64,
        b: &ir::CoreBody,
        rpm: ModuleId,
        rit: &TyInstance,
        is_minst: bool,
        targs_start: u32,
        targs_len: u32,
        recv_targs: bool,
    ) u64 {
        let mut h = self.env_fp(h0, rpm, rit, is_minst);
        h = (h ^ (b.module as u64 << 32 | targs_len as u64)).wrapping_mul(1099511628211u64);
        for k in 0..targs_len {
            h = (h ^ b.targ_pool[(targs_start + k) as usize] as u64).wrapping_mul(1099511628211u64);
        }
        if recv_targs {
            h = (h ^ 1).wrapping_mul(1099511628211u64);
        }
        return h;
    }

    pub(package) fn callee_sym(
        self: &mut Self,
        b: &ir::CoreBody,
        callee: DefId,
        targs_start: u32,
        targs_len: u32,
        recv_ty: TypeId,
        dest_ty: TypeId,
        iface: TypeId,
        impl_ty: TypeId,
        dst: &mut String,
    ) bool {
        let sm = self.pr.start();
        let mut sym = self.sget();
        let r = self.callee_sym_i(b, callee, targs_start, targs_len, recv_ty, dest_ty, iface, impl_ty, &mut sym, dst);
        self.sput(sym);
        self.pr.stop(prb::P_SYM, sm);
        return r;
    }

    const fn plan_diff(a: sp::Plan, b: sp::Plan) bool {
        return a.form != b.form || a.entry != b.entry || a.combine != b.combine || a.chunk_lanes != b.chunk_lanes || a.chunks != b.chunks;
    }

    const fn op_tier_diff(
        self: &Self,
        fs_lo: cf::CpuFeatureSet,
        fs_hi: cf::CpuFeatureSet,
        op: u32,
        bt: BuiltinType,
        rbt: BuiltinType,
        n: u64,
    ) bool {
        let p = self.p();
        let pl_lo = sp::plan(&p.simd_table, fs_lo, op, bt, rbt, n, p.simd_width);
        let pl_hi = sp::plan(&p.simd_table, fs_hi, op, bt, rbt, n, p.simd_width);
        if CEmit::plan_diff(pl_lo, pl_hi) {
            return true;
        }
        return sp::find(&p.simd_table, fs_lo, op, bt, rbt, n, 512) != sp::find(
            &p.simd_table,
            fs_hi,
            op,
            bt,
            rbt,
            n,
            512,
        );
    }

    const fn body_vec_ty(
        self: &Self,
        m: ModuleId,
        t: TypeId,
        n: &mut u64,
        bt: &mut BuiltinType,
        is_mask: &mut bool,
        generic: &mut bool,
    ) bool {
        if t == TYPE_NONE {
            return false;
        }
        let p = self.p();
        let a = p.module_ast_const(m);
        let y = *a.type_at(t);
        if !y.is_vec() {
            return false;
        }
        let len = self.mg.arr_len(m, &y);
        if len <= 0 {
            *generic = true;
            return true;
        }
        *n = len as u64;
        if y.kind == TypeKind::TYPE_MASK {
            *is_mask = true;
            *bt = BT_BOOL;
            return true;
        }
        let ey = *a.type_at(y.as_data.arr.elem);
        if ey.kind != TypeKind::TYPE_BUILTIN {
            *generic = true;
            return true;
        }
        *is_mask = false;
        *bt = ey.builtin();
        return true;
    }

    // Compute the bitmask of `Package.simd_levels` CPU tiers that would benefit from multiversion
    // cloning of function `d` (recursing across inlined callees up to `depth`) based on `@simd_impl`
    // and planned SIMD operations inside the body.
    fn body_tier_mask(self: &Self, d: DefId, depth: u32) u32 {
        let p = self.p();
        let n = p.simd_levels.len();
        if n == 0 || p.inl_store == null {
            return 0u32;
        }
        let mut all_mask: u32 = 0;
        for k in 0..n {
            if self.plans_beyond_build(p.simd_levels[k]) {
                all_mask |= 1u32 << k as u32;
            }
        }
        if all_mask == 0 {
            return 0u32;
        }
        // Safety: caller guarantees `p.inl_store` is a valid read-only `InlineStore` when non-null.
        let vb = switch unsafe (*(p.inl_store as *const inl::InlineStore)).vec_body_ref(d) {
            Some(x) => x,
            None => {
                return 0u32;
            },
        };
        if depth >= 8 {
            return all_mask;
        }
        let m = vb.module;
        let a = p.module_ast_const(m);
        for i in 0..vb.locals_len() {
            let mut ln: u64 = 0;
            let mut lbt = BuiltinType::BT_VOID;
            let mut lmk = false;
            let mut gen = false;
            let _ = self.body_vec_ty(m, vb.local(i as u32).ty, &mut ln, &mut lbt, &mut lmk, &mut gen);
            if gen {
                return all_mask;
            }
        }
        let mut mask: u32 = 0;
        for kb in 0..vb.blocks_len() {
            let bk = vb.block_ref(kb as u32);
            for si in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                let st = vb.stmt(si);
                if st.kind != ir::ST_ASSIGN || st.rvalue == ir::IR_NONE {
                    continue;
                }
                let rv = vb.rvalue(st.rvalue);
                let is_simd = rv.kind == ir::RV_SIMD;
                let is_unary = rv.kind == ir::RV_UNARY && (rv.b == tt::TokenType::Minus as u32 || rv.b == tt::TokenType::Tilde as u32);
                let is_bin_or_cast = rv.kind == ir::RV_BINARY || is_unary || rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC;
                if !is_simd && !is_bin_or_cast {
                    continue;
                }
                let mut tn: u64 = 0;
                let mut tbt = BuiltinType::BT_VOID;
                let mut tmk = false;
                let mut tgen = false;
                let t_vec = self.body_vec_ty(m, rv.target, &mut tn, &mut tbt, &mut tmk, &mut tgen);
                if tgen {
                    return all_mask;
                }
                if !is_simd && !t_vec {
                    continue;
                }
                let mut on: u64 = 0;
                let mut obt = BuiltinType::BT_VOID;
                let mut omk = false;
                let mut ogen = false;
                if is_simd {
                    for ai in 0..rv.b {
                        let opid = vb.oper_arg((rv.a + ai) as usize);
                        let mut an: u64 = 0;
                        let mut abt = BuiltinType::BT_VOID;
                        let mut amk = false;
                        let mut agen = false;
                        if self.body_vec_ty(m, vb.operand(opid).ty, &mut an, &mut abt, &mut amk, &mut agen) {
                            if agen {
                                return all_mask;
                            }
                            if !amk && (on == 0 || rv.c == ir::SIMD_CHOOSE) {
                                on = an;
                                obt = abt;
                                omk = false;
                            } else if on == 0 {
                                on = an;
                                obt = abt;
                                omk = amk;
                            }
                        }
                    }
                    if on == 0 && t_vec {
                        on = tn;
                        obt = tbt;
                        omk = tmk;
                    }
                } else {
                    let _ = self.body_vec_ty(m, vb.operand(rv.a).ty, &mut on, &mut obt, &mut omk, &mut ogen);
                    if ogen {
                        return all_mask;
                    }
                    if on == 0 {
                        on = tn;
                        obt = tbt;
                        omk = tmk;
                    }
                }
                if on == 0 {
                    return all_mask;
                }
                let rbt = if t_vec {
                    tbt
                } else if rv.target != TYPE_NONE && a.type_at(rv.target).kind == TypeKind::TYPE_BUILTIN {
                    a.type_at(rv.target).builtin()
                } else {
                    BuiltinType::BT_VOID
                };
                let vbytes = if omk {
                    0u64
                } else {
                    on * (sp::bt_lane_bits(obt) as u64 / 8)
                };
                let rbytes = if tmk || !t_vec {
                    0u64
                } else {
                    tn * (sp::bt_lane_bits(tbt) as u64 / 8)
                };
                let wide = vbytes > 16 || rbytes > 16;
                let prim_op: u32 = if is_simd {
                    if rv.c == ir::SIMD_LOAD_RAW {
                        ir::OP_SIMD + ir::SIMD_LOAD as u32
                    } else if rv.c == ir::SIMD_STORE_RAW {
                        ir::OP_SIMD + ir::SIMD_STORE as u32
                    } else {
                        ir::OP_SIMD + rv.c as u32
                    }
                } else if rv.kind == ir::RV_BINARY {
                    tok_op(rv.c as tt::TokenType)
                } else if is_unary {
                    ast::pick(rv.b == tt::TokenType::Minus as u32, ir::OP_NEG, ir::OP_NOT)
                } else {
                    ir::OP_CAST
                };
                if prim_op >= ir::OP_COUNT {
                    return all_mask;
                }
                let mut prev_v: u32 = lcfg::cpu_facts_for(p.arch, self.build_fs).vector;
                for k in 0..n {
                    let fs_hi = cf::close(cf::join(self.build_fs, p.simd_levels[k]));
                    let cur_v = lcfg::cpu_facts_for(p.arch, fs_hi).vector;
                    let fs_lo = if k == 0 || !cf::contains(p.simd_levels[k], p.simd_levels[k - 1]) {
                        self.build_fs
                    } else {
                        cf::close(cf::join(self.build_fs, p.simd_levels[k - 1]))
                    };
                    let lo_v = if k == 0 || !cf::contains(p.simd_levels[k], p.simd_levels[k - 1]) {
                        lcfg::cpu_facts_for(p.arch, self.build_fs).vector
                    } else {
                        prev_v
                    };
                    prev_v = cur_v;
                    if (all_mask & 1u32 << k as u32) == 0 || (mask & 1u32 << k as u32) != 0 {
                        continue;
                    }
                    let mut diff = wide && cur_v > lo_v || self.op_tier_diff(fs_lo, fs_hi, prim_op, obt, rbt, on);
                    if !diff && is_simd {
                        if rv.c >= ir::SIMD_CMP_EQ && rv.c <= ir::SIMD_CMP_GE {
                            let u = lane_mask_bt(obt);
                            diff = self.op_tier_diff(
                                fs_lo,
                                fs_hi,
                                ir::OP_CMP_LANES + (rv.c - ir::SIMD_CMP_EQ) as u32,
                                obt,
                                u,
                                on,
                            ) || self.op_tier_diff(fs_lo, fs_hi, ir::OP_LANES_TO_MASK, u, BuiltinType::BT_BOOL, on) || self.op_tier_diff(
                                fs_lo,
                                fs_hi,
                                ir::OP_ANY_LANES,
                                u,
                                BuiltinType::BT_BOOL,
                                on,
                            ) || self.op_tier_diff(fs_lo, fs_hi, ir::OP_ALL_LANES, u, BuiltinType::BT_BOOL, on);
                        } else if rv.c == ir::SIMD_CHOOSE {
                            let u = lane_mask_bt(obt);
                            diff = self.op_tier_diff(fs_lo, fs_hi, ir::OP_CHOOSE_LANES, obt, obt, on) || self.op_tier_diff(
                                fs_lo,
                                fs_hi,
                                ir::OP_MASK_TO_LANES,
                                u,
                                u,
                                on,
                            );
                        } else if rv.c == ir::SIMD_COMPRESS_STORE {
                            diff = self.op_tier_diff(fs_lo, fs_hi, ir::OP_SIMD + ir::SIMD_COMPRESS as u32, obt, obt, on) || self.op_tier_diff(
                                fs_lo,
                                fs_hi,
                                ir::OP_SIMD + ir::SIMD_STORE_MASKED as u32,
                                obt,
                                BuiltinType::BT_VOID,
                                on,
                            );
                        } else if rv.c == ir::SIMD_SWIZZLE {
                            diff = self.op_tier_diff(
                                fs_lo,
                                fs_hi,
                                ir::OP_SIMD + ir::SIMD_SWIZZLE_ZERO as u32,
                                BuiltinType::BT_U8,
                                BuiltinType::BT_U8,
                                vbytes,
                            );
                        }
                    } else if !diff && rv.kind == ir::RV_BINARY && (prim_op == ir::OP_SHL || prim_op == ir::OP_SHR) {
                        let sop = ast::pick(prim_op == ir::OP_SHL, ir::OP_SHL_SCALAR, ir::OP_SHR_SCALAR);
                        diff = self.op_tier_diff(fs_lo, fs_hi, sop, obt, rbt, on);
                    }
                    if diff {
                        mask |= 1u32 << k as u32;
                    }
                }
                if mask == all_mask {
                    return mask;
                }
            }
            let term = &bk.term;
            // Safety: `p.inl_store` is verified non-null on entry and read-only during emission.
            if term.kind == ir::TM_CALL && term.callee.node != NODE_NONE && unsafe (*(p.inl_store as *const inl::InlineStore)).vec_body(
                term.callee,
            ) != null {
                if term.targs_len != 0 {
                    return all_mask;
                }
                mask |= self.body_tier_mask(term.callee, depth + 1);
                if mask == all_mask {
                    return mask;
                }
            }
        }
        return mask;
    }

    const fn plans_beyond_build(self: &Self, fs: cf::CpuFeatureSet) bool {
        let p = self.p();
        for i in 0..p.simd_table.len() {
            let efs = p.simd_table.at(i).fs;
            if cf::contains(fs, efs) && !cf::contains(self.build_fs, efs) {
                return true;
            }
        }
        return false;
    }

    fn clone_set(self: &Self, callee: DefId) cf::CpuFeatureSet {
        let none = cf::CpuFeatureSet { w: [0, 0] };
        let p = self.p();
        if callee.node == NODE_NONE || p.inl_store == null || cf::contains(self.build_fs, self.fs) {
            return none;
        }
        // Safety: `p.inl_store` is checked non-null above and read-only during emission.
        if !cf::is_empty(p.fn_features(callee.module, callee.node)) || unsafe (*(p.inl_store as *const inl::InlineStore)).vec_body(
            callee,
        ) == null {
            return none;
        }
        let n = p.simd_levels.len();
        let mut is_level = false;
        for k in 0..n {
            let lfs = cf::close(cf::join(self.build_fs, p.simd_levels[k]));
            if cf::contains(self.fs, lfs) && cf::contains(lfs, self.fs) {
                is_level = true;
                break;
            }
        }
        if is_level {
            let cmask = self.body_tier_mask(callee, 0);
            let mut k = n;
            while k > 0 {
                k -= 1;
                if (cmask & 1u32 << k as u32) != 0 && cf::contains(self.fs, p.simd_levels[k]) {
                    return p.simd_levels[k];
                }
            }
            return none;
        }
        return ast::pick(self.plans_beyond_build(self.fs), self.fs, none);
    }

    pub(module) fn dispatch_prologue(
        self: &mut Self,
        b: &ir::CoreBody,
        name: str,
        split: bool,
        ret_void: bool,
        args: str,
        text: bool,
    ) {
        let p = self.p();
        let n = p.simd_levels.len();
        if n == 0 || self.mg.macro_on || !cf::contains(cf::close(p.features), self.fs) || p.inl_store == null {
            return;
        }
        let d = b.owner;
        let fnn = p.module_ast_const(d.module).at_const(d.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || p.module_ast_const(d.module).ext(d.node).function.is_extern() || p.module_ast_const(
            d.module,
        ).ext(d.node).function.is_variadic() {
            return;
        }
        // Safety: `p.inl_store` is checked non-null above and read-only during emission.
        if !cf::is_empty(p.fn_features(d.module, d.node)) || unsafe (*(p.inl_store as *const inl::InlineStore)).vec_body(
            d,
        ) == null && !inl::has_native_lanes(b) {
            return;
        }
        let tmask = self.body_tier_mask(d, 0);
        if tmask == 0 {
            return;
        }
        let mut emitted_sl = false;
        let mut k = n;
        while k > 0 {
            k -= 1;
            let fs = p.simd_levels[k];
            if (tmask & 1u32 << k as u32) == 0 || !self.plans_beyond_build(fs) {
                continue;
            }
            let mut sfx = String::new();
            clone_sfx_of(fs, cf::close(p.features), &mut sfx);
            let mut sym = String::from_str(name);
            sym.push_string(&sfx);
            if self.collect_demand {
                let dk = def_fp(d) ^ fnv(&sym);
                let fresh = !self.demand_seen.contains(&dk);
                if fresh || self.mg.rec_on {
                    if fresh {
                        self.demand_seen.insert(dk);
                    }
                    let mut csfx = self.mg.clos_sfx.clone();
                    csfx.push_string(&sfx);
                    let d9 = Demand {
                        def: d,
                        sym: sym.clone(),
                        dk: dk,
                        subs: mbe::subs_copy(&self.mg.subs),
                        sfx: csfx,
                        fs: fs,
                    };
                    self.rec_demand(&d9, dk, 1);
                    if fresh {
                        self.demand.push(d9);
                    }
                }
            }
            let mut nested = true;
            for m in k + 1..n {
                if !cf::contains(p.simd_levels[m], fs) {
                    nested = false;
                }
            }
            if !text {
                self.disp.push(sym);
                self.disp_k.push(k as u32 + 1 | ast::pick(nested, 0u32, 0x100u32));
                continue;
            }
            if !emitted_sl {
                self.out.push_str("  unsigned __sl = __sc_simd_lvl();\n");
                emitted_sl = true;
            }
            if split {
                sym.push_str("__r");
            }
            self.out.format_into("  if (__sl {} {}) ", ast::pick(nested, ">=", "=="), k + 1);
            if self.noret {
                self.out.format_into("{{ {}({}); __builtin_unreachable(); }}\n", sym.as_str(), args);
            } else if ret_void {
                self.out.format_into("{{ {}({}); return; }}\n", sym.as_str(), args);
            } else {
                self.out.format_into("return {}({});\n", sym.as_str(), args);
            }
        }
    }

    fn clone_sfx(self: &Self, dst: &mut String) {
        clone_sfx_of(self.fs, cf::close(self.p().features), dst);
    }

    pub(package) fn term_callee_sym(
        self: &mut Self,
        b: &ir::CoreBody,
        t: &ir::Terminator,
        with_dest: bool,
        dst: &mut String,
    ) bool {
        let mut recv_ty = TYPE_NONE;
        if t.args_len > 0 {
            recv_ty = b.operand(b.oper_arg(t.args_start as usize)).ty;
        }
        let mut dest_ty = TYPE_NONE;
        if with_dest && t.dests_len == 1 {
            dest_ty = b.place(b.dest_arg(t.dests_start as usize)).ty;
        }
        return self.callee_sym(b, t.callee, t.targs_start, t.targs_len, recv_ty, dest_ty, t.iface, t.recv, dst);
    }

    pub(module) const fn extern_fn(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE {
            return false;
        }
        let fnn = self.p().module_ast_const(d.module).at_const(d.node);
        return fnn.kind == NodeKind::NODE_FUNCTION && self.p().module_ast_const(d.module).ext(d.node).function.is_extern();
    }

    pub(module) fn wrap_ptr(self: &mut Self, b: &ir::CoreBody, t: TypeId) bool {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        return self.wrap_ptr_in(rm, rt);
    }

    fn extern_arr_callee(self: &Self, d: DefId) bool {
        if !self.extern_fn(d) {
            return false;
        }
        let fa = self.p().module_ast_const(d.module);
        for i in 0..fa.ext(d.node).function.params.len {
            let pty = self.param_decl_ty(d, i);
            if pty != TYPE_NONE && fa.type_at(pty).kind == TypeKind::TYPE_ARRAY {
                return true;
            }
        }
        return false;
    }

    pub(module) fn void_ptr_param(self: &Self, d: DefId, i: u32) bool {
        let pty = self.param_decl_ty(d, i);
        if pty == TYPE_NONE {
            return false;
        }
        let fa = self.p().module_ast_const(d.module);
        let y = *fa.type_at(pty);
        if y.kind != TypeKind::TYPE_POINTER {
            return false;
        }
        let e = *fa.type_at(y.as_data.elem);
        return e.kind == TypeKind::TYPE_BUILTIN && e.builtin() == BuiltinType::BT_VOID;
    }

    pub(module) fn typed_ptr(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
            return false;
        }
        let mut em = rm;
        let mut et = y.as_data.elem;
        if !self.mg.resolve(rm, y.as_data.elem, &mut em, &mut et) {
            em = rm;
            et = y.as_data.elem;
        }
        let e = *self.p().module_ast_const(em).type_at(et);
        return !(e.kind == TypeKind::TYPE_BUILTIN && e.builtin() == BuiltinType::BT_VOID);
    }

    fn wrap_ptr_in(self: &mut Self, m: ModuleId, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let y = *self.p().module_ast_const(m).type_at(t);
        return (y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE) && self.mg.ptr_wraps(
            m,
            y.as_data.elem,
        );
    }

    fn sym_memo_put(self: &mut Self, mk: u64, sym: &String, pend: bool) {
        self.sym_memo.insert(mk, self.sym_off.len() as u64 | pend as u64 << 63);
        self.sym_off.push(self.sym_pool.len() as u32);
        self.sym_len.push(sym.len() as u32);
        self.sym_hash.push(fnv(sym.as_str()));
        self.sym_pool.push_string(sym);
    }

    fn sym_memo_get(self: &Self, mk: u64, dst: &mut String) u8 {
        return switch self.sym_memo.get(&mk) {
            Some(s) => {
                let slot = (*s & 0x7FFFFFFFFFFFFFFFu64) as usize;
                let off = self.sym_off[slot] as usize;
                let ln = self.sym_len[slot] as usize;
                dst.push_str(self.sym_pool.as_str().slice(off, off + ln));
                1u8 + (*s >> 63) as u8
            },
            None => 0u8,
        };
    }

    pub(module) const fn self_first(self: &Self, f: DefId) bool {
        let ca0 = self.p().module_ast_const(f.module);
        let ps0 = ca0.ext(f.node).function.params;
        if ps0.len == 0 {
            return false;
        }
        let p0 = ca0.list(ps0)[0];
        let nm0 = ca0.at_const(ca0.at_const(p0).as_data.parameter.name).as_data.name.text;
        let src0 = self.p().modules.at(f.module as usize).source.as_str();
        return src0.slice(nm0.start as usize, nm0.end as usize) == "self";
    }

    // Resolve a `CoreBody` call target (`callee`, `targs`, receiver/dest types, interface `iface`)
    // to its canonical C symbol name in `sym`.
    // Handles blocking/extern wrappers, interface/default-method dispatch, generative method redirects,
    // monomorphized substitution building, SIMD multiversion suffixing, memoization, and demand queueing.
    fn callee_sym_i(
        self: &mut Self,
        b: &ir::CoreBody,
        callee: DefId,
        targs_start: u32,
        targs_len: u32,
        recv_ty: TypeId,
        dest_ty: TypeId,
        iface: TypeId,
        impl_ty: TypeId,
        sym: &mut String,
        dst: &mut String,
    ) bool {
        let mut ok = true;
        self.mg.last_method_def = DefId { module: 0, node: NODE_NONE };
        if callee.node != NODE_NONE && (self.blocking_callee(callee) || self.extern_arr_callee(callee)) {
            if !self.blk_wrapper(callee) {
                return self.fail("blocking-wrap");
            }
            self.blk_name(callee, dst);
            return true;
        }
        // Interface method dispatch: locate the concrete conformance impl and substitute receiver generics.
        if self.mg.in_interface(callee.module, callee.node) != NODE_NONE {
            let mut rm6 = b.module;
            let mut rt6 = recv_ty;
            let mut got = false;
            if impl_ty != TYPE_NONE {
                self.rty(b, impl_ty, &mut rm6, &mut rt6);
                let k6 = self.p().module_ast_const(rm6).type_at(rt6).kind;
                got = k6 == TypeKind::TYPE_STRUCT || k6 == TypeKind::TYPE_ENUM || k6 == TypeKind::TYPE_INSTANCE || k6 == TypeKind::TYPE_BUILTIN || k6 == TypeKind::TYPE_SIMD || k6 == TypeKind::TYPE_MASK;
            }
            if !got && recv_ty != TYPE_NONE && self.p().self_typed_param0(callee) {
                self.rty(b, recv_ty, &mut rm6, &mut rt6);
                self.peel_refs(&mut rm6, &mut rt6);
                let k6 = self.p().module_ast_const(rm6).type_at(rt6).kind;
                got = k6 == TypeKind::TYPE_STRUCT || k6 == TypeKind::TYPE_ENUM || k6 == TypeKind::TYPE_INSTANCE || k6 == TypeKind::TYPE_BUILTIN || k6 == TypeKind::TYPE_SIMD || k6 == TypeKind::TYPE_MASK;
            }
            if !got && dest_ty != TYPE_NONE {
                self.rty(b, dest_ty, &mut rm6, &mut rt6);
                let k6 = self.p().module_ast_const(rm6).type_at(rt6).kind;
                got = k6 == TypeKind::TYPE_STRUCT || k6 == TypeKind::TYPE_ENUM || k6 == TypeKind::TYPE_INSTANCE || k6 == TypeKind::TYPE_BUILTIN || k6 == TypeKind::TYPE_SIMD || k6 == TypeKind::TYPE_MASK;
            }
            if !got {
                return self.fail("iface-default-recv");
            }
            let own = self.p().module_ast_const(callee.module).ext(callee.node).function.generics.len;
            let tn = pick(own < targs_len, own, targs_len);
            let tat: []TypeId = if tn != 0 {
                let s0 = (targs_start + targs_len - tn) as usize;
                b.targ_pool.as_slice()[s0..s0 + tn as usize]
            } else {
                []
            };
            let tg = IfTargs { m: b.module, at: tat };
            if iface == TYPE_NONE {
                return self.iface_target_sym(
                    rm6,
                    rt6,
                    callee,
                    DefId { module: 0, node: NODE_NONE },
                    "",
                    tg,
                    rm6,
                    null,
                    dst,
                );
            }
            let dy = *self.p().module_ast_const(b.module).type_at(iface);
            let iit = *self.p().module_ast_const(b.module).instance(dy.as_data.inst);
            let conf = self.conf_for_args(rm6, rt6, b.module, &iit);
            let mut csfx = self.sget();
            let mut ok6 = conf.node == NODE_NONE || self.mg.dyn_stem(b.module, &dy, &mut csfx);
            if !ok6 {
                ok6 = self.fail("dyn-stem");
            } else {
                ok6 = self.iface_target_sym(rm6, rt6, callee, conf, &csfx, tg, b.module, &iit, dst);
            }
            self.sput(csfx);
            return ok6;
        }
        if self.p().has_gen_syntax {
            let cext = self.p().module_ast_const(callee.module).container_of(callee.node);
            if cext != NODE_NONE && self.p().is_gen_tmpl_ext(callee.module, cext) {
                let mut gty = TYPE_NONE;
                if self.self_first(callee) && recv_ty != TYPE_NONE {
                    let mut r0 = recv_ty;
                    let ba = self.p().module_ast_const(b.module);
                    for _ in 0..4 {
                        let ry = *ba.type_at(r0);
                        if ry.kind == TypeKind::TYPE_REFERENCE || ry.kind == TypeKind::TYPE_POINTER {
                            r0 = ry.as_data.elem;
                        } else {
                            break;
                        }
                    }
                    let mut gr = TYPE_NONE;
                    if self.mg.ground(b.module, r0, b.module, &mut gr) {
                        gty = gr;
                    }
                }
                if gty == TYPE_NONE && impl_ty != TYPE_NONE {
                    let mut gr = TYPE_NONE;
                    if self.mg.ground(b.module, impl_ty, b.module, &mut gr) {
                        gty = gr;
                    }
                }
                if gty == TYPE_NONE && dest_ty != TYPE_NONE {
                    let mut gr = TYPE_NONE;
                    if self.mg.ground(b.module, dest_ty, b.module, &mut gr) {
                        gty = gr;
                    }
                }
                if gty == TYPE_NONE && targs_len != 0 {
                    let td = self.mg.ext_target(callee.module, cext);
                    if td.node != NODE_NONE {
                        let tda = self.p().module_ast_const(td.module);
                        let ng = tda.ext(td.node).aggregate.generics.len;
                        if ng != 0 && targs_len >= ng && ng <= 8 {
                            let mut ga: [TypeId; 8] = [[0] = TYPE_NONE];
                            let mut ok_g = true;
                            for k9 in 0..ng {
                                if !self.mg.ground(
                                    b.module,
                                    b.targ_pool[(targs_start + k9) as usize],
                                    b.module,
                                    &mut ga[k9 as usize],
                                ) {
                                    ok_g = false;
                                    break;
                                }
                            }
                            if ok_g {
                                let da = self.p().module_ast_ptr(b.module);
                                // Safety: `da` is `b.module`'s valid AST pool during serial generative-type resolution.
                                let raw_t = unsafe (*da).intern_instance(td.module, td.node, ga[0..ng as usize]);
                                let gm = self.p().gen_ty_of(raw_t);
                                gty = pick(gm != TYPE_NONE, gm, raw_t);
                            }
                        }
                    }
                }
                if gty != TYPE_NONE {
                    let sfn = self.p().gen_fn_of(callee.module, callee.node, gty);
                    if sfn.node != NODE_NONE {
                        let eg = self.p().module_ast_const(callee.module).ext(cext).extend_def.generics.len;
                        let drop_n = pick(eg < targs_len, eg, targs_len);
                        return self.callee_sym_i(
                            b,
                            sfn,
                            targs_start + drop_n,
                            targs_len - drop_n,
                            recv_ty,
                            dest_ty,
                            iface,
                            impl_ty,
                            sym,
                            dst,
                        );
                    }
                }
            }
        }
        let keyed = self.mg.in_keyed_extend(callee.module, callee.node);
        let is_minst = self.mg.in_generic_extend(callee.module, callee.node) && !keyed;
        let mut rit = TyInstance { decl: NODE_NONE };
        let mut rpm = b.module;
        let mut recv_targs = false;
        let mut dest_inst = false;
        // Build monomorphized substitution list (`subs`), mangle symbol, and register `Demand` if new.
        if is_minst {
            let tgt = self.mg.method_target(callee.module, callee.node);
            if self.self_first(callee) {
                rit = self.recv_inst(b, recv_ty, tgt, &mut rpm);
            }
            if rit.decl == NODE_NONE && impl_ty != TYPE_NONE {
                rit = self.recv_inst(b, impl_ty, tgt, &mut rpm);
                let ta = self.p().module_ast_const(tgt.module);
                let tk = ta.at_const(tgt.node).kind;
                if rit.decl != NODE_NONE && (tk == NodeKind::NODE_STRUCT || tk == NodeKind::NODE_ENUM) && rit.n as u32 < ta.ext(
                    tgt.node,
                ).aggregate.generics.len {
                    let mut dpm = rpm;
                    let d = self.recv_inst(b, dest_ty, tgt, &mut dpm);
                    if d.decl != NODE_NONE {
                        rit = d;
                        rpm = dpm;
                        dest_inst = true;
                    }
                }
            }
            if rit.decl == NODE_NONE {
                rit = self.recv_inst(b, dest_ty, tgt, &mut rpm);
                dest_inst = rit.decl != NODE_NONE;
            }
            if rit.decl == NODE_NONE && targs_len != 0 && tgt.node != NODE_NONE {
                let tda = self.p().module_ast_const(tgt.module);
                let tk9 = tda.at_const(tgt.node).kind;
                if (tk9 == NodeKind::NODE_STRUCT || tk9 == NodeKind::NODE_ENUM) && tda.ext(tgt.node).aggregate.generics.len == targs_len && targs_len <= 8 {
                    rit.module = tgt.module;
                    rit.decl = tgt.node;
                    rit.n = targs_len as u8;
                    for k9 in 0..targs_len {
                        rit.args[k9 as usize] = b.targ_pool[(targs_start + k9) as usize];
                    }
                    rpm = b.module;
                    recv_targs = true;
                }
            }
            if rit.decl == NODE_NONE && tgt.node != NODE_NONE {
                let tda = self.p().module_ast_const(tgt.module);
                let tk9 = tda.at_const(tgt.node).kind;
                if tk9 == NodeKind::NODE_STRUCT || tk9 == NodeKind::NODE_ENUM {
                    let gs9 = tda.ext(tgt.node).aggregate.generics;
                    if gs9.len != 0 && gs9.len <= 8 {
                        let mut all9 = true;
                        let mut pool9: ModuleId = 0;
                        let mut nb9: u32 = 0;
                        for g9 in 0..gs9.len {
                            let pn9 = tda.list(gs9)[g9 as usize];
                            let mut hit9 = false;
                            let mut i9 = self.mg.subs.len();
                            while i9 > 0 {
                                i9 -= 1;
                                let sb9 = *self.mg.subs.at(i9);
                                if sb9.pm == tgt.module && sb9.pnode == pn9 {
                                    if nb9 == 0 {
                                        pool9 = sb9.am;
                                    }
                                    if sb9.am == pool9 {
                                        rit.args[nb9 as usize] = sb9.at;
                                        nb9 += 1;
                                        hit9 = true;
                                    }
                                    break;
                                }
                            }
                            if !hit9 {
                                all9 = false;
                                break;
                            }
                        }
                        if all9 && nb9 == gs9.len {
                            rit.module = tgt.module;
                            rit.decl = tgt.node;
                            rit.n = nb9 as u8;
                            rpm = pool9;
                            recv_targs = targs_len == 0 || recv_targs;
                        }
                    }
                }
            }
            if rit.decl == NODE_NONE {
                return self.fail("method-inst");
            }
        } else if targs_len == 0 && !cf::is_empty(self.clone_set(callee)) {
            let tgt0 = self.mg.method_target(callee.module, callee.node);
            if !self.mg.fn_sym(callee.module, callee.node, tgt0, sym) {
                return self.fail("callee-sym");
            }
            let mut sfx = String::new();
            self.clone_sfx(&mut sfx);
            sym.push_string(&sfx);
            if self.collect_demand {
                let dk = def_fp(callee) ^ fnv(sym.as_str());
                let fresh = !self.demand_seen.contains(&dk);
                if fresh || self.mg.rec_on {
                    if fresh {
                        self.demand_seen.insert(dk);
                    }
                    let d9 = Demand {
                        def: callee,
                        sym: sym.clone(),
                        dk: dk,
                        subs: Vector::<mbe::MSub>::new(),
                        sfx: sfx,
                        fs: self.fs,
                    };
                    self.rec_demand(&d9, dk, 1);
                    if fresh {
                        self.demand.push(d9);
                    }
                }
            }
            dst.push_string(sym);
            return true;
        } else if targs_len == 0 {
            self.sym_memo_ctx_check();
            let mk = self.sym_mk(skey_mix(0, callee.module as u64 << 32 | callee.node as u64));
            if self.sym_memo_get(mk, dst) != 0 {
                return true;
            }
            let tgt0 = self.mg.method_target(callee.module, callee.node);
            if !self.mg.fn_sym(callee.module, callee.node, tgt0, sym) {
                return self.fail("callee-sym");
            }
            self.sym_memo_put(mk, sym, false);
            dst.push_string(sym);
            return true;
        }
        if self.snap_out != null {
            self.snap_took = !dest_inst;
            let dst_snap = self.snap_out;
            self.callee_snap_into(
                b,
                callee,
                rpm,
                &rit,
                is_minst,
                keyed,
                recv_targs,
                targs_start,
                targs_len,
                // Safety: non-null `dst_snap` points to the caller's live substitution snapshot vector.
                unsafe &mut *dst_snap,
            );
        }
        let mut mk1: u64 = 0;
        let memo9 = !self.mg.rec_on;
        let mut pend = false;
        let cfs = self.clone_set(callee);
        let mut csfx9 = String::new();
        if !cf::is_empty(cfs) {
            self.clone_sfx(&mut csfx9);
        }
        if memo9 {
            let dk0 = self.call_fp(
                def_fp(callee) ^ fnv(&csfx9),
                b,
                rpm,
                &rit,
                is_minst,
                targs_start,
                targs_len,
                recv_targs,
            );
            self.sym_memo_ctx_check();
            mk1 = self.sym_mk(skey_mix(1, dk0));
            let g = self.sym_memo_get(mk1, sym);
            pend = g == 2;
            if g == 1 || pend && !self.collect_demand {
                dst.push_string(sym);
                return true;
            }
        }
        if !pend {
            if is_minst {
                if !self.mg.inst_name(rpm, &rit, sym) {
                    ok = self.fail("callee-inst");
                }
                self.mg.mark_used(callee.module);
                if ok && !self.mg.inst_method(callee, sym) {
                    ok = self.fail("callee-inst");
                }
            } else if keyed {
                if !self.mg.keyed_sym(callee.module, callee.node, sym) {
                    ok = self.fail("callee-sym");
                }
            } else {
                let tgt = self.mg.method_target(callee.module, callee.node);
                if !self.mg.fn_sym(callee.module, callee.node, tgt, sym) {
                    ok = self.fail("callee-sym");
                }
            }
            if !recv_targs {
                for k in 0..targs_len {
                    if !ok {
                        break;
                    }
                    sym.push_str("__");
                    if !self.mg.type_m(b.module, b.targ_pool[(targs_start + k) as usize], sym) {
                        ok = self.fail("callee-targ");
                    }
                }
            }
            sym.push_string(&csfx9);
            if ok && memo9 {
                self.sym_memo_put(mk1, sym, !self.collect_demand);
            }
        } else {
            let e = *self.sym_memo.get(&mk1).unwrap();
            self.sym_memo.insert(mk1, e & 0x7FFFFFFFFFFFFFFFu64);
        }
        if ok && self.collect_demand && (is_minst || targs_len != 0) {
            let ca = self.p().module_ast_const(callee.module);
            let fd = ca.at_const(callee.node);
            if fd.kind == NodeKind::NODE_FUNCTION && !ca.ext(callee.node).function.is_extern() && ca.ext(callee.node).function.body != NODE_NONE {
                let dk9 = self.call_fp(fnv(sym.as_str()), b, rpm, &rit, is_minst, targs_start, targs_len, recv_targs);
                let fresh9 = !self.demand_seen.contains(&dk9);
                if !fresh9 && !self.mg.rec_on {
                    if ok {
                        dst.push_string(sym);
                    }
                    return ok;
                }
                if fresh9 {
                    self.demand_seen.insert(dk9);
                }
                let snap = self.callee_snap(b, callee, rpm, &rit, is_minst, keyed, recv_targs, targs_start, targs_len);
                let mut sfx = String::new();
                let mut sok = true;
                if is_minst {
                    sok = self.mg.args_m(rpm, &rit, rit.n, &mut sfx);
                } else {
                    for k2 in 0..targs_len {
                        sfx.push_str("__");
                        if !self.mg.type_m(b.module, b.targ_pool[(targs_start + k2) as usize], &mut sfx) {
                            sok = false;
                            break;
                        }
                    }
                }
                if sok {
                    sfx.push_string(&csfx9);
                    let d9 = Demand { def: callee, sym: sym.clone(), dk: dk9, subs: snap, sfx: sfx, fs: cfs };
                    self.rec_demand(&d9, dk9, 1);
                    if fresh9 {
                        self.demand.push(d9);
                    }
                }
            }
        }
        if ok {
            dst.push_string(sym);
        }
        return ok;
    }

    fn callee_snap_into(
        self: &mut Self,
        b: &ir::CoreBody,
        callee: DefId,
        rpm: ModuleId,
        rit: &TyInstance,
        is_minst: bool,
        keyed: bool,
        recv_targs: bool,
        targs_start: u32,
        targs_len: u32,
        snap: &mut Vector<mbe::MSub>,
    ) {
        let ca = self.p().module_ast_const(callee.module);
        snap.clear();
        snap.reserve(self.mg.subs.len() + 8);
        for i in 0..self.mg.subs.len() {
            snap.push(*self.mg.subs.at(i));
        }
        let g0 = snap.len() as u32;
        if is_minst {
            let ext = self.mg.extend_of(callee.module, callee.node);
            self.bind_recv(snap, callee.module, ext, rpm, rit);
        }
        let mut gskip: u32 = 0;
        if keyed {
            let xg = ca.ext(self.mg.extend_of(callee.module, callee.node)).extend_def.generics;
            while gskip < xg.len && gskip < targs_len {
                self.push_bind(
                    snap,
                    callee.module,
                    ca.list(xg)[gskip as usize],
                    b.module,
                    b.targ_pool[(targs_start + gskip) as usize],
                    g0,
                );
                gskip += 1;
            }
        }
        let gens = ca.ext(callee.node).function.generics;
        let mut gi2: u32 = 0;
        while !recv_targs && gi2 < gens.len && gskip + gi2 < targs_len {
            self.push_bind(
                snap,
                callee.module,
                ca.list(gens)[gi2 as usize],
                b.module,
                b.targ_pool[(targs_start + gskip + gi2) as usize],
                g0,
            );
            gi2 += 1;
        }
    }

    fn callee_snap(
        self: &mut Self,
        b: &ir::CoreBody,
        callee: DefId,
        rpm: ModuleId,
        rit: &TyInstance,
        is_minst: bool,
        keyed: bool,
        recv_targs: bool,
        targs_start: u32,
        targs_len: u32,
    ) Vector<mbe::MSub> {
        let mut snap = Vector::<mbe::MSub>::new();
        self.callee_snap_into(b, callee, rpm, rit, is_minst, keyed, recv_targs, targs_start, targs_len, &mut snap);
        return snap;
    }

    pub(package) fn callee_binds(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator, out: &mut Vector<mbe::MSub>) {
        out.clear();
        let mut dm0 = b.module;
        let mut dt0 = TYPE_NONE;
        let mut st0: u32 = 0;
        if t.callee.node != NODE_NONE && self.dyn_recv_of(b, t, &mut dm0, &mut dt0, &mut st0) != ir::IR_NONE {
            let mut nb: usize = 0;
            let mut it = TyInstance { decl: NODE_NONE };
            if self.dyn_iface_inst(dm0, dt0, t.callee, &mut it) {
                let ifn = self.p().module_ast_const(it.module).ext(it.decl).interface_def;
                nb += self.mg.push_generics(it.module, ifn.generics, dm0, &it);
            }
            let ca = self.p().module_ast_const(t.callee.module);
            let fg = ca.ext(t.callee.node).function.generics;
            let own = fg.len;
            let tn = pick(own < t.targs_len, own, t.targs_len);
            for k in 0..tn {
                let at = b.targ_pool[(t.targs_start + t.targs_len - tn + k) as usize];
                self.mg.push_sub(t.callee.module, ca.list(fg)[(own - tn + k) as usize], b.module, at);
            }
            nb += tn as usize;
            for k in 0..self.mg.subs.len() {
                out.push(*self.mg.subs.at(k));
            }
            self.mg.pop_subs(nb);
            return;
        }
        let mut s = self.sget();
        self.snap_out = out;
        let _ = self.term_callee_sym(b, t, false, &mut s);
        self.snap_out = null;
        self.sput(s);
    }

    pub(package) fn term_callee_sym_binds(
        self: &mut Self,
        b: &ir::CoreBody,
        t: &ir::Terminator,
        dst: &mut String,
        out: &mut Vector<mbe::MSub>,
        took: &mut bool,
    ) bool {
        out.clear();
        self.snap_out = out;
        self.snap_took = false;
        let ok = self.term_callee_sym(b, t, true, dst);
        self.snap_out = null;
        *took = self.snap_took;
        return ok;
    }

    pub(module) fn collect_extern_proto(self: &mut Self, callee: DefId) {
        if callee.node == NODE_NONE {
            return;
        }
        let ca = self.p().module_ast_const(callee.module);
        let fd = ca.at_const(callee.node);
        if fd.kind != NodeKind::NODE_FUNCTION {
            return;
        }
        if !ca.ext(callee.node).function.is_extern() {
            return;
        }
        if self.ext_backs(&skey_mix(0, callee.module as u64 << 32 | callee.node as u64)) {
            return;
        }
        let mut sym = String::new();
        if !self.mg.fn_sym(callee.module, callee.node, DefId { module: 0, node: NODE_NONE }, &mut sym) || self.mg.c_lib_declared(
            &sym,
        ) && !sym.as_str().ends_with("_np") || sym.as_str().starts_with("__sc_") {
            return;
        }
        let h = fnv(&sym);
        if self.extern_seen.contains(&(h ^ RT_DEFINED_KEY)) {
            return;
        }
        let fresh = !self.extern_seen.contains(&h);
        if fresh && sym.as_str().starts_with("sc_") && rth::rt_defines(&sym) {
            self.extern_seen.insert(h ^ RT_DEFINED_KEY);
            return;
        }
        if !fresh && !(self.mg.rec_on && self.mg.rec_dup_once(h ^ 9)) {
            return;
        }
        if fresh {
            self.extern_seen.insert(h);
        }
        let cm = callee.module;
        let mut pr = String::from_str("extern ");
        let rets = ca.ext(callee.node).function.returns;
        let rty = if rets.len == 0 {
            Ast::builtin(BuiltinType::BT_VOID)
        } else {
            ca.type_of(ca.list(rets)[0])
        };
        let mut pok = rets.len <= 1 && rty != TYPE_NONE && self.ret_c(cm, rty, "", &mut pr);
        let rdecl = pr.len() + 1;
        if pok {
            pr.push_str(" ");
            pr.push_string(&sym);
            pr.push_str("(");
            let np = ca.ext(callee.node).function.params.len;
            for i in 0..np {
                if i != 0 {
                    pr.push_str(", ");
                }
                let pid = ca.list(ca.ext(callee.node).function.params)[i as usize];
                let pty = ca.type_of(ca.at_const(pid).as_data.parameter.ty);
                if pty == TYPE_NONE {
                    pok = false;
                    break;
                }
                if !self.param_c(cm, pty, "", &mut pr) {
                    pok = false;
                    break;
                }
            }
            if ca.ext(callee.node).function.is_variadic() {
                pr.push_str(", ...");
            }
            if np == 0 && !ca.ext(callee.node).function.is_variadic() {
                pr.push_str("void");
            }
            pr.push_str(")");
            pok = pok && self.fn_decl(cm, rty, 7, rdecl, &mut pr);
            pr.push_str(";\n");
        }
        if pok {
            if self.mg.rec_on {
                let mut ev = mbe::RecEv::blank(mbe::RK_EXT);
                ev.h = h;
                ev.s1 = pr.clone();
                self.mg.rec.push(ev);
            }
            if fresh {
                self.extern_protos.push_string(&pr);
                if self.sh_on {
                    self.sh_ext_k.push(h);
                    self.sh_ext_e.push(self.extern_protos.len() as u32);
                }
            }
        }
    }
}
