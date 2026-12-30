// Dynamic dispatch (`dyn`) vtables, thunks, and pair tables; destructibility and drop-glue emission;
// test wrappers; and safepoint/LIR flush bridges.
import emit::cemit::core as *;
import emit::cemit::symbols as *;
import ast::ast as *;
import emit::mangle as mbe;
import ir::layout as lay;
import ir::core as ir;
import module::loader as loader;
import emit::simd_plan as sp;
import ir::cpu_features as cf;
import target::table as tgt;
import lir::lower as lw;
import build_system::ext as ext;

extend CEmit {
    pub(module) fn drop_emits_nothing(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        let pl = b.place(t.a);
        let a = self.p().module_ast_const(b.module);
        let uk = a.type_at(pl.ty).kind;
        if uk == TypeKind::TYPE_POINTER || uk == TypeKind::TYPE_REFERENCE {
            return false;
        }
        if a.type_concrete(pl.ty) {
            return !self.is_destructible(b.module, pl.ty);
        }
        let mut rm = b.module;
        let mut rt = pl.ty;
        self.rty(b, pl.ty, &mut rm, &mut rt);
        let rk = self.p().module_ast_const(rm).type_at(rt).kind;
        if rk == TypeKind::TYPE_POINTER || rk == TypeKind::TYPE_REFERENCE {
            return true;
        }
        return !self.is_destructible(rm, rt);
    }

    pub(module) fn lir_body(self: &mut Self, b: &ir::CoreBody, name: str, cm: ModuleId, cnode: NodeId, noret: bool) {
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let _ = l.deref_mut().body(self, b, name, cm, cnode, noret);
        self.lir_put(l);
    }

    pub(package) fn lir_free_wrapper(self: &mut Self, m: ModuleId, ty: TypeId, sym: str, fb: str, fields: []NodeId) {
        if !self.lir_on(m) {
            return;
        }
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let _ = l.deref_mut().glue(self, m, ty, sym, fb, fields);
        self.lir_put(l);
    }

    pub(package) fn lir_test_wrapper(
        self: &mut Self,
        tm: ModuleId,
        func: NodeId,
        wants: u8,
        fx_init: NodeId,
        fx_free: NodeId,
    ) {
        if !self.lir_on(tm) {
            return;
        }
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let _ = l.deref_mut().test_wrapper(self, tm, func, wants, fx_init, fx_free);
        self.lir_put(l);
    }

    pub(package) fn lir_test_genv(self: &mut Self, gm: ModuleId, ginit: NodeId, gfree: NodeId) {
        if !self.lir_on(gm) {
            return;
        }
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let _ = l.deref_mut().test_genv(self, gm, ginit, gfree);
        self.lir_put(l);
    }

    pub(package) fn lir_main_wrapper(self: &mut Self, m: ModuleId, argv: bool, shut: u32) {
        if !self.lir_on(m) {
            return;
        }
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let _ = l.deref_mut().main_wrapper(self, m, argv, shut);
        self.lir_put(l);
    }

    fn dyn_ret(self: &mut Self, dm: ModuleId, rs: &Vector<TypeId>, ret: &mut String, rt: &mut TypeId) bool {
        if rs.len() > 1 || rs.len() == 1 && self.mg.arr_result(dm, rs[0]) {
            return self.mg.ret_pack(dm, rs, ret);
        }
        if rs.len() == 1 && !self.mg.is_zst(dm, rs[0]) {
            *rt = rs[0];
            return self.mg.ret_ctype(dm, rs[0], "", ret);
        }
        ret.push_str("void");
        return true;
    }

    pub(module) fn slot_types(
        self: &mut Self,
        dm: ModuleId,
        ps: NodeList,
        rs: NodeList,
        start: u32,
        tys: &mut Vector<TypeId>,
        rtys: &mut Vector<TypeId>,
    ) bool {
        let da = self.p().module_ast_const(dm);
        rtys.clear();
        for i in 0..rs.len {
            rtys.push(da.type_of(da.slot_type_node(da.list(rs)[i as usize])));
        }
        tys.clear();
        for i in start..ps.len {
            tys.push(da.type_of(da.list(ps)[i as usize]));
        }
        return true;
    }

    fn sig_slot_types(self: &mut Self, pm: ModuleId, sig: TypeId, tys: &mut Vector<TypeId>, rtys: &mut Vector<TypeId>) bool {
        let a = self.p().module_ast_const(pm);
        let y = *a.type_at(sig);
        rtys.clear();
        for i in 0..a.sig_len(&y, true) {
            rtys.push(a.sig_at(&y, true, i));
        }
        tys.clear();
        for i in 0..a.sig_len(&y, false) {
            tys.push(a.sig_at(&y, false, i));
        }
        return true;
    }

    fn dyn_sig(self: &mut Self, dm: ModuleId, ps: &Vector<TypeId>, rs: &Vector<TypeId>, name: str, o: &mut String) bool {
        let mut ret = String::new();
        let mut rt = TYPE_NONE;
        let mut ok = self.dyn_ret(dm, rs, &mut ret, &mut rt);
        let mark = o.len();
        if ok {
            o.push_string(&ret);
            o.push_str(" (*");
            o.push_str(name);
            o.push_str(")(void *self");
            for i in 0..ps.len() {
                if !ok {
                    break;
                }
                if self.mg.is_zst(dm, ps[i]) {
                    continue;
                }
                o.push_str(", ");
                ok = self.mg.param_ctype(dm, ps[i], "", o);
            }
            o.push_str(")");
            ok = ok && self.fn_decl(dm, rt, mark, mark + ret.len() + 1, o);
        }
        if !ok {
            return self.fail("dyn-sig");
        }
        return true;
    }

    fn dyn_is_by_val_self(self: &Self, dm: ModuleId, mid: NodeId) bool {
        if mid == NODE_NONE {
            return false;
        }
        let da = self.p().module_ast_const(dm);
        let ps = da.ext(mid).function.params;
        if ps.len == 0 {
            return false;
        }
        let p0 = da.type_of(da.list(ps)[0]);
        if p0 == TYPE_NONE {
            return false;
        }
        let k0 = da.type_at(p0).kind;
        return k0 != TypeKind::TYPE_REFERENCE && k0 != TypeKind::TYPE_POINTER;
    }

    pub(package) fn dyn_ty_is_self(self: &Self, dm: ModuleId, t: TypeId, self_iface: DefId) bool {
        if t == TYPE_NONE || self_iface.node == NODE_NONE {
            return false;
        }
        let y = *self.p().module_ast_const(dm).type_at(t);
        return y.kind == TypeKind::TYPE_GENERIC && y.module == self_iface.module && y.as_data.decl == self_iface.node;
    }

    pub(package) fn dyn_is_tuple(self: &Self, m: ModuleId, decl: NodeId) u8 {
        if !self.p().modules.at(m as usize).prelude {
            return 0;
        }
        let a = self.p().module_ast_const(m);
        let n = a.at_const(a.ext_name(decl)).as_data.name.text;
        let s = self.p().modules.at(m as usize).source.as_str().slice(n.start as usize, n.end as usize);
        if s.len() == 6 && s.starts_with("Tuple") {
            let c = s.byte_at(5);
            if c >= '2' as u8 && c <= '8' as u8 {
                return c - '0' as u8;
            }
        }
        return 0;
    }

    pub(package) fn dyn_ty_mentions_self(self: &Self, dm: ModuleId, t: TypeId, self_iface: DefId) bool {
        if t == TYPE_NONE || self_iface.node == NODE_NONE {
            return false;
        }
        if self.dyn_ty_is_self(dm, t, self_iface) {
            return true;
        }
        let da = self.p().module_ast_const(dm);
        let y = *da.type_at(t);
        if y.kind == TypeKind::TYPE_REFERENCE {
            return self.dyn_ty_is_self(dm, y.as_data.elem, self_iface);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *da.instance(y.as_data.inst);
            if self.is_prelude(it.module, it.decl, "Box") && it.n >= 1 {
                return self.dyn_ty_is_self(dm, it.args[0], self_iface);
            }
            if self.is_prelude(it.module, it.decl, "Option") && it.n == 1 || self.is_prelude(
                it.module,
                it.decl,
                "Result",
            ) && it.n == 2 || self.dyn_is_tuple(it.module, it.decl) == it.n && it.n >= 2 {
                for k in 0..it.n {
                    if self.dyn_ty_mentions_self(dm, it.args[k as usize], self_iface) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    pub(package) fn dyn_rtys_need_conv(self: &Self, dm: ModuleId, rs: &Vector<TypeId>, self_iface: DefId) bool {
        for i in 0..rs.len() {
            if self.dyn_ty_mentions_self(dm, rs[i], self_iface) {
                return true;
            }
        }
        return false;
    }

    fn dyn_erase_self(self: &mut Self, dm: ModuleId, t: TypeId, self_iface: DefId, vdt_dm: TypeId) TypeId {
        if !self.dyn_ty_mentions_self(dm, t, self_iface) {
            return t;
        }
        let da = self.p().module_ast_const(dm);
        let vy = *da.type_at(vdt_dm);
        let di = *da.instance(vy.as_data.inst);
        if self.dyn_ty_is_self(dm, t, self_iface) {
            // Safety: `module_ast_ptr(dm)` is valid for serial type interning during emission.
            return unsafe (*self.p().module_ast_ptr(dm)).intern_dyn(
                di.module,
                di.decl,
                di.args[0..di.n as usize],
                TypeQualifier::TYPE_QUAL_NONE as u8,
            );
        }
        let y = *da.type_at(t);
        if y.kind == TypeKind::TYPE_REFERENCE && self.dyn_ty_is_self(dm, y.as_data.elem, self_iface) {
            let dq = if (y.qualifier & 3) == TypeQualifier::TYPE_QUAL_MUT as u8 {
                TypeQualifier::TYPE_QUAL_MUT as u8
            } else {
                TypeQualifier::TYPE_QUAL_CONST as u8
            };
            // Safety: `module_ast_ptr(dm)` is valid for serial type interning during emission.
            return unsafe (*self.p().module_ast_ptr(dm)).intern_dyn(di.module, di.decl, di.args[0..di.n as usize], dq);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *da.instance(y.as_data.inst);
            if self.is_prelude(it.module, it.decl, "Box") && it.n >= 1 && self.dyn_ty_is_self(
                dm,
                it.args[0],
                self_iface,
            ) {
                // Safety: `module_ast_ptr(dm)` is valid for serial type interning during emission.
                return unsafe (*self.p().module_ast_ptr(dm)).intern_dyn(
                    di.module,
                    di.decl,
                    di.args[0..di.n as usize],
                    TypeQualifier::TYPE_QUAL_NONE as u8,
                );
            }
            if self.is_prelude(it.module, it.decl, "Option") && it.n == 1 || self.is_prelude(
                it.module,
                it.decl,
                "Result",
            ) && it.n == 2 || self.dyn_is_tuple(it.module, it.decl) == it.n && it.n >= 2 {
                let mut na: [TypeId; 8] = [[0] = TYPE_NONE];
                for k in 0..it.n {
                    na[k as usize] = self.dyn_erase_self(dm, it.args[k as usize], self_iface, vdt_dm);
                }
                // Safety: `module_ast_ptr(dm)` is valid for serial type interning during emission.
                return unsafe (*self.p().module_ast_ptr(dm)).intern_instance(it.module, it.decl, na[0..it.n as usize]);
            }
        }
        return t;
    }

    pub(package) fn dyn_erase_rtys(
        self: &mut Self,
        dm: ModuleId,
        rs: &Vector<TypeId>,
        self_iface: DefId,
        vpm: ModuleId,
        vdt: TypeId,
        out: &mut Vector<TypeId>,
    ) bool {
        out.clear();
        if !self.dyn_rtys_need_conv(dm, rs, self_iface) {
            for i in 0..rs.len() {
                out.push(rs[i]);
            }
            return true;
        }
        let mut vdt_dm = TYPE_NONE;
        if !self.mg.ground(vpm, vdt, dm, &mut vdt_dm) {
            return self.fail("dyn-erase-ret");
        }
        for i in 0..rs.len() {
            out.push(self.dyn_erase_self(dm, rs[i], self_iface, vdt_dm));
        }
        return true;
    }

    pub(package) fn dyn_slot_targs_suffix(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator, out: &mut String) bool {
        out.clear();
        if t.callee.node == NODE_NONE {
            return true;
        }
        let ca = self.p().module_ast_const(t.callee.module);
        let fd = ca.at_const(t.callee.node);
        if fd.kind != NodeKind::NODE_FUNCTION {
            return true;
        }
        let fg = ca.ext(t.callee.node).function.generics;
        if fg.len == 0 {
            return true;
        }
        let own = fg.len;
        let tn = pick(own < t.targs_len, own, t.targs_len);
        for k in 0..tn {
            if k > 0 {
                out.push_str("__");
            }
            let at = b.targ_pool[(t.targs_start + t.targs_len - tn + k) as usize];
            if !self.mg.type_m(b.module, at, out) {
                return false;
            }
        }
        return true;
    }

    fn emit_dyn_dealloc(
        self: &mut Self,
        srm: ModuleId,
        srt: TypeId,
        srcc: str,
        am: ModuleId,
        at: TypeId,
        out: &mut String,
    ) bool {
        if self.mg.is_zst(srm, srt) {
            return true;
        }
        let mut ok = true;
        out.push_str("    ");
        if at == TYPE_NONE {
            out.push_str("Global__dealloc(");
            self.push_global_arg(out);
        } else {
            let mut ds = String::new();
            ok = self.mg.method_by_name(am, at, "default", &mut ds) && self.mg.method_by_name(am, at, "dealloc", out);
            out.push_str("(");
            if self.mg.is_zst(am, at) {
                out.push_str("(");
                out.push_string(&ds);
                out.push_str("(), ");
                ok = ok && self.zst_sentinel_ref(am, at, out);
                out.push_str(")");
            } else {
                out.push_str("&(");
                ok = ok && self.mg.ctype(am, at, "[1]", out);
                out.push_str("){ ");
                out.push_string(&ds);
                out.push_str("() }[0]");
            }
        }
        out.push_str(", __self, sizeof(");
        out.push_str(srcc);
        out.push_str("), _Alignof(");
        out.push_str(srcc);
        out.push_str("));\n");
        return ok;
    }

    fn ensure_dyn_ret_pairs(
        self: &mut Self,
        dm: ModuleId,
        raw_t: TypeId,
        self_iface: DefId,
        srm: ModuleId,
        srt: TypeId,
        vpm: ModuleId,
        vdt: TypeId,
    ) bool {
        if !self.dyn_ty_mentions_self(dm, raw_t, self_iface) {
            return true;
        }
        if self.dyn_ty_is_self(dm, raw_t, self_iface) {
            let mut p0 = String::new();
            return self.dyn_pair(vpm, vdt, srm, srt, true, 0, TYPE_NONE, &mut p0);
        }
        let da = self.p().module_ast_const(dm);
        let y = *da.type_at(raw_t);
        if y.kind == TypeKind::TYPE_REFERENCE && self.dyn_ty_is_self(dm, y.as_data.elem, self_iface) {
            let mut p0 = String::new();
            return self.dyn_pair(vpm, vdt, srm, srt, false, 0, TYPE_NONE, &mut p0);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *da.instance(y.as_data.inst);
            if self.is_prelude(it.module, it.decl, "Box") && it.n >= 1 && self.dyn_ty_is_self(
                dm,
                it.args[0],
                self_iface,
            ) {
                let mut alm = dm;
                let mut alt = TYPE_NONE;
                if it.n >= 2 {
                    if self.mg.resolve(dm, it.args[1], &mut alm, &mut alt) && self.mg.is_global(alm, alt) {
                        alt = TYPE_NONE;
                    }
                }
                let mut p0 = String::new();
                return self.dyn_pair(vpm, vdt, srm, srt, true, alm, alt, &mut p0);
            }
            if self.is_prelude(it.module, it.decl, "Option") && it.n == 1 || self.is_prelude(
                it.module,
                it.decl,
                "Result",
            ) && it.n == 2 || self.dyn_is_tuple(it.module, it.decl) == it.n && it.n >= 2 {
                for k in 0..it.n {
                    if !self.ensure_dyn_ret_pairs(dm, it.args[k as usize], self_iface, srm, srt, vpm, vdt) {
                        return false;
                    }
                }
                return true;
            }
        }
        return true;
    }

    fn emit_dyn_ret_conv(
        self: &mut Self,
        dm: ModuleId,
        raw_t: TypeId,
        erased_t: TypeId,
        self_iface: DefId,
        srm: ModuleId,
        srt: TypeId,
        srcc: str,
        vpm: ModuleId,
        vdt: TypeId,
        src: str,
        dst: str,
        depth: u32,
        body: &mut String,
    ) bool {
        if depth > 12 {
            return self.fail("dyn-ret-depth");
        }
        if !self.dyn_ty_mentions_self(dm, raw_t, self_iface) {
            if self.mg.is_zst(dm, erased_t) {
                return true;
            }
            body.push_str("  ");
            if self.mg.arr_result(dm, erased_t) {
                body.push_str("memcpy(&(");
                body.push_str(dst);
                body.push_str("), &(");
                body.push_str(src);
                body.push_str("), sizeof(");
                body.push_str(dst);
                body.push_str("));\n");
            } else {
                body.push_str(dst);
                body.push_str(" = ");
                body.push_str(src);
                body.push_str(";\n");
            }
            return true;
        }
        let mut ec = String::new();
        if !self.mg.ctype(dm, erased_t, "", &mut ec) {
            return self.fail("dyn-ret-ec");
        }
        if self.dyn_ty_is_self(dm, raw_t, self_iface) {
            let mut bp = String::new();
            if !self.dyn_pair(vpm, vdt, srm, srt, true, 0, TYPE_NONE, &mut bp) {
                return false;
            }
            if self.mg.is_zst(srm, srt) {
                body.push_str("  ");
                body.push_str(dst);
                body.push_str(" = ((");
                body.push_string(&ec);
                body.push_str("){ .data = (void *)");
                if !self.zst_sentinel_ref(srm, srt, body) {
                    return false;
                }
                body.push_str(", .vt = &");
                body.push_string(&bp);
                body.push_str("__vtbl });\n");
                return true;
            }
            let mut dpd = String::new();
            if !self.mg.ctype(srm, srt, "*__dp", &mut dpd) {
                return false;
            }
            body.push_str("  { ");
            body.push_string(&dpd);
            body.push_str(" = (void *)Global__alloc(");
            self.push_global_arg(body);
            body.push_str(", sizeof(");
            body.push_str(srcc);
            body.push_str("), _Alignof(");
            body.push_str(srcc);
            body.push_str(")); ");
            if self.mg.arr_result(srm, srt) {
                body.push_str("memcpy(__dp, &(");
                body.push_str(src);
                body.push_str("), sizeof(");
                body.push_str(srcc);
                body.push_str(")); ");
            } else {
                body.push_str("*__dp = ");
                body.push_str(src);
                body.push_str("; ");
            }
            body.push_str(dst);
            body.push_str(" = ((");
            body.push_string(&ec);
            body.push_str("){ .data = (void *)__dp, .vt = &");
            body.push_string(&bp);
            body.push_str("__vtbl }); }\n");
            return true;
        }
        let da = self.p().module_ast_const(dm);
        let ry = *da.type_at(raw_t);
        if ry.kind == TypeKind::TYPE_REFERENCE && self.dyn_ty_is_self(dm, ry.as_data.elem, self_iface) {
            let mut rp = String::new();
            if !self.dyn_pair(vpm, vdt, srm, srt, false, 0, TYPE_NONE, &mut rp) {
                return false;
            }
            body.push_str("  ");
            body.push_str(dst);
            body.push_str(" = ((");
            body.push_string(&ec);
            body.push_str("){ .data = (void *)(");
            body.push_str(src);
            body.push_str("), .vt = &");
            body.push_string(&rp);
            body.push_str("__vtbl });\n");
            return true;
        }
        if ry.kind == TypeKind::TYPE_INSTANCE {
            let rit = *da.instance(ry.as_data.inst);
            if self.is_prelude(rit.module, rit.decl, "Box") && rit.n >= 1 && self.dyn_ty_is_self(
                dm,
                rit.args[0],
                self_iface,
            ) {
                let mut alm = dm;
                let mut alt = TYPE_NONE;
                if rit.n >= 2 {
                    if self.mg.resolve(dm, rit.args[1], &mut alm, &mut alt) && self.mg.is_global(alm, alt) {
                        alt = TYPE_NONE;
                    }
                }
                let mut bp = String::new();
                if !self.dyn_pair(vpm, vdt, srm, srt, true, alm, alt, &mut bp) {
                    return false;
                }
                body.push_str("  ");
                body.push_str(dst);
                body.push_str(" = ((");
                body.push_string(&ec);
                body.push_str("){ .data = (void *)(");
                body.push_str(src);
                body.push_str(").ptr, .vt = &");
                body.push_string(&bp);
                body.push_str("__vtbl });\n");
                return true;
            }
            let ey = *da.type_at(erased_t);
            let eit = *da.instance(ey.as_data.inst);
            if self.is_prelude(rit.module, rit.decl, "Option") && rit.n == 1 || self.is_prelude(
                rit.module,
                rit.decl,
                "Result",
            ) && rit.n == 2 {
                let mut rdm: ModuleId = 0;
                let mut rdn = NODE_NONE;
                let mut rns = NODE_NONE;
                let mut rnn = NODE_NONE;
                let nk_r = self.mg.niche_ty(dm, raw_t, &mut rdm, &mut rdn, &mut rns, &mut rnn);
                let mut edm: ModuleId = 0;
                let mut edn = NODE_NONE;
                let mut ens = NODE_NONE;
                let mut enn = NODE_NONE;
                let nk_e = self.mg.niche_ty(dm, erased_t, &mut edm, &mut edn, &mut ens, &mut enn);
                let ea = self.p().module_ast_const(rit.module);
                let ms = ea.ext(rit.decl).aggregate.members;
                let v0 = ea.list(ms)[0];
                let v1 = ea.list(ms)[1];
                body.push_str("  if (");
                if nk_r.kind != lay::NK_NONE {
                    let mut sv = String::from_str("(");
                    sv.push_str(src);
                    sv.push_str(")");
                    self.mg.niche_discr(rdm, rdn, rns, rnn, nk_r, &sv, false, body);
                } else {
                    body.push_str("(");
                    body.push_str(src);
                    body.push_str(").tag");
                }
                body.push_str(" == ");
                self.mg.enum_tag(rit.module, rit.decl, v0, body);
                body.push_str(") {\n");
                for bi in 0..2 {
                    if bi == 1 {
                        body.push_str("  } else {\n");
                    }
                    let vid = pick(bi == 0, v0, v1);
                    let vd = ea.at_const(vid).as_variant();
                    let mut vnm = String::new();
                    self.mg.ident(rit.module, ea.at_const(vd.name).as_data.name.text, &mut vnm);
                    body.push_str("  ");
                    body.push_str(dst);
                    body.push_str(" = (");
                    body.push_string(&ec);
                    body.push_str("){0};\n");
                    if nk_e.kind != lay::NK_NONE {
                        if vid != ens {
                            if nk_e.none != 0 {
                                body.push_str("  (");
                                body.push_str(dst);
                                body.push_str(")");
                                self.mg.niche_path(edm, ens, nk_e, ".", body);
                                body.push_str(" = ");
                                mbe::niche_none(nk_e, body);
                                body.push_str(";\n");
                            }
                        } else if vd.payload.len != 0 {
                            let mut ssub = String::from_str("(");
                            ssub.push_str(src);
                            ssub.push_str(").payload.");
                            ssub.push_string(&vnm);
                            ssub.push_str("._0");
                            let mut dsub = String::from_str("(");
                            dsub.push_str(dst);
                            dsub.push_str(").payload.");
                            dsub.push_string(&vnm);
                            dsub.push_str("._0");
                            if !self.emit_dyn_ret_conv(
                                dm,
                                rit.args[bi],
                                eit.args[bi],
                                self_iface,
                                srm,
                                srt,
                                srcc,
                                vpm,
                                vdt,
                                &ssub,
                                &dsub,
                                depth + 1,
                                body,
                            ) {
                                return false;
                            }
                        }
                    } else {
                        body.push_str("  (");
                        body.push_str(dst);
                        body.push_str(").tag = ");
                        self.mg.enum_tag(rit.module, rit.decl, vid, body);
                        body.push_str(";\n");
                        if vd.payload.len != 0 && !self.mg.is_zst(dm, eit.args[bi]) {
                            let mut ssub = String::from_str("(");
                            ssub.push_str(src);
                            ssub.push_str(").payload.");
                            ssub.push_string(&vnm);
                            ssub.push_str("._0");
                            let mut dsub = String::from_str("(");
                            dsub.push_str(dst);
                            dsub.push_str(").payload.");
                            dsub.push_string(&vnm);
                            dsub.push_str("._0");
                            if !self.emit_dyn_ret_conv(
                                dm,
                                rit.args[bi],
                                eit.args[bi],
                                self_iface,
                                srm,
                                srt,
                                srcc,
                                vpm,
                                vdt,
                                &ssub,
                                &dsub,
                                depth + 1,
                                body,
                            ) {
                                return false;
                            }
                        }
                    }
                }
                body.push_str("  }\n");
                return true;
            }
            if self.dyn_is_tuple(rit.module, rit.decl) == rit.n && rit.n >= 2 {
                body.push_str("  ");
                body.push_str(dst);
                body.push_str(" = (");
                body.push_string(&ec);
                body.push_str("){0};\n");
                for k in 0..rit.n as usize {
                    if self.mg.is_zst(dm, eit.args[k]) {
                        continue;
                    }
                    let mut ssub = String::from_str("(");
                    ssub.push_str(src);
                    ssub.push_str(")._");
                    ssub.push_u64(k as u64);
                    let mut dsub = String::from_str("(");
                    dsub.push_str(dst);
                    dsub.push_str(")._");
                    dsub.push_u64(k as u64);
                    if !self.emit_dyn_ret_conv(
                        dm,
                        rit.args[k],
                        eit.args[k],
                        self_iface,
                        srm,
                        srt,
                        srcc,
                        vpm,
                        vdt,
                        &ssub,
                        &dsub,
                        depth + 1,
                        body,
                    ) {
                        return false;
                    }
                }
                return true;
            }
        }
        return self.fail("dyn-ret-unsupported");
    }

    pub(package) fn dyn_request(self: &mut Self, pm: ModuleId, t: TypeId) bool {
        let y = *self.p().module_ast_const(pm).type_at(t);
        if y.kind != TypeKind::TYPE_DYN {
            return self.fail("dyn-req");
        }
        if self.mg.rec_on {
            let mut ev = mbe::RecEv::blank(mbe::RK_DYNREQ);
            ev.a = pm;
            ev.b = t;
            self.mg.rec.push(ev);
        }
        let mut stem = self.sget();
        if !self.mg.dyn_stem(pm, &y, &mut stem) {
            self.sput(stem);
            return self.fail("dyn-stem");
        }
        let h = fnv(&stem);
        if self.dyn_def_seen.contains(&h) {
            self.sput(stem);
            return true;
        }
        self.dyn_def_seen.insert(h);
        let ne = replace(&mut self.mg.no_edges, true);
        let mut gt = t;
        let mut ok = self.mg.ground(pm, t, pm, &mut gt);
        let a = self.p().module_ast_const(pm);
        let it = *a.instance(y.as_data.inst);
        let mut tys = Vector::<TypeId>::new();
        let mut rtys = Vector::<TypeId>::new();
        let r0 = self.mg.dyn_reqs.len();
        let mut pair = String::new();
        pair.push_str("#ifndef SC_DYN_PAIR_");
        pair.push_string(&stem);
        pair.push_str("\n#define SC_DYN_PAIR_");
        pair.push_string(&stem);
        pair.push_str("\ntypedef struct ");
        pair.push_string(&stem);
        pair.push_str("__vt ");
        pair.push_string(&stem);
        pair.push_str("__vt;\ntypedef struct ");
        pair.push_string(&stem);
        pair.push_str("__dyn { void *data; const ");
        pair.push_string(&stem);
        pair.push_str("__vt *vt; } ");
        pair.push_string(&stem);
        pair.push_str("__dyn;\n#endif\n");
        let mut o = String::new();
        o.push_str("#ifndef SC_DYN_");
        o.push_string(&stem);
        o.push_str("\n#define SC_DYN_");
        o.push_string(&stem);
        o.push_str("\nstruct ");
        o.push_string(&stem);
        o.push_str("__vt {\n    void (*__free)(void *self);\n");
        if it.decl == NODE_NONE {
            o.push_str("    ");
            ok = ok && self.sig_slot_types(pm, it.args[0], &mut tys, &mut rtys) && self.dyn_sig(
                pm,
                &tys,
                &rtys,
                "call",
                &mut o,
            );
            o.push_str(";\n");
        } else {
            o.push_str("    const char *tid;\n");
            ok = ok && self.vt_fields(pm, gt, &it, &stem, &mut tys, &mut rtys, &mut o);
            let mut sup = Vector::<TypeId>::new();
            ok = ok && self.dyn_supers(pm, t, &mut sup);
            for si in 1..sup.len() {
                if !ok {
                    break;
                }
                let sy = *a.type_at(sup[si]);
                let sit = *a.instance(sy.as_data.inst);
                let mut ss = String::new();
                ok = self.mg.dyn_stem(pm, &sy, &mut ss) && self.vt_fields(
                    pm,
                    gt,
                    &sit,
                    &ss,
                    &mut tys,
                    &mut rtys,
                    &mut o,
                );
            }
            for si in 1..sup.len() {
                if !ok {
                    break;
                }
                let sy = *a.type_at(sup[si]);
                let mut ss = String::new();
                ok = self.dyn_request(pm, sup[si]) && self.mg.dyn_stem(pm, &sy, &mut ss);
                o.push_str("    const ");
                o.push_string(&ss);
                o.push_str("__vt *__super_");
                o.push_string(&ss);
                o.push_str(";\n");
            }
        }
        o.push_str("};\nstatic inline void ");
        o.push_string(&stem);
        o.push_str("__dyn_free(");
        o.push_string(&stem);
        o.push_str("__dyn *const d) { d->vt->__free(d->data); }\n#endif\n");
        self.sput(stem);
        let mut ri = r0;
        while ok && ri < self.mg.dyn_reqs.len() {
            let rq = *self.mg.dyn_reqs.at(ri);
            ok = self.dyn_request(rq.pm, rq.t);
            ri += 1;
        }
        self.mg.no_edges = ne;
        if ok {
            self.dyn_defs.push_string(&o);
            self.dyn_pairs.push_string(&pair);
            if self.sh_on {
                self.sh_dyd_k.push(h);
                self.sh_dyd_e.push(self.dyn_defs.len() as u32);
                self.sh_dyd_e2.push(self.dyn_pairs.len() as u32);
            }
        }
        return ok;
    }

    fn vt_fields(
        self: &mut Self,
        pm: ModuleId,
        vdt: TypeId,
        it: &TyInstance,
        istem: str,
        tys: &mut Vector<TypeId>,
        rtys: &mut Vector<TypeId>,
        o: &mut String,
    ) bool {
        let da = self.p().module_ast_const(it.module);
        let nb = self.mg.push_generics(it.module, da.ext(it.decl).interface_def.generics, pm, it);
        let ms = da.ext(it.decl).interface_def.items;
        let self_iface = DefId { module: it.module, node: it.decl };
        let mut raw_rtys = Vector::<TypeId>::new();
        let mut ok = true;
        for i in 0..ms.len {
            if !ok {
                break;
            }
            let mid = da.list(ms)[i as usize];
            let mn = da.at_const(mid);
            if mn.kind != NodeKind::NODE_FUNCTION || da.ext(mid).function.params.len == 0 {
                continue;
            }
            let mut nm = String::new();
            self.mg.ident(it.module, da.at_const(da.ext_name(mid)).as_data.name.text, &mut nm);
            let fg = da.ext(mid).function.generics;
            if fg.len == 0 {
                o.push_str("    ");
                ok = self.slot_types(
                    it.module,
                    da.ext(mid).function.params,
                    da.ext(mid).function.returns,
                    1,
                    tys,
                    &mut raw_rtys,
                ) && self.dyn_erase_rtys(it.module, &raw_rtys, self_iface, pm, vdt, rtys) && self.dyn_sig(
                    it.module,
                    tys,
                    rtys,
                    &nm,
                    o,
                );
                o.push_str(";\n");
            } else {
                let ng = self.p().dyn_gslots.len();
                for gi in 0..ng {
                    if !ok {
                        break;
                    }
                    let slot = self.p().dyn_gslots.at(gi);
                    if slot.method.module != it.module || slot.method.node != mid || slot.iface_stem.as_str() != istem {
                        continue;
                    }
                    let mut mnb: usize = 0;
                    let mut k: u32 = 0;
                    while k < fg.len && k < slot.ntargs as u32 {
                        self.mg.push_sub(it.module, da.list(fg)[k as usize], it.module, slot.targs[k as usize]);
                        mnb += 1;
                        k += 1;
                    }
                    let mut snm = nm.clone();
                    snm.push_str("__");
                    snm.push_string(&slot.suffix);
                    o.push_str("    ");
                    ok = self.slot_types(
                        it.module,
                        da.ext(mid).function.params,
                        da.ext(mid).function.returns,
                        1,
                        tys,
                        &mut raw_rtys,
                    ) && self.dyn_erase_rtys(it.module, &raw_rtys, self_iface, pm, vdt, rtys) && self.dyn_sig(
                        it.module,
                        tys,
                        rtys,
                        &snm,
                        o,
                    );
                    o.push_str(";\n");
                    self.mg.pop_subs(mnb);
                }
            }
        }
        self.mg.pop_subs(nb);
        return ok;
    }

    fn dyn_supers(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut Vector<TypeId>) bool {
        out.push(t);
        let a = self.p().module_ast_const(pm);
        let mut scan: usize = 0;
        while scan < out.len() {
            let it = *a.instance(a.type_at(out[scan]).as_data.inst);
            let da = self.p().module_ast_const(it.module);
            let nb = self.mg.push_generics(it.module, da.ext(it.decl).interface_def.generics, pm, &it);
            let bs = da.ext(it.decl).interface_def.bounds;
            let mut ok = true;
            for b in 0..bs.len {
                let bt = da.type_of(da.list(bs)[b as usize]);
                if bt == TYPE_NONE {
                    continue;
                }
                let mut g = TYPE_NONE;
                if !self.mg.ground(it.module, bt, pm, &mut g) {
                    ok = false;
                    break;
                }
                let gd = a.instance(a.type_at(g).as_data.inst).decl;
                let gm = a.instance(a.type_at(g).as_data.inst).module;
                let mut seen = false;
                for k in 0..out.len() {
                    let ki = a.instance(a.type_at(out[k]).as_data.inst);
                    seen = seen || ki.decl == gd && ki.module == gm;
                }
                if !seen {
                    out.push(g);
                }
            }
            self.mg.pop_subs(nb);
            if !ok {
                return self.fail("dyn-super");
            }
            scan += 1;
        }
        return true;
    }

    fn vt_scan_slots(self: &mut Self, pm: ModuleId, sup: &Vector<TypeId>, callee: DefId, iface: NodeId, tsfx: str) (
        u32,
        bool
    ) {
        let has_g = self.p().dyn_gslots.len() != 0;
        let mut k: u32 = 2;
        let mut istem = String::new();
        for si in 0..sup.len() {
            let sy = *self.p().module_ast_const(pm).type_at(sup[si]);
            let it = *self.p().module_ast_const(pm).instance(sy.as_data.inst);
            if has_g {
                istem.clear();
                let _ = self.mg.dyn_stem(pm, &sy, &mut istem);
            }
            let da = self.p().module_ast_const(it.module);
            let ms = da.ext(it.decl).interface_def.items;
            for i in 0..ms.len {
                let mid = da.list(ms)[i as usize];
                if da.at_const(mid).kind != NodeKind::NODE_FUNCTION || da.ext(mid).function.params.len == 0 {
                    continue;
                }
                let fg = da.ext(mid).function.generics;
                if fg.len == 0 {
                    if callee.node != NODE_NONE && tsfx.len() == 0 && it.module == callee.module && it.decl == iface && mid == callee.node {
                        return (k, true);
                    }
                    k += 1;
                } else if has_g {
                    let ng = self.p().dyn_gslots.len();
                    for gi in 0..ng {
                        let slot = self.p().dyn_gslots.at(gi);
                        if slot.method.module != it.module || slot.method.node != mid || slot.iface_stem.as_str() != istem.as_str() {
                            continue;
                        }
                        if callee.node != NODE_NONE && it.module == callee.module && it.decl == iface && mid == callee.node && slot.suffix.as_str() == tsfx {
                            return (k, true);
                        }
                        k += 1;
                    }
                }
            }
        }
        return (k, false);
    }

    pub(package) fn vt_slot_gen(self: &mut Self, pm: ModuleId, t: TypeId, callee: DefId, tsfx: str) u32 {
        let ca = self.p().module_ast_const(callee.module);
        let mn = ca.at_const(ca.ext_name(callee.node)).as_data.name.text;
        if tsfx.len() == 0 && self.p().modules.at(callee.module as usize).source.as_str().slice(
            mn.start as usize,
            mn.end as usize,
        ) == "free" {
            return 0;
        }
        let iface = self.mg.in_interface(callee.module, callee.node);
        let mut sup = Vector::<TypeId>::new();
        if !self.dyn_supers(pm, t, &mut sup) {
            return 0xFFFFFFFF;
        }
        let (k, found) = self.vt_scan_slots(pm, &sup, callee, iface, tsfx);
        return pick(found, k, 0xFFFFFFFF);
    }

    pub(package) fn super_slot(self: &mut Self, pm: ModuleId, t: TypeId, dm: ModuleId, dt: TypeId) u32 {
        let mut sup = Vector::<TypeId>::new();
        if !self.dyn_supers(pm, t, &mut sup) {
            return 0xFFFFFFFF;
        }
        let (mut k, _) = self.vt_scan_slots(pm, &sup, DefId { module: 0, node: NODE_NONE }, NODE_NONE, "");
        let a = self.p().module_ast_const(pm);
        let dy = *self.p().module_ast_const(dm).type_at(dt);
        let dit = *self.p().module_ast_const(dm).instance(dy.as_data.inst);
        for si in 1..sup.len() {
            let it = *a.instance(a.type_at(sup[si]).as_data.inst);
            if it.module == dit.module && it.decl == dit.decl {
                return k;
            }
            k += 1;
        }
        return 0xFFFFFFFF;
    }

    pub(package) fn dyn_iface_inst(self: &mut Self, pm: ModuleId, t: TypeId, callee: DefId, out: &mut TyInstance) bool {
        let iface = self.mg.in_interface(callee.module, callee.node);
        let mut sup = Vector::<TypeId>::new();
        if !self.dyn_supers(pm, t, &mut sup) {
            return false;
        }
        let a = self.p().module_ast_const(pm);
        for k in 0..sup.len() {
            let it = *a.instance(a.type_at(sup[k]).as_data.inst);
            if it.module == callee.module && it.decl == iface {
                *out = it;
                return true;
            }
        }
        return self.fail("dyn-iface");
    }

    fn vt_slots(
        self: &mut Self,
        pm: ModuleId,
        vdt: TypeId,
        it: &TyInstance,
        srm: ModuleId,
        srt: TypeId,
        own: bool,
        am: ModuleId,
        at: TypeId,
        own_pair: &String,
        pair: &String,
        srcc: &String,
        csfx: &String,
        tys: &mut Vector<TypeId>,
        rtys: &mut Vector<TypeId>,
        tabs: &mut String,
        slots: &mut String,
    ) bool {
        let da = self.p().module_ast_const(it.module);
        let conf = if it.n != 0 {
            self.conf_for_args(srm, srt, pm, it)
        } else {
            DefId { module: 0, node: NODE_NONE }
        };
        let nb = self.mg.push_generics(it.module, da.ext(it.decl).interface_def.generics, pm, it);
        let ms = da.ext(it.decl).interface_def.items;
        let self_iface = DefId { module: it.module, node: it.decl };
        let mut raw_rtys = Vector::<TypeId>::new();
        let mut ok = true;
        for i in 0..ms.len {
            if !ok {
                break;
            }
            let mid = da.list(ms)[i as usize];
            let mn = da.at_const(mid);
            if mn.kind != NodeKind::NODE_FUNCTION || da.ext(mid).function.params.len == 0 {
                continue;
            }
            let mut nm = String::new();
            self.mg.ident(it.module, da.at_const(da.ext_name(mid)).as_data.name.text, &mut nm);
            let by_val = self.dyn_is_by_val_self(it.module, mid);
            let use_pair = if by_val {
                own_pair
            } else {
                pair
            };
            let fg = da.ext(mid).function.generics;
            if fg.len == 0 {
                if by_val && !own {
                    slots.push_str(", 0");
                    self.dyl.slots.push(String::new());
                    self.dyl.data.push(false);
                } else {
                    ok = self.slot_types(
                        it.module,
                        da.ext(mid).function.params,
                        da.ext(mid).function.returns,
                        1,
                        tys,
                        &mut raw_rtys,
                    ) && self.dyn_erase_rtys(it.module, &raw_rtys, self_iface, pm, vdt, rtys) && self.dyn_thunk(
                        it.module,
                        mid,
                        tys,
                        &raw_rtys,
                        rtys,
                        1,
                        &nm,
                        use_pair.as_str(),
                        srcc.as_str(),
                        srm,
                        srt,
                        by_val,
                        am,
                        at,
                        self_iface,
                        pm,
                        vdt,
                        conf,
                        csfx.as_str(),
                        IfTargs { m: it.module, at: [] },
                        pm,
                        it,
                        tabs,
                    );
                    if ok {
                        slots.push_str(", ");
                        slots.push_string(use_pair);
                        slots.push_str("__");
                        slots.push_string(&nm);
                    }
                }
            } else {
                let ng = self.p().dyn_gslots.len();
                for gi in 0..ng {
                    if !ok {
                        break;
                    }
                    let slot = self.p().dyn_gslots.at(gi);
                    if slot.method.module != it.module || slot.method.node != mid || slot.iface_stem.as_str() != csfx.as_str() {
                        continue;
                    }
                    if by_val && !own {
                        slots.push_str(", 0");
                        self.dyl.slots.push(String::new());
                        self.dyl.data.push(false);
                        continue;
                    }
                    let nt = slot.ntargs;
                    let targs_arr = slot.targs;
                    let sfx_copy = slot.suffix.clone();
                    let mut mnb: usize = 0;
                    let mut k: u32 = 0;
                    while k < fg.len && k < nt as u32 {
                        self.mg.push_sub(it.module, da.list(fg)[k as usize], it.module, targs_arr[k as usize]);
                        mnb += 1;
                        k += 1;
                    }
                    let mut snm = nm.clone();
                    snm.push_str("__");
                    snm.push_string(&sfx_copy);
                    ok = self.slot_types(
                        it.module,
                        da.ext(mid).function.params,
                        da.ext(mid).function.returns,
                        1,
                        tys,
                        &mut raw_rtys,
                    ) && self.dyn_erase_rtys(it.module, &raw_rtys, self_iface, pm, vdt, rtys) && self.dyn_thunk(
                        it.module,
                        mid,
                        tys,
                        &raw_rtys,
                        rtys,
                        1,
                        &snm,
                        use_pair.as_str(),
                        srcc.as_str(),
                        srm,
                        srt,
                        by_val,
                        am,
                        at,
                        self_iface,
                        pm,
                        vdt,
                        conf,
                        csfx.as_str(),
                        IfTargs { m: it.module, at: targs_arr[0..nt as usize] },
                        pm,
                        it,
                        tabs,
                    );
                    self.mg.pop_subs(mnb);
                    if ok {
                        slots.push_str(", ");
                        slots.push_string(use_pair);
                        slots.push_str("__");
                        slots.push_string(&snm);
                    }
                }
            }
        }
        self.mg.pop_subs(nb);
        return ok;
    }

    fn sole_conformer(self: &mut Self, pm: ModuleId, dt: TypeId, em: &mut ModuleId, st: &mut TypeId) bool {
        let a = self.p().module_ast_const(pm);
        let y = *a.type_at(dt);
        if !self.p().native || y.kind != TypeKind::TYPE_DYN {
            return false;
        }
        let di = *a.instance(y.as_data.inst);
        if di.decl == NODE_NONE {
            return false;
        }
        let iface = DefId { module: di.module, node: di.decl };
        if self.mg.rec_on {
            self.mg.mlog.push(mbe::conf_key(self.p(), iface));
        }
        let row = self.p().sole_conformance(iface);
        if di.n != 0 || row == u64::MAX {
            return false;
        }
        *em = (row >> 32) as ModuleId;
        let ea = self.p().module_ast_const(*em);
        let ed = ea.ext_extend(row as NodeId);
        *st = ea.type_of(ed.target_type);
        return ed.generics.len == 0 && *st != TYPE_NONE;
    }

    pub(package) fn sole_slot_gen(
        self: &mut Self,
        pm: ModuleId,
        dt: TypeId,
        callee: DefId,
        tsfx: str,
        tab: &mut String,
        out: &mut String,
    ) bool {
        let mut em: ModuleId = 0;
        let mut st = TYPE_NONE;
        if !self.sole_conformer(pm, dt, &mut em, &mut st) {
            return false;
        }
        let by_val = self.dyn_is_by_val_self(callee.module, callee.node);
        let own = self.p().module_ast_const(pm).type_at(dt).dyn_owns();
        if by_val && !own {
            return false;
        }
        let e0 = self.err;
        if !self.dyn_pair(pm, dt, em, st, own, 0, TYPE_NONE, out) {
            self.err = e0;
            return false;
        }
        tab.push_string(out);
        tab.push_str("__vtbl");
        if !by_val && own && out.as_str().ends_with("__box") {
            out.truncate(out.len() - 5);
        }
        out.push_str("__");
        let ca = self.p().module_ast_const(callee.module);
        self.mg.ident(callee.module, ca.at_const(ca.ext_name(callee.node)).as_data.name.text, out);
        if tsfx.len() != 0 {
            out.push_str("__");
            out.push_str(tsfx);
        }
        return true;
    }

    pub(package) fn dyn_pair(
        self: &mut Self,
        pm: ModuleId,
        dt: TypeId,
        srm: ModuleId,
        srt: TypeId,
        own: bool,
        am: ModuleId,
        at: TypeId,
        pair: &mut String,
    ) bool {
        if self.mg.rec_on {
            let mut ev = mbe::RecEv::blank(mbe::RK_DYNTAB);
            ev.a = pm;
            ev.b = dt;
            ev.c = srm;
            ev.d = srt;
            ev.h = if own {
                1u64
            } else {
                0
            };
            if at != TYPE_NONE {
                ev.subs.push(mbe::MSub { pnode: NODE_NONE, at: at, lim: 0, pm: 0, am: am });
            }
            self.mg.rec.push(ev);
        }
        let y = *self.p().module_ast_const(pm).type_at(dt);
        if y.kind != TypeKind::TYPE_DYN || !self.dyn_request(pm, dt) {
            return self.fail("dyn-req");
        }
        let mut stem = self.sget();
        let mut src = self.sget();
        let mut ok9 = true;
        if !self.mg.dyn_stem(pm, &y, &mut stem) {
            ok9 = self.fail("dyn-stem");
        } else if !self.mg.type_m(srm, srt, &mut src) {
            ok9 = self.fail("dyn-src");
        } else {
            pair.push_string(&src);
            pair.push_str("__");
            pair.push_string(&stem);
            if own {
                pair.push_str("__box");
            }
            if at != TYPE_NONE {
                pair.push_str("__");
                ok9 = self.mg.type_m(am, at, pair);
            }
            let h = fnv(pair.as_str());
            if !self.dyn_tab_seen.contains(&h) {
                self.dyn_tab_seen.insert(h);
                let od9 = self.mg.owner_dep(srm, srt);
                let own9 = if od9 >= 0 {
                    od9 as ModuleId
                } else {
                    self.p().module_ast_const(pm).instance(y.as_data.inst).module
                };
                if self.lir.is_none() && !self.mg.macro_on && (self.backends[own9 as usize] & BK_LIR) != 0 {
                    self.dyn_due.push(
                        DynDue {
                            pm: pm,
                            dt: dt,
                            srm: srm,
                            srt: srt,
                            own: own,
                            am: am,
                            at: at,
                            pair: pair.clone(),
                            stem: stem.clone(),
                            src: src.clone(),
                            h: h,
                            own9: own9,
                        },
                    );
                } else {
                    let ctx0 = self.mg.mark_ctx;
                    self.mg.mark_ctx = mbe::CTX_INST | own9 as i64;
                    ok9 = ok9 && self.dyn_pair_tabs(pm, dt, srm, srt, own, am, at, pair, &stem, &src, h, own9);
                    self.mg.mark_ctx = ctx0;
                }
            }
        }
        self.sput(src);
        self.sput(stem);
        return ok9;
    }

    fn dyn_pair_tabs(
        self: &mut Self,
        pm: ModuleId,
        dt: TypeId,
        srm: ModuleId,
        srt: TypeId,
        own: bool,
        am: ModuleId,
        at: TypeId,
        pair: &mut String,
        stem: &String,
        src: &String,
        h: u64,
        own9: ModuleId,
    ) bool {
        let sy = *self.p().module_ast_const(srm).type_at(srt);
        let is_clos = sy.kind == TypeKind::TYPE_FUNCTION;
        let saved = replace(&mut self.dyl, DynLir::new(own9, self.lir_on(own9)));
        let ok = self.dyn_pair_tabs_in(pm, dt, srm, srt, own, am, at, pair, stem, src, h, own9, is_clos);
        self.dyl = saved;
        return ok;
    }

    // Emit the C vtable struct initializer and method/drop/size/align thunks for one `(dyn I, T)`
    // concrete pair (`pm`, `dt`, `srm`, `srt`), recording native LIR slots when `dyn_lir` is active.
    fn dyn_pair_tabs_in(
        self: &mut Self,
        pm: ModuleId,
        dt: TypeId,
        srm: ModuleId,
        srt: TypeId,
        own: bool,
        am: ModuleId,
        at: TypeId,
        pair: &mut String,
        stem: &String,
        src: &String,
        h: u64,
        own9: ModuleId,
        is_clos: bool,
    ) bool {
        let y = *self.p().module_ast_const(pm).type_at(dt);
        let mut gdt = dt;
        let mut srcc = String::new();
        let mut ok = self.mg.ground(pm, dt, pm, &mut gdt) && self.mg.ctype(srm, srt, "", &mut srcc);
        let a = self.p().module_ast_const(pm);
        let it = *a.instance(y.as_data.inst);
        let mut tabs = String::new();
        let mut slots = String::new();
        let mut tys = Vector::<TypeId>::new();
        let mut rtys = Vector::<TypeId>::new();
        let mut base_pair = String::new();
        base_pair.push_string(src);
        base_pair.push_str("__");
        base_pair.push_string(stem);
        if ok && it.decl == NODE_NONE {
            if !is_clos {
                ok = self.fail("dyn-fnval");
            }
            if ok {
                ok = self.sig_slot_types(pm, it.args[0], &mut tys, &mut rtys) && self.dyn_thunk(
                    pm,
                    NODE_NONE,
                    &tys,
                    &rtys,
                    &rtys,
                    0,
                    "call",
                    &base_pair,
                    &srcc,
                    srm,
                    srt,
                    false,
                    0,
                    TYPE_NONE,
                    DefId { module: 0, node: NODE_NONE },
                    pm,
                    gdt,
                    DefId { module: 0, node: NODE_NONE },
                    "",
                    IfTargs { m: pm, at: [] },
                    pm,
                    null,
                    &mut tabs,
                );
                slots.push_str(", ");
                slots.push_string(&base_pair);
                slots.push_str("__call");
            }
        } else if ok {
            slots.push_str(", \"");
            slots.push_string(src);
            slots.push_str("\"");
            ok = self.vt_slots(
                pm,
                gdt,
                &it,
                srm,
                srt,
                own,
                am,
                at,
                pair,
                &base_pair,
                &srcc,
                stem,
                &mut tys,
                &mut rtys,
                &mut tabs,
                &mut slots,
            );
            let mut sup = Vector::<TypeId>::new();
            ok = ok && self.dyn_supers(pm, dt, &mut sup);
            for si in 1..sup.len() {
                if !ok {
                    break;
                }
                let sy = *a.type_at(sup[si]);
                let sit = *a.instance(sy.as_data.inst);
                let mut ss = String::new();
                ok = self.mg.dyn_stem(pm, &sy, &mut ss) && self.vt_slots(
                    pm,
                    gdt,
                    &sit,
                    srm,
                    srt,
                    own,
                    am,
                    at,
                    pair,
                    &base_pair,
                    &srcc,
                    &ss,
                    &mut tys,
                    &mut rtys,
                    &mut tabs,
                    &mut slots,
                );
            }
            for si in 1..sup.len() {
                if !ok {
                    break;
                }
                let mut sp = String::new();
                ok = self.dyn_pair(pm, sup[si], srm, srt, own, am, at, &mut sp);
                slots.push_str(", &");
                slots.push_string(&sp);
                slots.push_str("__vtbl");
                sp.push_str("__vtbl");
                self.dyl.slots.push(sp);
                self.dyl.data.push(true);
            }
        }
        let mut fslot = String::from_str("0");
        if ok && own {
            fslot.truncate(0);
            fslot.push_string(pair);
            fslot.push_str("____free");
            tabs.push_str("static void ");
            tabs.push_string(&fslot);
            tabs.push_str("(void *__self) {\n");
            if self.is_destructible(srm, srt) {
                let mut fe = String::new();
                ok = self.free_expr(srm, srt, &mut fe);
                if ok {
                    tabs.push_str("    ");
                    tabs.push_string(&fe);
                    tabs.push_str("((");
                    tabs.push_string(&srcc);
                    tabs.push_str(" *)__self);\n");
                }
            }
            if self.mg.is_zst(srm, srt) {
                tabs.push_str("    (void)__self;\n}\n");
            } else if ok {
                ok = self.emit_dyn_dealloc(srm, srt, &srcc, am, at, &mut tabs);
                tabs.push_str("}\n");
            }
            if ok && self.dyl.ok {
                let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
                self.dyl.ok = l.deref_mut().dyn_free(self, srm, srt, am, at, &fslot, own9);
                self.lir_put(l);
            }
        }
        if ok {
            tabs.push_str("const ");
            tabs.push_string(stem);
            tabs.push_str("__vt ");
            tabs.push_string(pair);
            tabs.push_str("__vtbl = { ");
            tabs.push_string(&fslot);
            tabs.push_string(&slots);
            tabs.push_str(" };\n");
            self.dyn_tabs.push_string(&tabs);
            self.dyn_decls.push_str("extern const ");
            self.dyn_decls.push_string(stem);
            self.dyn_decls.push_str("__vt ");
            self.dyn_decls.push_string(pair);
            self.dyn_decls.push_str("__vtbl;\n");
            self.sh_dyt_k.push(h);
            self.sh_dyt_e.push(self.dyn_tabs.len() as u32);
            self.sh_dyt_e2.push(self.dyn_decls.len() as u32);
            self.dyt_own.push(own9);
            let mut vt = pair.clone();
            vt.push_str("__vtbl");
            if self.dyl.ok {
                let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
                let fs = if own {
                    fslot.as_str()
                } else {
                    ""
                };
                let named = self.p().module_ast_const(pm).instance(y.as_data.inst).decl != NODE_NONE;
                let _ = l.deref_mut().dyn_table(
                    &vt,
                    fnv(stem.as_str()),
                    fs,
                    named,
                    src.as_str(),
                    &self.dyl.slots,
                    &self.dyl.data,
                    own9,
                );
                self.lir_put(l);
            }
            self.dyt_sym.push(vt);
        }
        return ok;
    }

    pub(package) fn emit_test_wrapper(
        self: &mut Self,
        tm: ModuleId,
        func: NodeId,
        wants: u8,
        fx_init: NodeId,
        fx_free: NodeId,
        genv_m: ModuleId,
        genv_init: NodeId,
    ) bool {
        self.err = "";
        let mut fname = String::new();
        let tgt = self.mg.method_target(tm, func);
        if !self.mg.fn_sym(tm, func, tgt, &mut fname) {
            return self.fail("test-sym");
        }
        self.out.push_str("void __sc_test_w_");
        self.out.push_u64(tm);
        self.out.push_str("_");
        self.out.push_u64(func);
        self.out.push_str("(void *__genv) {\n  (void)__genv;\n");
        let mut ok = true;
        let mut fxt = TYPE_NONE;
        let mut fxref = String::from_str("&__fx");
        if (wants & 1) != 0 {
            fxt = self.fn_ret_ty(tm, fx_init);
            if fxt == TYPE_NONE {
                ok = self.fail("test-fx");
            }
            let zst = ok && self.mg.is_zst(tm, fxt);
            let mut dl = String::new();
            if zst {
                fxref.clear();
                ok = self.zst_sentinel_ref(tm, fxt, &mut fxref);
            } else if ok {
                ok = self.mg.ctype(tm, fxt, "__fx", &mut dl);
            }
            if ok {
                let mut isym = String::new();
                ok = self.mg.fn_sym(tm, fx_init, self.mg.method_target(tm, fx_init), &mut isym);
                if ok {
                    self.out.push_str("  ");
                    if !zst {
                        self.out.push_string(&dl);
                        self.out.push_str(" = ");
                    }
                    self.out.push_string(&isym);
                    self.out.push_str("();\n");
                }
            }
        }
        if ok {
            self.out.push_str("  ");
            self.out.push_string(&fname);
            self.out.push_str("(");
            if (wants & 1) != 0 {
                self.out.push_string(&fxref);
            }
            if (wants & 2) != 0 {
                if (wants & 1) != 0 {
                    self.out.push_str(", ");
                }
                let gt = self.fn_ret_ty(genv_m, genv_init);
                let mut gc = String::new();
                ok = gt != TYPE_NONE && self.mg.ctype(genv_m, gt, "", &mut gc);
                if ok {
                    self.out.push_str("(const ");
                    self.out.push_string(&gc);
                    self.out.push_str(" *)__genv");
                } else {
                    let _ = self.fail("test-genv");
                }
            }
            self.out.push_str(");\n");
        }
        if ok && (wants & 1) != 0 && fx_free != NODE_NONE {
            let mut fsym = String::new();
            ok = self.mg.fn_sym(tm, fx_free, self.mg.method_target(tm, fx_free), &mut fsym);
            if ok {
                self.out.push_str("  ");
                self.out.push_string(&fsym);
                self.out.push_str("(");
                self.out.push_string(&fxref);
                self.out.push_str(");\n");
            }
        }
        if ok && (wants & 1) != 0 && self.is_destructible(tm, fxt) {
            let mut fe = String::new();
            ok = self.free_expr(tm, fxt, &mut fe);
            if ok {
                self.out.push_str("  ");
                self.out.push_string(&fe);
                self.out.push_str("(");
                self.out.push_string(&fxref);
                self.out.push_str(");\n");
            }
        }
        self.out.push_str("}\n");
        return ok;
    }

    pub(package) fn emit_test_genv(self: &mut Self, gm: ModuleId, ginit: NodeId, gfree: NodeId) bool {
        self.err = "";
        let gt = self.fn_ret_ty(gm, ginit);
        if gt == TYPE_NONE {
            return self.fail("test-genv");
        }
        let mut gdecl = String::new();
        let mut gc = String::new();
        let mut isym = String::new();
        let mut ok = self.mg.ctype(gm, gt, "", &mut gc) && self.mg.fn_sym(
            gm,
            ginit,
            self.mg.method_target(gm, ginit),
            &mut isym,
        );
        let zst = ok && self.mg.is_zst(gm, gt);
        let mut gref = String::new();
        if zst {
            ok = self.zst_sentinel_ref(gm, gt, &mut gref);
        } else if ok {
            ok = self.mg.ctype(gm, gt, "__sc_genv", &mut gdecl);
        }
        if ok {
            self.out.push_str("void *__sc_test_genv_init(void) { ");
            if zst {
                self.out.push_string(&isym);
                self.out.push_str("(); return ");
                self.out.push_string(&gref);
                self.out.push_str("; }\n");
            } else {
                self.out.push_str("static ");
                self.out.push_string(&gdecl);
                self.out.push_str("; __sc_genv = ");
                self.out.push_string(&isym);
                self.out.push_str("(); return &__sc_genv; }\n");
            }
            self.out.push_str("void __sc_test_genv_free(void *__p) {\n  (void)__p;\n");
            if gfree != NODE_NONE {
                let mut fsym = String::new();
                ok = self.mg.fn_sym(gm, gfree, self.mg.method_target(gm, gfree), &mut fsym);
                if ok {
                    self.out.push_str("  ");
                    self.out.push_string(&fsym);
                    self.out.push_str("((");
                    self.out.push_string(&gc);
                    self.out.push_str(" *)__p);\n");
                }
            }
            if ok && self.is_destructible(gm, gt) {
                let mut fe = String::new();
                ok = self.free_expr(gm, gt, &mut fe);
                if ok {
                    self.out.push_str("  ");
                    self.out.push_string(&fe);
                    self.out.push_str("((");
                    self.out.push_string(&gc);
                    self.out.push_str(" *)__p);\n");
                }
            }
            self.out.push_str("}\n");
        }

        if !ok && self.err.len() == 0 {
            return self.fail("test-genv");
        }
        return ok;
    }

    fn dyn_thunk(
        self: &mut Self,
        dm: ModuleId,
        mid: NodeId,
        ps: &Vector<TypeId>,
        raw_rs: &Vector<TypeId>,
        rs: &Vector<TypeId>,
        start: u32,
        name: str,
        pair: str,
        srcc: str,
        srm: ModuleId,
        srt: TypeId,
        by_val: bool,
        am: ModuleId,
        at: TypeId,
        self_iface: DefId,
        vpm: ModuleId,
        vdt: TypeId,
        conf: DefId,
        csfx: str,
        tg: IfTargs,
        wm: ModuleId,
        want: *const TyInstance,
        tabs: &mut String,
    ) bool {
        let need_conv = self_iface.node != NODE_NONE && self.dyn_rtys_need_conv(dm, raw_rs, self_iface);
        let mut ret = String::new();
        let mut rt = TYPE_NONE;
        let mut ok = self.dyn_ret(dm, rs, &mut ret, &mut rt);
        let is_void = ret.as_str() == "void";
        // Ensure all referenced dyn vtables for `Self` return erasure are emitted before taking `self.lir`
        // and before pushing `Self := (srm, srt)` onto `self.mg.subs`.
        if ok && need_conv {
            for ri in 0..raw_rs.len() {
                if !self.ensure_dyn_ret_pairs(dm, raw_rs[ri], self_iface, srm, srt, vpm, vdt) {
                    ok = false;
                    break;
                }
            }
        }
        let mut head = String::new();
        let mut hdecl: usize = 0;
        if ok {
            head.push_str("static ");
            head.push_string(&ret);
            head.push_str(" ");
            hdecl = head.len();
            head.push_str(pair);
            head.push_str("__");
            head.push_str(name);
            head.push_str("(void *__self");
            for i in 0..ps.len() {
                if !ok {
                    break;
                }
                if self.mg.is_zst(dm, ps[i]) {
                    continue;
                }
                head.push_str(", ");
                let mut an = String::from_str("_a");
                an.push_u64(start as u64 + i as u64);
                ok = self.mg.param_ctype(dm, ps[i], &an, &mut head);
            }
        }
        let sy = *self.p().module_ast_const(srm).type_at(srt);
        if ok {
            head.push_str(")");
            ok = self.fn_decl(dm, rt, hdecl - ret.len() - 1, hdecl, &mut head);
        }
        let mut csym = String::new();
        let mut env = true;
        if ok {
            let sa = self.p().module_ast_const(sy.module);
            if sy.kind == TypeKind::TYPE_FUNCTION && sa.closure_fact_ref(sy.as_data.decl).is_none() {
                ok = self.mg.fn_sym(
                    sy.module,
                    sy.as_data.decl,
                    self.mg.method_target(sy.module, sy.as_data.decl),
                    &mut csym,
                );
                env = false;
            } else if sy.kind == TypeKind::TYPE_FUNCTION {
                if !self.mg.closure_sym_ty(srm, &sy, &mut csym) {
                    ok = self.fail("dyn-thunk");
                }
                env = self.p().module_ast_const(sy.module).closure_fact_ref(sy.as_data.decl).unwrap().ncaps != 0;
            } else if mid == NODE_NONE {
                ok = self.fail("dyn-thunk");
            } else {
                ok = self.iface_target_sym(
                    srm,
                    srt,
                    DefId { module: dm, node: mid },
                    conf,
                    csfx,
                    tg,
                    wm,
                    want,
                    &mut csym,
                );
            }
        }
        if ok {
            head.push_str(" {\n");
            let self_zst = by_val && self.mg.is_zst(srm, srt);
            if by_val {
                if self_zst {
                    head.push_str("  (void)__self;\n");
                } else {
                    let mut vdecl = String::new();
                    ok = self.mg.ctype(srm, srt, "__val", &mut vdecl);
                    if ok {
                        head.push_str("  ");
                        head.push_string(&vdecl);
                        if self.mg.arr_result(srm, srt) {
                            head.push_str("; memcpy(&__val, __self, sizeof(__val));\n");
                        } else {
                            head.push_str(" = *(");
                            head.push_str(srcc);
                            head.push_str(" *)__self;\n");
                        }
                        ok = self.emit_dyn_dealloc(srm, srt, srcc, am, at, &mut head);
                    }
                }
            }
            // Build concrete call expression `<csym>(...)`.
            let mut call_expr = String::new();
            call_expr.push_string(&csym);
            call_expr.push_str("(");
            let mut has_arg = false;
            if env {
                if by_val {
                    if !self_zst {
                        call_expr.push_str("__val");
                        has_arg = true;
                    }
                } else {
                    call_expr.push_str("(");
                    call_expr.push_str(srcc);
                    call_expr.push_str(" *)__self");
                    has_arg = true;
                }
            }
            for i in 0..ps.len() {
                if self.mg.is_zst(dm, ps[i]) {
                    continue;
                }
                if has_arg {
                    call_expr.push_str(", ");
                }
                has_arg = true;
                call_expr.push_str("_a");
                call_expr.push_u64(start as u64 + i as u64);
            }
            call_expr.push_str(")");
            if ok && !need_conv {
                head.push_str("  ");
                if !is_void {
                    head.push_str("return ");
                }
                head.push_string(&call_expr);
                head.push_str(";\n}\n");
            } else if ok {
                // Push `Self := (srm, srt)` while emitting the concrete call result and conversion.
                self.mg.push_sub(self_iface.module, self_iface.node, srm, srt);
                let mut rret = String::new();
                let mut rrt = TYPE_NONE;
                ok = self.dyn_ret(dm, raw_rs, &mut rret, &mut rrt);
                let raw_void = rret.as_str() == "void";
                if ok {
                    if raw_void {
                        head.push_str("  ");
                        head.push_string(&call_expr);
                        head.push_str(";\n");
                    } else {
                        let mut rdecl = String::new();
                        if raw_rs.len() > 1 || raw_rs.len() == 1 && self.mg.arr_result(dm, raw_rs[0]) {
                            rdecl.push_string(&rret);
                            rdecl.push_str(" __r");
                        } else {
                            ok = self.mg.ctype(dm, raw_rs[0], "__r", &mut rdecl);
                        }
                        if ok {
                            head.push_str("  ");
                            head.push_string(&rdecl);
                            head.push_str(" = ");
                            head.push_string(&call_expr);
                            head.push_str(";\n");
                        }
                    }
                }
                if ok && !is_void {
                    let mut odecl = String::new();
                    if rs.len() > 1 || rs.len() == 1 && self.mg.arr_result(dm, rs[0]) {
                        odecl.push_string(&ret);
                        odecl.push_str(" __out");
                    } else {
                        ok = self.mg.ctype(dm, rs[0], "__out", &mut odecl);
                    }
                    if ok {
                        head.push_str("  ");
                        head.push_string(&odecl);
                        head.push_str(" = {0};\n");
                        if rs.len() == 1 {
                            ok = self.emit_dyn_ret_conv(
                                dm,
                                raw_rs[0],
                                rs[0],
                                self_iface,
                                srm,
                                srt,
                                srcc,
                                vpm,
                                vdt,
                                "__r",
                                "__out",
                                0,
                                &mut head,
                            );
                        } else {
                            for k in 0..rs.len() {
                                if self.mg.is_zst(dm, rs[k]) {
                                    continue;
                                }
                                let mut ssub = String::from_str("__r._");
                                ssub.push_u64(k as u64);
                                let mut dsub = String::from_str("__out._");
                                dsub.push_u64(k as u64);
                                if !self.emit_dyn_ret_conv(
                                    dm,
                                    raw_rs[k],
                                    rs[k],
                                    self_iface,
                                    srm,
                                    srt,
                                    srcc,
                                    vpm,
                                    vdt,
                                    &ssub,
                                    &dsub,
                                    0,
                                    &mut head,
                                ) {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if ok {
                            head.push_str("  return __out;\n");
                        }
                    }
                }
                head.push_str("}\n");
                self.mg.pop_subs(1);
            }
            if ok && self.dyl.ok {
                if sy.kind == TypeKind::TYPE_FUNCTION && env {
                    self.dyl.slots.push(csym);
                    self.dyl.data.push(false);
                } else {
                    let mut ts = String::from_str(pair);
                    ts.push_str("__");
                    ts.push_str(name);
                    let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
                    self.dyl.ok = l.deref_mut().dyn_thunk_ex(
                        self,
                        dm,
                        ps,
                        raw_rs,
                        rs,
                        &ts,
                        &csym,
                        env,
                        by_val,
                        need_conv,
                        self_iface,
                        srm,
                        srt,
                        am,
                        at,
                        vpm,
                        vdt,
                        self.dyl.unit,
                    );
                    self.lir_put(l);
                    self.dyl.slots.push(ts);
                    self.dyl.data.push(false);
                }
            }
        }
        if ok {
            tabs.push_str("#ifndef __SC_THUNK_");
            tabs.push_str(pair);
            tabs.push_str("__");
            tabs.push_str(name);
            tabs.push_str("\n#define __SC_THUNK_");
            tabs.push_str(pair);
            tabs.push_str("__");
            tabs.push_str(name);
            tabs.push_str("\n");
            tabs.push_string(&head);
            tabs.push_str("#endif\n");
        }
        return ok;
    }

    pub(module) fn unify_bind(
        self: &mut Self,
        dm: ModuleId,
        dt: TypeId,
        am0: ModuleId,
        at0: TypeId,
        gm: ModuleId,
        gens: NodeList,
        out_p: &mut Vector<NodeId>,
        out_m: &mut Vector<ModuleId>,
        out_t: &mut Vector<TypeId>,
        depth: u32,
    ) {
        if depth > 8 || dt == TYPE_NONE || at0 == TYPE_NONE {
            return;
        }
        let mut am = am0;
        let mut at = at0;
        let _ = self.mg.resolve(am0, at0, &mut am, &mut at);
        let dy = *self.p().module_ast_const(dm).type_at(dt);
        let ay = *self.p().module_ast_const(am).type_at(at);
        if dy.kind == TypeKind::TYPE_GENERIC {
            let ga = self.p().module_ast_const(gm);
            for i in 0..gens.len {
                if dy.module == gm && dy.as_data.decl == ga.list(gens)[i as usize] {
                    out_p.push(dy.as_data.decl);
                    out_m.push(am);
                    out_t.push(at);
                    return;
                }
            }
            return;
        }
        if dy.kind == TypeKind::TYPE_REFERENCE || dy.kind == TypeKind::TYPE_POINTER {
            let mut at2 = at;
            if ay.kind == TypeKind::TYPE_REFERENCE || ay.kind == TypeKind::TYPE_POINTER {
                at2 = ay.as_data.elem;
            }
            self.unify_bind(dm, dy.as_data.elem, am, at2, gm, gens, out_p, out_m, out_t, depth + 1);
            return;
        }
        if dy.kind == ay.kind && dy.arr_like() {
            if dy.kind != TypeKind::TYPE_MASK {
                self.unify_bind(
                    dm,
                    dy.as_data.arr.elem,
                    am,
                    ay.as_data.arr.elem,
                    gm,
                    gens,
                    out_p,
                    out_m,
                    out_t,
                    depth + 1,
                );
            }
            if dy.is_vec() || dy.arr_sym() && ay.arr_sym() {
                self.unify_bind(
                    dm,
                    dy.as_data.arr.len,
                    am,
                    ay.as_data.arr.len,
                    gm,
                    gens,
                    out_p,
                    out_m,
                    out_t,
                    depth + 1,
                );
            } else if dy.arr_sym() {
                let ly = *self.p().module_ast_const(dm).type_at(dy.as_data.arr.len);
                if ly.kind == TypeKind::TYPE_GENERIC && ly.module == gm {
                    let bt = self.p().const_param_bt(gm, ly.as_data.decl);
                    // Safety: `module_ast_ptr(am)` is valid for serial const-argument materialization.
                    let ct = unsafe (*self.p().module_ast_ptr(am)).const_value(ay.as_data.arr.len, bt);
                    self.unify_bind(dm, dy.as_data.arr.len, am, ct, gm, gens, out_p, out_m, out_t, depth + 1);
                }
            }
            return;
        }
        if dy.kind == TypeKind::TYPE_INSTANCE && ay.kind == TypeKind::TYPE_INSTANCE {
            let dit = *self.p().module_ast_const(dm).instance(dy.as_data.inst);
            let ait = *self.p().module_ast_const(am).instance(ay.as_data.inst);
            if dit.module == ait.module && dit.decl == ait.decl {
                let mut k: u8 = 0;
                while k < dit.n && k < ait.n {
                    self.unify_bind(
                        dm,
                        dit.args[k as usize],
                        am,
                        ait.args[k as usize],
                        gm,
                        gens,
                        out_p,
                        out_m,
                        out_t,
                        depth + 1,
                    );
                    k += 1;
                }
            }
        }
    }

    pub(package) fn conv_sym(
        self: &mut Self,
        b: &ir::CoreBody,
        callee: DefId,
        arg_ty: TypeId,
        target_ty: TypeId,
        dst: &mut String,
    ) bool {
        let ca = self.p().module_ast_const(callee.module);
        let tgt = self.mg.method_target(callee.module, callee.node);
        let mut rpm = b.module;
        let rit = self.recv_inst(b, target_ty, tgt, &mut rpm);
        if rit.decl == NODE_NONE {
            return self.fail("conv-recv");
        }
        let gens = ca.ext(callee.node).function.generics;
        let ps = ca.ext(callee.node).function.params;
        let mut bp = Vector::<NodeId>::new();
        let mut bm = Vector::<ModuleId>::new();
        let mut bt = Vector::<TypeId>::new();
        if ps.len != 0 {
            let p0 = ca.list(ps)[0];
            let mut arm = b.module;
            let mut art = arg_ty;
            self.rty(b, arg_ty, &mut arm, &mut art);
            self.unify_bind(callee.module, ca.type_of(p0), arm, art, callee.module, gens, &mut bp, &mut bm, &mut bt, 0);
        }
        if bp.len() as u32 < gens.len {
            let rt0 = self.fn_ret_ty(callee.module, callee.node);
            if rt0 != TYPE_NONE {
                let mut tm0 = b.module;
                let mut tt0 = target_ty;
                self.rty(b, target_ty, &mut tm0, &mut tt0);
                self.unify_bind(callee.module, rt0, tm0, tt0, callee.module, gens, &mut bp, &mut bm, &mut bt, 0);
            }
        }
        if bp.len() as u32 != gens.len {
            return self.fail("conv-bind");
        }
        let mut sym = String::new();
        if !self.mg.inst_name(rpm, &rit, &mut sym) {
            return self.fail("conv-inst");
        }
        self.mg.mark_used(callee.module);
        sym.push_str("__");
        self.mg.ident(callee.module, ca.at_const(ca.ext_name(callee.node)).as_data.name.text, &mut sym);
        let mut sfx = String::new();
        let mut sok = true;
        for i in 0..bp.len() {
            sfx.push_str("__");
            if !self.mg.type_m(bm[i], bt[i], &mut sfx) {
                sok = false;
                break;
            }
        }
        if !sok {
            return self.fail("conv-targ");
        }
        sym.push_string(&sfx);
        if self.collect_demand && !ca.ext(callee.node).function.is_extern() && ca.ext(callee.node).function.body != NODE_NONE {
            let mut snap = mbe::subs_copy(&self.mg.subs);
            let g0 = snap.len() as u32;
            let ext = self.mg.extend_of(callee.module, callee.node);
            self.bind_recv(&mut snap, callee.module, ext, rpm, &rit);
            for i in 0..bp.len() {
                self.push_bind(&mut snap, callee.module, bp[i], bm[i], bt[i], g0);
            }
            let d9 = Demand { def: callee, sym: sym.clone(), dk: 0, subs: snap, sfx: sfx };
            self.rec_demand(&d9, 0, 0);
            self.demand.push(d9);
        }
        dst.push_string(&sym);
        return true;
    }

    fn safepoints_on(self: &mut Self, m: ModuleId) bool {
        if self.uses_tasks == 0 {
            self.uses_tasks = 1;
            if self.p().find("std::parallel::runtime") >= 0 {
                self.uses_tasks = 2;
            }
        }
        if self.uses_tasks != 2 {
            return false;
        }
        if m as usize < self.p().modules.len() {
            return !loader::runtime_path(&self.p().modules.at(m as usize).path);
        }
        return true;
    }

    pub(package) fn ticks_on(self: &mut Self, b: &ir::CoreBody) bool {
        if !self.safepoints_on(b.module) {
            return false;
        }
        if !b.inst_ticks {
            return true;
        }
        let ow = b.owner;
        for i in 0..self.mg.subs.len() {
            let sb = *self.mg.subs.at(i);
            if sb.pm != ow.module {
                continue;
            }
            let mut rm = sb.am;
            let mut rt = sb.at;
            if !self.mg.resolve(sb.am, sb.at, &mut rm, &mut rt) {
                return true;
            }
            if self.user_type(rm, rt, 0) && (self.param_has_method_bound(sb.pm, sb.pnode) || self.is_destructible(
                rm,
                rt,
            )) {
                return true;
            }
        }
        return false;
    }

    pub(package) fn lir_done(self: &mut Self) Option<Box<lw::Lower>> {
        assert(
            self.blk_due.len() == 0 && self.dyn_due.len() == 0,
            "cemit: the lowering left demands when the LIR leaves",
        );
        return replace(&mut self.lir, Option::<Box<lw::Lower>>::None);
    }

    pub(package) fn lir_put(self: &mut Self, l: Box<lw::Lower>) {
        self.lir = Some(l);
        let mut i: usize = 0;
        while i < self.blk_due.len() {
            let d = self.blk_due[i];
            i += 1;
            self.blk_lir(d);
        }
        self.blk_due.truncate(0);
        if self.dyn_flushing {
            return;
        }
        self.dyn_flushing = true;
        let mut k: usize = 0;
        while k < self.dyn_due.len() {
            let d = self.dyn_due.at(k);
            let mut pair = d.pair.clone();
            let stem = d.stem.clone();
            let src = d.src.clone();
            let own9 = d.own9;
            let ctx0 = self.mg.mark_ctx;
            self.mg.mark_ctx = mbe::CTX_INST | own9 as i64;
            let _ = self.dyn_pair_tabs(d.pm, d.dt, d.srm, d.srt, d.own, d.am, d.at, &mut pair, &stem, &src, d.h, own9);
            k += 1;
            self.mg.mark_ctx = ctx0;
        }
        self.dyn_due.truncate(0);
        self.dyn_flushing = false;
    }

    pub(package) fn note_free(self: &mut Self, rm: ModuleId, rt: TypeId, sym: str) {
        let h = fnv(sym);
        let fresh = !self.glue_seen.contains(&h);
        if !fresh && !self.mg.rec_on {
            return;
        }
        if fresh {
            self.glue_seen.insert(h);
        }
        let n = sym.len();
        if n > 9 && sym.slice(n - 9, n) == "__free__d" {
            let ge = GlueEnv { subs: mbe::subs_copy(&self.mg.subs) };
            if self.mg.rec_on && self.mg.rec_dup_once(h ^ 7) {
                let mut ev = mbe::RecEv::blank(mbe::RK_GLUE);
                ev.h = h;
                ev.a = rm;
                ev.d = rt;
                ev.s1 = String::from_str(sym);
                ev.subs = mbe::subs_copy(&ge.subs);
                self.mg.rec.push(ev);
            }
            if fresh {
                self.glue_envs.push(ge);
                self.glue.push(
                    StatRef {
                        em: rm,
                        def: DefId { module: 0, node: NODE_NONE },
                        sym: String::from_str(sym),
                        ty: rt,
                        args: Vector::<mbe::MSub>::new(),
                    },
                );
                if self.sh_on {
                    self.sh_glue_k.push(h);
                    self.sh_glue_v.push(self.glue.len() as u32);
                }
            }
            return;
        }
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return;
        }
        let it = *a.instance(y.as_data.inst);
        let da = self.p().module_ast_const(it.module);
        let mut ext = NODE_NONE;
        let mid = self.mg.free_method(it.module, it.decl, &mut ext);
        if mid == NODE_NONE || da.ext(mid).function.body == NODE_NONE {
            return;
        }
        let mut snap = mbe::subs_copy(&self.mg.subs);
        self.bind_recv(&mut snap, it.module, ext, rm, &it);
        let mut sfx = String::new();
        let ok = self.mg.args_m(rm, &it, it.n, &mut sfx);
        if ok {
            let d9 = Demand {
                def: DefId { module: it.module, node: mid },
                sym: String::from_str(sym),
                subs: snap,
                sfx: sfx,
            };
            self.rec_demand(&d9, h, 2);
            if fresh {
                self.demand.push(d9);
            }
        }
    }

    pub(package) fn user_free_covers(self: &mut Self, rm: ModuleId, rt: TypeId) bool {
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return true;
        }
        let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
        let mut ext = NODE_NONE;
        if self.mg.free_method(it.module, it.decl, &mut ext) == NODE_NONE {
            return true;
        }
        let da = self.p().module_ast_const(it.module);
        let gens = da.ext(ext).extend_def.generics;
        let mut k: u32 = 0;
        while k < gens.len && k < it.n as u32 {
            let gid = da.list(gens)[k as usize];
            if self.param_has_free_bound(it.module, gid) && !self.bound_destructible(rm, it.args[k as usize]) {
                return false;
            }
            k += 1;
        }
        return true;
    }

    fn param_has_free_bound(self: &Self, m: ModuleId, gp: NodeId) bool {
        let a = self.p().module_ast_const(m);
        let bs = a.ext(gp).generic_param.bounds;
        for i in 0..bs.len {
            let bd = a.resolution_def(a.list(bs)[i as usize]);
            if bd.node == NODE_NONE {
                continue;
            }
            if self.p().is_prelude_item(bd, "Free") {
                return true;
            }
        }
        return false;
    }

    pub(package) fn is_destructible(self: &mut Self, rm: ModuleId, rt: TypeId) bool {
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        let mut memo = y.kind != TypeKind::TYPE_FUNCTION && a.type_concrete(rt);
        if memo && (y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM) {
            memo = self.p().module_ast_const(y.module).ext(y.as_data.decl).aggregate.generics.len == 0;
        }
        let key = skey_mix(0, rm as u64 << 32 | rt as u64);
        if memo {
            switch self.destr_memo.get(&key) {
                Some(v) => {
                    return *v != 0;
                },
                None => {},
            }
        }
        let r = self.is_destructible_raw(rm, rt, &y);
        if memo {
            self.destr_memo.insert(
                key,
                if r {
                    1u64
                } else {
                    0u64
                },
            );
        }
        return r;
    }

    fn is_destructible_raw(self: &mut Self, rm: ModuleId, rt: TypeId, y: &Ty) bool {
        let a = self.p().module_ast_const(rm);
        if y.kind == TypeKind::TYPE_DYN {
            return y.dyn_owns();
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.mg.arr_len(rm, y) != 0 && self.is_destructible(rm, y.as_data.arr.elem);
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            let fa = self.p().module_ast_const(y.module);
            let cf = switch fa.closure_fact_ref(y.as_data.decl) {
                Some(cf) => *cf,
                None => {
                    return false;
                },
            };
            let caps = fa.caps_slice(&cf);
            let by_ptr = cf.mut_caps | cf.ref_caps;
            let cn = self.mg.push_closure_subs(rm, y);
            let mut destr = false;
            for i in 0..cf.ncaps {
                if (by_ptr >> i as u64 & 1u64) != 0 {
                    continue;
                }
                let cty = caps[i as usize].ty;
                if cty == TYPE_NONE {
                    continue;
                }
                let mut crm = y.module;
                let mut crt = cty;
                if !self.mg.resolve(y.module, cty, &mut crm, &mut crt) {
                    continue;
                }
                if self.is_destructible(crm, crt) {
                    destr = true;
                    break;
                }
            }
            if cn != 0 {
                self.mg.pop_subs(cn);
            }
            return destr;
        }
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let mut ftg = DefId { module: 0, node: NODE_NONE };
        if self.mg.find_method(rm, rt, "free", &mut ftg).node != NODE_NONE && self.user_free_covers(rm, rt) {
            return true;
        }
        let decl = self.agg_decl_res(rm, rt);
        if decl == NODE_NONE {
            return false;
        }
        let am = self.agg_module_res(rm, rt);
        let da = self.p().module_ast_const(am);
        let ms2 = da.ext(decl).aggregate.members;
        let mut nb: usize = 0;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            nb = self.mg.push_generics(am, da.ext(decl).aggregate.generics, rm, &it);
        }
        let mut res = false;
        let is_tuple = da.ext_agg(decl).is_tuple;
        for i in 0..ms2.len {
            let fid = da.list(ms2)[i as usize];
            let fk = da.at_const(fid).kind;
            if fk == NodeKind::NODE_FIELD || is_tuple {
                let type_node = if is_tuple {
                    fid
                } else {
                    da.at_const(fid).as_data.field.ty
                };
                let fty = da.type_of(type_node);
                if fty != TYPE_NONE {
                    if self.bound_destructible(am, fty) {
                        res = true;
                        break;
                    }
                }
            } else if fk == NodeKind::NODE_VARIANT {
                let pl = da.at_const(fid).as_data.variant.payload;
                for k in 0..pl.len {
                    let pid = da.list(pl)[k as usize];
                    let pty = da.type_of(pid);
                    if pty != TYPE_NONE {
                        if self.bound_destructible(am, pty) {
                            res = true;
                            break;
                        }
                    }
                }
                if res {
                    break;
                }
            }
        }
        self.mg.pop_subs(nb);
        return res;
    }

    fn bound_destructible(self: &mut Self, m: ModuleId, t: TypeId) bool {
        let mut rm = m;
        let mut rt = t;
        let mut env: usize = 0;
        if !self.mg.resolve_env(m, t, &mut rm, &mut rt, &mut env) {
            return false;
        }
        let h0 = self.mg.hide_from(env, rm, rt);
        let r = self.is_destructible(rm, rt);
        self.mg.unhide(h0);
        return r;
    }

    fn free_stmt(self: &mut Self, rm: ModuleId, rt: TypeId, lv: &String, depth: u32, out: &mut String) bool {
        if self.p().module_ast_const(rm).type_at(rt).kind == TypeKind::TYPE_ARRAY {
            return self.array_free(rm, rt, lv, depth, out);
        }
        if !self.free_expr(rm, rt, out) {
            return false;
        }
        if self.mg.is_zst(rm, rt) {
            out.push_str("(");
            let _ = self.zst_sentinel_ref(rm, rt, out);
            out.push_str(");");
            return true;
        }
        out.push_str("(&");
        out.push_string(lv);
        out.push_str(");");
        return true;
    }

    pub(module) fn array_free(self: &mut Self, rm: ModuleId, rt: TypeId, lv: &String, depth: u32, out: &mut String) bool {
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let mut em = rm;
        let mut et = y.as_data.arr.elem;
        if !self.mg.resolve(rm, y.as_data.arr.elem, &mut em, &mut et) {
            return self.fail("drop-array");
        }
        let mut iv = String::from_str("__sc_i");
        iv.push_u64(depth);
        out.push_str("for (size_t ");
        out.push_string(&iv);
        out.push_str(" = 0; ");
        out.push_string(&iv);
        let n = self.mg.arr_len(rm, &y);
        if n < 0 {
            return self.fail("drop-array");
        }
        out.push_str(" < ");
        out.push_u64(n as u64);
        out.push_str("; ");
        out.push_string(&iv);
        out.push_str("++) { ");
        let mut ev = lv.clone();
        ev.push_str("[");
        ev.push_string(&iv);
        ev.push_str("]");
        if !self.free_stmt(em, et, &ev, depth + 1, out) {
            return false;
        }
        out.push_str(" }");
        return true;
    }

    pub(package) fn free_expr(self: &mut Self, rm: ModuleId, rt: TypeId, out: &mut String) bool {
        let mk = out.len();
        let yd = *self.p().module_ast_const(rm).type_at(rt);
        if yd.kind == TypeKind::TYPE_DYN {
            if !self.dyn_request(rm, rt) {
                return false;
            }
            if !self.mg.dyn_stem(rm, &yd, out) {
                return self.fail("dyn-stem");
            }
            out.push_str("__dyn_free");
            return true;
        }
        let user = self.user_free_covers(rm, rt);
        if !self.mg.free_target(rm, rt, user, out) {
            return false;
        }
        self.note_free(rm, rt, out.as_str().slice(mk, out.len()));
        return true;
    }

    pub(package) fn emit_glue(self: &mut Self, idx: usize) bool {
        let gn0 = self.glue_envs.at(idx).subs.len();
        for gi in 0..gn0 {
            let sb0 = *self.glue_envs.at(idx).subs.at(gi);
            self.mg.push_msub(sb0);
        }
        let ok0x = !self.spells(self.glue.at(idx).em) || self.emit_glue_inner(idx);
        if ok0x && self.lir_on(self.glue.at(idx).em) {
            let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
            let sym = self.glue.at(idx).sym.clone();
            let none: []NodeId = [];
            let _ = l.deref_mut().glue(self, self.glue.at(idx).em, self.glue.at(idx).ty, &sym, "", none);
            self.lir_put(l);
        }
        self.mg.pop_subs(gn0);
        return ok0x;
    }

    // Emit one queued drop-glue function (`self.glue[idx]`) recursively invoking `Free::free` and
    // dropping fields or active enum payloads in reverse declaration order.
    fn emit_glue_inner(self: &mut Self, idx: usize) bool {
        let rm = self.glue.at(idx).em;
        let rt = self.glue.at(idx).ty;
        let sym = self.glue.at(idx).sym.clone();
        self.err = "";
        let mut head = String::new();
        let ok0 = self.ty_c(rm, rt, "", &mut head);
        if ok0 {
            self.out.push_str("void ");
            self.out.push_string(&sym);
            self.out.push_str("(");
            self.out.push_string(&head);
            self.out.push_str(" *const self) {\n");
        }
        if !ok0 {
            return false;
        }
        {
            let a9 = self.p().module_ast_const(rm);
            let y9 = *a9.type_at(rt);
            if y9.kind == TypeKind::TYPE_FUNCTION {
                return self.emit_closure_glue(rm, &y9);
            }
        }
        let decl = self.agg_decl_res(rm, rt);
        if decl == NODE_NONE {
            self.out.push_str("}\n");
            return true;
        }
        let am = self.agg_module_res(rm, rt);
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        let da = self.p().module_ast_const(am);
        let mut nb: usize = 0;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            nb = self.mg.push_generics(am, da.ext(decl).aggregate.generics, rm, &it);
        }
        let ms = da.ext(decl).aggregate.members;
        let is_enum = da.at_const(decl).kind == NodeKind::NODE_ENUM;
        let mut body = String::new();
        let mut ok = true;
        if is_enum {
            if self.p().module_ast_const(am).enum_has_payload(decl) {
                let mut ns = NODE_NONE;
                let mut nn = NODE_NONE;
                let nk = self.mg.niche(am, decl, &mut ns, &mut nn);
                if nk.kind != lay::NK_NONE {
                    body.push_str("  switch (");
                    self.mg.niche_discr(am, decl, ns, nn, nk, "self", true, &mut body);
                    body.push_str(") {\n");
                } else {
                    body.push_str("  switch (self->tag) {\n");
                }
                for i in 0..ms.len {
                    if !ok {
                        break;
                    }
                    let vid = da.list(ms)[i as usize];
                    let vn = da.at_const(vid);
                    if vn.kind != NodeKind::NODE_VARIANT || vn.as_data.variant.payload.len == 0 {
                        continue;
                    }
                    let mut any = String::new();
                    let pl = vn.as_data.variant.payload;
                    for k in 0..pl.len {
                        if !ok {
                            break;
                        }
                        let pid = da.list(pl)[k as usize];
                        let pty = da.type_of(pid);
                        if pty == TYPE_NONE {
                            continue;
                        }
                        let mut prm = am;
                        let mut prt = pty;
                        if !self.mg.resolve(am, pty, &mut prm, &mut prt) || !self.is_destructible(prm, prt) {
                            continue;
                        }
                        let mut lv = String::from_str("self->payload.");
                        self.mg.ident(am, da.at_const(vn.as_data.variant.name).as_data.name.text, &mut lv);
                        if da.at_const(pid).kind == NodeKind::NODE_FIELD {
                            lv.push_str(".");
                            self.mg.ident(
                                am,
                                da.at_const(da.at_const(pid).as_data.field.name).as_data.name.text,
                                &mut lv,
                            );
                        } else {
                            lv.push_str("._");
                            lv.push_u64(k);
                        }
                        any.push_str("    ");
                        ok = self.free_stmt(prm, prt, &lv, 0, &mut any);
                        any.push_str("\n");
                    }
                    if ok && any.len() != 0 {
                        let mut tag = String::new();
                        self.mg.enum_tag(am, decl, vid, &mut tag);
                        body.push_str("  case ");
                        body.push_string(&tag);
                        body.push_str(":\n");
                        body.push_string(&any);
                        body.push_str("    break;\n");
                    }
                }
                body.push_str("  default: break;\n  }\n");
            }
        } else {
            let is_tuple = da.ext_agg(decl).is_tuple;
            for i in 0..ms.len {
                if !ok {
                    break;
                }
                let fid = da.list(ms)[i as usize];
                if !is_tuple && da.at_const(fid).kind != NodeKind::NODE_FIELD {
                    continue;
                }
                let type_node = if is_tuple {
                    fid
                } else {
                    da.at_const(fid).as_data.field.ty
                };
                let fty = da.type_of(type_node);
                if fty == TYPE_NONE {
                    continue;
                }
                let mut frm = am;
                let mut frt = fty;
                if !self.mg.resolve(am, fty, &mut frm, &mut frt) || !self.is_destructible(frm, frt) {
                    continue;
                }
                let mut lv = String::from_str("self->");
                if is_tuple {
                    lv.push_str("_");
                    lv.push_u64(i);
                } else {
                    self.mg.ident(am, da.at_const(da.at_const(fid).as_data.field.name).as_data.name.text, &mut lv);
                }
                body.push_str("  ");
                ok = self.free_stmt(frm, frt, &lv, 0, &mut body);
                body.push_str("\n");
            }
        }
        self.mg.pop_subs(nb);
        if ok {
            self.out.push_string(&body);
            self.out.push_str("}\n");
        }
        return ok;
    }

    fn emit_closure_glue(self: &mut Self, rm: ModuleId, y: &Ty) bool {
        let fa = self.p().module_ast_const(y.module);
        let cf = switch fa.closure_fact_ref(y.as_data.decl) {
            Some(cf) => *cf,
            None => {
                return self.fail("closure-glue");
            },
        };
        let caps = fa.caps_slice(&cf);
        let by_ptr = cf.mut_caps | cf.ref_caps;
        let cn = self.mg.push_closure_subs(rm, y);
        let mut body = String::new();
        let mut ok = true;
        for i in 0..cf.ncaps {
            if !ok {
                break;
            }
            if (by_ptr >> i as u64 & 1u64) != 0 {
                continue;
            }
            let cty = caps[i as usize].ty;
            if cty == TYPE_NONE {
                continue;
            }
            let mut crm = y.module;
            let mut crt = cty;
            if !self.mg.resolve(y.module, cty, &mut crm, &mut crt) || !self.is_destructible(crm, crt) {
                continue;
            }
            let csp = caps[i as usize].name;
            if csp.end <= csp.start {
                ok = self.fail("closure-glue-name");
            } else {
                let mut lv = String::from_str("self->");
                self.mg.ident(y.module, csp, &mut lv);
                body.push_str("  ");
                ok = self.free_stmt(crm, crt, &lv, 0, &mut body);
                body.push_str("\n");
            }
        }
        if cn != 0 {
            self.mg.pop_subs(cn);
        }
        if ok {
            self.out.push_string(&body);
            self.out.push_str("}\n");
        }
        return ok;
    }

    pub(package) fn dyn_recv_of(
        self: &mut Self,
        b: &ir::CoreBody,
        t: &ir::Terminator,
        om: &mut ModuleId,
        ot: &mut TypeId,
        stars: &mut u32,
    ) ir::OperandId {
        *stars = 0;
        if t.callee.node == NODE_NONE || t.args_len == 0 || self.mg.in_interface(t.callee.module, t.callee.node) == NODE_NONE {
            return ir::IR_NONE;
        }
        let a0 = b.oper_arg(t.args_start as usize);
        let mut om0 = b.module;
        let mut ot0 = b.operand(a0).ty;
        self.rty(b, b.operand(a0).ty, &mut om0, &mut ot0);
        let mut y0 = *self.p().module_ast_const(om0).type_at(ot0);
        let mut n: u32 = 0;
        while (y0.kind == TypeKind::TYPE_REFERENCE || y0.kind == TypeKind::TYPE_POINTER) && n < 4 {
            let mut nm0 = om0;
            let mut nt0 = y0.as_data.elem;
            if !self.mg.resolve(om0, y0.as_data.elem, &mut nm0, &mut nt0) {
                nm0 = om0;
                nt0 = y0.as_data.elem;
            }
            om0 = nm0;
            ot0 = nt0;
            y0 = *self.p().module_ast_const(om0).type_at(ot0);
            n += 1;
        }
        if y0.kind != TypeKind::TYPE_DYN {
            return ir::IR_NONE;
        }
        *om = om0;
        *ot = ot0;
        *stars = n;
        return a0;
    }
}
