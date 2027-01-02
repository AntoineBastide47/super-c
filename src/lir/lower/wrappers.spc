// Core-to-LIR synthesized wrappers: destructors, test/main/blocking wrappers, dyn thunks, and registries.
import lir::lower::types as *;
import lir::lower::body as *;
import lir::lower::expr as *;
import lir::lower::stmt as *;
import lir::lower::unit as *;
import lir::ir as *;
import ast::ast as *;
import emit::cemit as cbe;
import ir::core as irc;
import ir::layout as lay;
import module::loader as loader;

extend Lower {
    /// Lower destructor `sym` for `(rm, rt)`: derived destructor when `fb` is empty, else wrapper calling `fb` then dropping `fields`.
    pub(package) fn glue(
        self: &mut Self,
        c: &mut cbe::CEmit,
        rm: ModuleId,
        rt: TypeId,
        sym: str,
        fb: str,
        fields: []NodeId,
    ) bool {
        let s0 = self.pkg.find_symbol(sym);
        if s0 != NONE && self.pkg.syms[s0 as usize].def != NONE {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, rm);
        if !c.spells(rm) {
            c.collect_demand = cd && Lower::p(c).native;
            c.mg.rec_on = ro;
        }
        let ok = self.glue_i(c, rm, rt, fb, fields);
        return self.synth_end(c, cd, ro, sym, ok);
    }

    fn synth_begin(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId) (bool, bool) {
        self.nbodies += 1;
        let cd = c.collect_demand;
        let ro = c.mg.rec_on;
        c.collect_demand = false;
        c.mg.rec_on = false;
        self.err = "";
        self.reset(m);
        self.bm = m;
        self.noret = false;
        self.file = self.file_of(c, m);
        return (cd, ro);
    }

    fn synth_end(self: &mut Self, c: &mut cbe::CEmit, cd: bool, ro: bool, sym: str, ok: bool) bool {
        let done = ok && self.finish();
        c.collect_demand = cd;
        c.mg.rec_on = ro;
        if !done {
            self.fails.push(LFail { sym: String::from_str(sym), why: self.err });
            return false;
        }
        self.tidy();
        let s = self.pkg.symbol(sym, SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pend.push(s);
        return true;
    }

    /// Lower test wrapper `__sc_test_w_<tm>_<func>(genv)`; `wants` bit 0 initializes fixture `fx_init`, bit 1 passes global env.
    pub(package) fn test_wrapper(
        self: &mut Self,
        c: &mut cbe::CEmit,
        tm: ModuleId,
        func: NodeId,
        wants: u8,
        fx_init: NodeId,
        fx_free: NodeId,
    ) bool {
        let mut name = String::new();
        name.format_into("__sc_test_w_{}_{}", tm, func);
        let s0 = self.pkg.find_symbol(&name);
        if s0 != NONE && self.pkg.syms[s0 as usize].def != NONE {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, tm);
        let ok = self.test_wrapper_i(c, tm, func, wants, fx_init, fx_free);
        return self.synth_end(c, cd, ro, &name, ok);
    }

    fn test_wrapper_i(
        self: &mut Self,
        c: &mut cbe::CEmit,
        tm: ModuleId,
        func: NodeId,
        wants: u8,
        fx_init: NodeId,
        fx_free: NodeId,
    ) bool {
        let pt: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(pt, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let genv = self.b.param(b0, 0);
        let mut fx = VNONE;
        let mut fxt = TYPE_NONE;
        if (wants & 1) != 0 {
            fxt = c.fn_ret_ty(tm, fx_init);
            if fxt == TYPE_NONE {
                return self.fail("test-fx");
            }
            fx = self.call_init(c, tm, fx_init, fxt);
            if fx == VNONE {
                return false;
            }
        }
        let mut args = Vector::<Value>::new();
        if (wants & 1) != 0 {
            args.push(fx);
        }
        if (wants & 2) != 0 {
            args.push(genv);
        }
        if !self.call_fn(c, tm, func, args[0..args.len()]) {
            return false;
        }
        if (wants & 1) != 0 {
            if fx_free != NODE_NONE {
                let one: []Value = [fx];
                if !self.call_fn(c, tm, fx_free, one) {
                    return false;
                }
            }
            if c.is_destructible(tm, fxt) && !self.drop_at(c, tm, fxt, fx, 0) {
                return false;
            }
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    fn call_init(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, f: NodeId, ty: TypeId) Value {
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, m, ty, &mut ti) {
            return VNONE;
        }
        let mut s = String::new();
        if !c.mg.fn_sym(m, f, c.mg.method_target(m, f), &mut s) {
            return self.fail_v("test-sym");
        }
        let k = self.sym(&s, SK_FUNC);
        let none: []u32 = [];
        let nv: []Value = [];
        if ti.cls == VC_ZST {
            let sg = self.b.signature(none, 0, false, T_NONE);
            let at = self.b.pool_list(nv);
            let _ = self.inst(O_CALL, T_NONE, 0, k, sg, at);
            return self.sentinel(c, m, ty);
        }
        let slot = self.new_slot(ti);
        if ti.cls == VC_SCALAR {
            let sg = self.b.signature(none, 0, false, ret_code(c, m, ty, ti.mty));
            let at = self.b.pool_list(nv);
            let r = self.inst(O_CALL, ti.mty, 0, k, sg, at);
            self.store(r, slot, 0, false);
            return slot;
        }
        let lt = self.layout_of(c, m, ty, ti);
        let sg = self.b.signature(none, 0, false, AGG | lt);
        let one: [Value; 1] = [slot];
        let at = self.b.pool_list(one[0..1]);
        let _ = self.inst(O_CALL, T_NONE, 1, k, sg, at);
        return slot;
    }

    /// Lower extern wrapper `wn` for `callee` (`blocking` offloads via `__sc_blocking_run` + `<wn>_run`); refuses array parameters.
    pub(package) fn blk_wrapper(self: &mut Self, c: &mut cbe::CEmit, d: DefId, wn: str, callee: str, blocking: bool) bool {
        let s0 = self.pkg.find_symbol(wn);
        if s0 != NONE && self.pkg.syms[s0 as usize].def != NONE {
            return true;
        }
        let m = d.module;
        let a = Lower::ast(c, m);
        let f = a.ext(d.node).function;
        let mut pts = Vector::<TypeId>::new();
        let mut tis = Vector::<TyI>::new();
        let mut offs = Vector::<u32>::new();
        let mut at: u32 = 0;
        let mut al: u32 = 1;
        let mut ok = true;
        for k in 0..f.params.len {
            let pid = a.list(f.params)[k as usize];
            let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
            let mut ti = TyI { cls: 0 };
            if Lower::is_array(c, m, pt) || Lower::is_sysv_valist(c, m, pt) {
                let pb = self.pkg.ptr_bytes;
                ti = TyI { cls: VC_SCALAR, mty: T_PTR, size: pb, align: pb };
            } else {
                ok = self.ty(c, m, pt, &mut ti);
            }
            if !ok {
                break;
            }
            at = round_up(at, ti.align);
            offs.push(at);
            at += ti.size;
            al = ast::pick(ti.align > al, ti.align, al);
            pts.push(pt);
            tis.push(ti);
        }
        let mut rt = TYPE_NONE;
        let mut ri = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
        if ok && f.returns.len == 1 {
            rt = a.type_of(a.list(f.returns)[0]);
            ok = self.ty(c, m, rt, &mut ri);
        }
        if !ok {
            self.fails.push(LFail { sym: String::from_str(wn), why: "blocking-wrapper" });
            return false;
        }
        at = round_up(at, ri.align);
        let roff = at;
        at += ri.size;
        let env = TyI { cls: VC_MEM, mty: T_NONE, size: round_up(at, al), align: al };
        let mut run = String::from_str(wn);
        run.push_str("_run");
        let (cd, ro) = self.synth_begin(c, m);
        let ok1 = self.blk_outer(c, m, &pts, &tis, &offs, rt, ri, roff, env, &run, callee, blocking);
        if !self.synth_end(c, cd, ro, wn, ok1) {
            return false;
        }
        self.own_last(m);
        if !blocking {
            return true;
        }
        let (cd2, ro2) = self.synth_begin(c, m);
        let ok2 = self.blk_run(c, m, &pts, &tis, &offs, rt, ri, roff, callee);
        if !self.synth_end(c, cd2, ro2, &run, ok2) {
            return false;
        }
        self.own_last(m);
        return true;
    }

    fn own_last(self: &mut Self, m: ModuleId) {
        let s = self.pend.pop().unwrap();
        self.pkg.syms.index_mut(s as usize).unit = m;
    }

    fn blk_sig(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        pts: &Vector<TypeId>,
        tis: &Vector<TyI>,
        rt: TypeId,
        ri: TyI,
        etys: &mut Vector<u8>,
    ) {
        let mut ptys = Vector::<u32>::new();
        for k in 0..pts.len() {
            let ti = tis[k];
            if ti.cls == VC_SCALAR {
                ptys.push(sig_code(ti.mty, Lower::signed(c, m, pts[k])));
                etys.push(ti.mty);
            } else if ti.cls == VC_MEM {
                ptys.push(self.param_sig(c, m, pts[k], ti));
                etys.push(T_PTR);
            }
        }
        let mut ret = T_NONE as u32;
        if ri.cls == VC_SCALAR {
            ret = ret_code(c, m, rt, ri.mty);
        } else if ri.cls == VC_MEM {
            ret = AGG | self.layout_of(c, m, rt, ri);
            etys.push(T_PTR);
        }
        self.b.sig = self.b.signature(ptys[0..ptys.len()], ptys.len() as u32, false, ret);
    }

    fn blk_outer(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        pts: &Vector<TypeId>,
        tis: &Vector<TyI>,
        offs: &Vector<u32>,
        rt: TypeId,
        ri: TyI,
        roff: u32,
        env: TyI,
        run: str,
        callee: str,
        blocking: bool,
    ) bool {
        let mut etys = Vector::<u8>::new();
        self.blk_sig(c, m, pts, tis, rt, ri, &mut etys);
        let sig = self.b.sig;
        let b0 = self.b.add_block(etys[0..etys.len()]);
        self.b.begin(b0);
        let mut ps = Vector::<Value>::new();
        for k in 0..etys.len() {
            ps.push(self.b.param(b0, k as u32));
        }
        let rmem = if ri.cls == VC_MEM {
            ps[ps.len() - 1]
        } else {
            VNONE
        };
        if !blocking {
            let k = self.sym(callee, SK_FUNC);
            let at = self.b.pool_list(ps[0..ps.len()]);
            let r = self.inst(O_CALL, ast::pick(ri.cls == VC_SCALAR, ri.mty, T_NONE), ps.len() as u16, k, sig, at);
            let _ = self.inst(O_RET, T_NONE, 0, ast::pick(ri.cls == VC_SCALAR, r, VNONE), VNONE, VNONE);
            return true;
        }
        let e = self.new_slot(env);
        let mut q: usize = 0;
        for k in 0..pts.len() {
            let ti = tis[k];
            if ti.cls == VC_ZST {
                continue;
            }
            let fa = self.ptradd(e, VNONE, 0, offs[k]);
            if ti.cls == VC_SCALAR {
                self.store(ps[q], fa, 0, false);
            } else {
                self.memcpy(fa, ps[q], ti.size);
            }
            q += 1;
        }
        let kr = self.symaddr(run, SK_FUNC);
        let two: []u32 = [T_PTR as u32, T_PTR as u32];
        let rsig = self.b.signature(two, 2, false, T_NONE);
        let args: []Value = [kr, e];
        let at = self.b.pool_list(args);
        let kb = self.sym("__sc_blocking_run", SK_FUNC);
        let _ = self.inst(O_CALL, T_NONE, 2, kb, rsig, at);
        let ra = self.ptradd(e, VNONE, 0, roff);
        let mut r = VNONE;
        if ri.cls == VC_SCALAR {
            r = self.load(ri.mty, ra, 0, false);
        } else if ri.cls == VC_MEM {
            self.memcpy(rmem, ra, ri.size);
        }
        let _ = self.inst(O_RET, T_NONE, 0, r, VNONE, VNONE);
        return true;
    }

    fn blk_run(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        pts: &Vector<TypeId>,
        tis: &Vector<TyI>,
        offs: &Vector<u32>,
        rt: TypeId,
        ri: TyI,
        roff: u32,
        callee: str,
    ) bool {
        let one: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(one, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let e = self.b.param(b0, 0);
        let mut etys = Vector::<u8>::new();
        let saved = self.b.sig;
        self.blk_sig(c, m, pts, tis, rt, ri, &mut etys);
        let csig = self.b.sig;
        self.b.sig = saved;
        let mut args = Vector::<Value>::new();
        for k in 0..pts.len() {
            let ti = tis[k];
            if ti.cls == VC_ZST {
                continue;
            }
            let fa = self.ptradd(e, VNONE, 0, offs[k]);
            if ti.cls == VC_SCALAR {
                args.push(self.load(ti.mty, fa, 0, false));
            } else {
                args.push(fa);
            }
        }
        let ra = self.ptradd(e, VNONE, 0, roff);
        if ri.cls == VC_MEM {
            args.push(ra);
        }
        let k = self.sym(callee, SK_FUNC);
        let at = self.b.pool_list(args[0..args.len()]);
        let r = self.inst(O_CALL, ast::pick(ri.cls == VC_SCALAR, ri.mty, T_NONE), args.len() as u16, k, csig, at);
        if ri.cls == VC_SCALAR {
            self.store(r, ra, 0, false);
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    const fn defined(self: &Self, sym: str) bool {
        let s = self.pkg.find_symbol(sym);
        return s != NONE && self.pkg.syms[s as usize].def != NONE;
    }

    /// Extended dyn thunk lowering supporting by-value `self: Self` consumption and `Self` return erasure.
    pub(package) fn dyn_thunk_ex(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        ps: &Vector<TypeId>,
        raw_rs: &Vector<TypeId>,
        erased_rs: &Vector<TypeId>,
        sym: str,
        callee: str,
        env: bool,
        by_val: bool,
        need_conv: bool,
        self_iface: DefId,
        srm: ModuleId,
        srt: TypeId,
        am: ModuleId,
        at: TypeId,
        vpm: ModuleId,
        vdt: TypeId,
        unit: ModuleId,
    ) bool {
        if self.defined(sym) {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, m);
        let ok = self.thunk_i(
            c,
            m,
            ps,
            raw_rs,
            erased_rs,
            callee,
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
        );
        if !self.synth_end(c, cd, ro, sym, ok) {
            return false;
        }
        self.own_last(unit);
        return true;
    }

    fn dyn_dealloc_ptr(self: &mut Self, c: &mut cbe::CEmit, p: Value, ti: TyI, am: ModuleId, at: TypeId) bool {
        if ti.size == 0 {
            return true;
        }
        let pi = self.ptr_int();
        let sz = self.iconst(pi, ti.size);
        let al = self.iconst(pi, ast::pick(ti.align == 0, 1u32, ti.align));
        let dt: []u32 = [T_PTR as u32, T_PTR as u32, pi as u32, pi as u32];
        if at == TYPE_NONE {
            let g = self.sentinel1(c);
            let args: []Value = [g, p, sz, al];
            let _ = self.call_sym("Global__dealloc", args, dt, T_NONE);
            return true;
        }
        let mut ds = String::new();
        let mut dd = String::new();
        let mut ai = TyI { cls: 0 };
        if !c.mg.method_by_name(am, at, "default", &mut ds) || !c.mg.method_by_name(am, at, "dealloc", &mut dd) || !self.ty(
            c,
            am,
            at,
            &mut ai,
        ) {
            return self.fail("dyn-free-allocator");
        }
        let none: []Value = [];
        let nt: []u32 = [];
        let mut a = VNONE;
        if ai.cls == VC_ZST {
            let _ = self.call_sym(&ds, none, nt, T_NONE);
            a = self.sentinel(c, am, at);
        } else if ai.cls == VC_SCALAR {
            let v = self.call_sym(&ds, none, nt, sig_code(ai.mty, Lower::signed(c, am, at)));
            a = self.new_slot(ai);
            self.store(v, a, 0, false);
        } else {
            a = self.new_slot(ai);
            let sr: []Value = [a];
            let _ = self.call_sym(&ds, sr, nt, AGG | self.layout_of(c, am, at, ai));
        }
        let args: []Value = [a, p, sz, al];
        let _ = self.call_sym(&dd, args, dt, T_NONE);
        return true;
    }

    fn lir_dyn_ret_conv(
        self: &mut Self,
        c: &mut cbe::CEmit,
        dm: ModuleId,
        raw_t: TypeId,
        erased_t: TypeId,
        self_iface: DefId,
        srm: ModuleId,
        srt: TypeId,
        vpm: ModuleId,
        vdt: TypeId,
        src_addr: Value,
        dst_addr: Value,
        depth: u32,
    ) bool {
        if depth > 12 {
            return self.fail("dyn-ret-depth");
        }
        if !c.dyn_ty_mentions_self(dm, raw_t, self_iface) {
            let mut eti = TyI { cls: 0 };
            if !self.ty(c, dm, erased_t, &mut eti) {
                return false;
            }
            if eti.cls != VC_ZST && src_addr != VNONE {
                self.memcpy(dst_addr, src_addr, eti.size);
            }
            return true;
        }
        let pb = self.pkg.ptr_bytes;
        let da = Lower::ast(c, dm);
        let ry = *da.type_at(raw_t);
        if c.dyn_ty_is_self(dm, raw_t, self_iface) {
            let mut pair = String::new();
            if !c.dyn_pair(vpm, vdt, srm, srt, true, 0, TYPE_NONE, &mut pair) {
                return self.fail("dyn-ret-self");
            }
            let mut sti = TyI { cls: 0 };
            if !self.ty(c, srm, srt, &mut sti) {
                return false;
            }
            let p = if sti.cls == VC_ZST {
                self.sentinel(c, srm, srt)
            } else {
                let pa = self.sentinel1(c);
                let pi = self.ptr_int();
                let sz = self.iconst(pi, sti.size);
                let al = self.iconst(pi, ast::pick(sti.align == 0, 1u32, sti.align));
                let aargs: []Value = [pa, sz, al];
                let atys: []u32 = [T_PTR as u32, pi as u32, pi as u32];
                let hp = self.call_sym("Global__alloc", aargs, atys, T_PTR);
                self.memcpy(hp, src_addr, sti.size);
                hp
            };
            pair.push_str("__vtbl");
            let vt = self.symaddr(&pair, SK_DATA);
            self.store(p, dst_addr, 0, false);
            self.store(vt, dst_addr, pb, false);
            return true;
        }
        if ry.kind == TypeKind::TYPE_REFERENCE && c.dyn_ty_is_self(dm, ry.as_data.elem, self_iface) {
            let mut pair = String::new();
            if !c.dyn_pair(vpm, vdt, srm, srt, false, 0, TYPE_NONE, &mut pair) {
                return self.fail("dyn-ret-ref");
            }
            let p = self.load(T_PTR, src_addr, 0, false);
            pair.push_str("__vtbl");
            let vt = self.symaddr(&pair, SK_DATA);
            self.store(p, dst_addr, 0, false);
            self.store(vt, dst_addr, pb, false);
            return true;
        }
        if ry.kind == TypeKind::TYPE_INSTANCE {
            let rit = *da.instance(ry.as_data.inst);
            if c.is_prelude(rit.module, rit.decl, "Box") && rit.n >= 1 && c.dyn_ty_is_self(dm, rit.args[0], self_iface) {
                let mut alm = dm;
                let mut alt = TYPE_NONE;
                if rit.n >= 2 {
                    if c.mg.resolve(dm, rit.args[1], &mut alm, &mut alt) && c.mg.is_global(alm, alt) {
                        alt = TYPE_NONE;
                    }
                }
                let mut pair = String::new();
                if !c.dyn_pair(vpm, vdt, srm, srt, true, alm, alt, &mut pair) {
                    return self.fail("dyn-ret-box");
                }
                let mut f = FIELD_NONE;
                if !self.named_field(c, dm, raw_t, "ptr", &mut f) {
                    return self.fail("dyn-ret-box-ptr");
                }
                let p = self.load(T_PTR, src_addr, f.off, false);
                pair.push_str("__vtbl");
                let vt = self.symaddr(&pair, SK_DATA);
                self.store(p, dst_addr, 0, false);
                self.store(vt, dst_addr, pb, false);
                return true;
            }
            let ey = *da.type_at(erased_t);
            let eit = *da.instance(ey.as_data.inst);
            if c.is_prelude(rit.module, rit.decl, "Option") && rit.n == 1 || c.is_prelude(
                rit.module,
                rit.decl,
                "Result",
            ) && rit.n == 2 {
                let mut rel = EnumL { ok: false };
                let mut eel = EnumL { ok: false };
                if !self.enum_of(c, dm, raw_t, &mut rel) || !self.enum_of(c, dm, erased_t, &mut eel) {
                    return self.fail("dyn-ret-enum");
                }
                let ea = Lower::ast(c, rit.module);
                let ms = ea.ext(rit.decl).aggregate.members;
                let v0 = ea.list(ms)[0];
                let v1 = ea.list(ms)[1];
                let b_v0 = self.block();
                let b_v1 = self.block();
                let b_join = self.block();
                let mut cond = VNONE;
                let mut swap = false;
                if rel.niche.kind != lay::NK_NONE {
                    cond = self.niche_some(rel.niche, src_addr);
                    swap = rel.some == v1;
                } else {
                    let tag = self.load(rel.tag, src_addr, 0, false);
                    cond = self.icmp(C_EQ, tag, self.iconst(rel.tag, 0));
                }
                let e0 = self.edge(ast::pick(swap, b_v1, b_v0), NONE, NONE);
                let e1 = self.edge(ast::pick(swap, b_v0, b_v1), NONE, NONE);
                let _ = self.inst(O_BR, T_NONE, 0, cond, e0, e1);
                for bi in 0..2 {
                    let vid = ast::pick(bi == 0, v0, v1);
                    self.b.begin(ast::pick(bi == 0, b_v0, b_v1));
                    self.memset0(dst_addr, eel.size);
                    let has_pl = ea.at_const(vid).as_data.variant.payload.len != 0;
                    if eel.niche.kind != lay::NK_NONE {
                        if vid != eel.some {
                            let w = self.iconst(niche_int(eel.niche), eel.niche.none);
                            self.store(w, dst_addr, eel.niche.off, false);
                        } else if has_pl {
                            let sp = if src_addr == VNONE || rel.payload_off == 0 {
                                src_addr
                            } else {
                                self.inst(O_PTRADD, T_PTR, 0, src_addr, VNONE, rel.payload_off)
                            };
                            let dp = if eel.payload_off == 0 {
                                dst_addr
                            } else {
                                self.inst(O_PTRADD, T_PTR, 0, dst_addr, VNONE, eel.payload_off)
                            };
                            if !self.lir_dyn_ret_conv(
                                c,
                                dm,
                                rit.args[bi],
                                eit.args[bi],
                                self_iface,
                                srm,
                                srt,
                                vpm,
                                vdt,
                                sp,
                                dp,
                                depth + 1,
                            ) {
                                return false;
                            }
                        }
                    } else {
                        self.store(self.iconst(eel.tag, bi as u64), dst_addr, 0, false);
                        if has_pl {
                            let sp = if src_addr == VNONE || rel.payload_off == 0 {
                                src_addr
                            } else {
                                self.inst(O_PTRADD, T_PTR, 0, src_addr, VNONE, rel.payload_off)
                            };
                            let dp = if eel.payload_off == 0 {
                                dst_addr
                            } else {
                                self.inst(O_PTRADD, T_PTR, 0, dst_addr, VNONE, eel.payload_off)
                            };
                            if !self.lir_dyn_ret_conv(
                                c,
                                dm,
                                rit.args[bi],
                                eit.args[bi],
                                self_iface,
                                srm,
                                srt,
                                vpm,
                                vdt,
                                sp,
                                dp,
                                depth + 1,
                            ) {
                                return false;
                            }
                        }
                    }
                    let ej = self.edge(b_join, NONE, NONE);
                    let _ = self.inst(O_JMP, T_NONE, 0, ej, VNONE, VNONE);
                }
                self.b.begin(b_join);
                return true;
            }
            if c.dyn_is_tuple(rit.module, rit.decl) == rit.n && rit.n >= 2 {
                let mut eti = TyI { cls: 0 };
                if !self.ty(c, dm, erased_t, &mut eti) {
                    return false;
                }
                self.memset0(dst_addr, eti.size);
                let mut rfl = self.take_fields();
                let mut efl = self.take_fields();
                let okf = self.fields_of(c, dm, raw_t, &mut rfl) && self.fields_of(c, dm, erased_t, &mut efl);
                if !okf {
                    self.give_fields(efl);
                    self.give_fields(rfl);
                    return self.fail("dyn-ret-tuple");
                }
                let mut ok = true;
                for k in 0..rit.n as usize {
                    let mut fi = TyI { cls: 0 };
                    if !self.ty(c, dm, eit.args[k], &mut fi) {
                        ok = false;
                        break;
                    }
                    if fi.cls == VC_ZST {
                        continue;
                    }
                    let roff = if k < rfl.len() {
                        rfl[k].off
                    } else {
                        0u32
                    };
                    let eoff = if k < efl.len() {
                        efl[k].off
                    } else {
                        0u32
                    };
                    let sp = if src_addr == VNONE || roff == 0 {
                        src_addr
                    } else {
                        self.inst(O_PTRADD, T_PTR, 0, src_addr, VNONE, roff)
                    };
                    let dp = if eoff == 0 {
                        dst_addr
                    } else {
                        self.inst(O_PTRADD, T_PTR, 0, dst_addr, VNONE, eoff)
                    };
                    if !self.lir_dyn_ret_conv(
                        c,
                        dm,
                        rit.args[k],
                        eit.args[k],
                        self_iface,
                        srm,
                        srt,
                        vpm,
                        vdt,
                        sp,
                        dp,
                        depth + 1,
                    ) {
                        ok = false;
                        break;
                    }
                }
                self.give_fields(efl);
                self.give_fields(rfl);
                return ok;
            }
        }
        return self.fail("dyn-ret-unsupported");
    }

    fn thunk_i(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        ps: &Vector<TypeId>,
        raw_rs: &Vector<TypeId>,
        erased_rs: &Vector<TypeId>,
        callee: str,
        env: bool,
        by_val: bool,
        need_conv: bool,
        self_iface: DefId,
        srm: ModuleId,
        srt: TypeId,
        am: ModuleId,
        at: TypeId,
        vpm: ModuleId,
        vdt: TypeId,
    ) bool {
        let mut ptys = Vector::<u32>::new();
        let mut etys = Vector::<u8>::new();
        ptys.push(T_PTR);
        etys.push(T_PTR);
        for k in 0..ps.len() {
            let mut ti = TyI { cls: 0 };
            if !self.ty(c, m, ps[k], &mut ti) {
                return false;
            }
            if ti.cls == VC_SCALAR {
                ptys.push(sig_code(ti.mty, Lower::signed(c, m, ps[k])));
                etys.push(ti.mty);
            } else if ti.cls == VC_MEM {
                ptys.push(self.param_sig(c, m, ps[k], ti));
                etys.push(T_PTR);
            }
        }
        let mut ret = T_NONE as u32;
        let mut rty = T_NONE;
        let mut er_offs = Vector::<u32>::new();
        let mut er_size: u32 = 0;
        let mut er_ti = TyI { cls: 0 };
        if erased_rs.len() == 1 {
            if !self.ty(c, m, erased_rs[0], &mut er_ti) {
                return false;
            }
            if er_ti.cls == VC_SCALAR {
                ret = ret_code(c, m, erased_rs[0], er_ti.mty);
                rty = er_ti.mty;
            } else if er_ti.cls == VC_MEM {
                ret = AGG | self.layout_of(c, m, erased_rs[0], er_ti);
                er_size = er_ti.size;
            }
        } else if erased_rs.len() > 1 {
            let saved = replace(&mut self.ret_off, Vector::<u32>::new());
            let lt = self.pack(c, m, erased_rs);
            er_offs = replace(&mut self.ret_off, saved);
            if lt == NONE && self.err.len() != 0 {
                return false;
            }
            if lt != NONE {
                ret = AGG | lt;
                er_size = self.b.pool[lt as usize];
            }
        }
        let n_non_sret = etys.len() as u32;
        if (ret & AGG) != 0 {
            etys.push(T_PTR);
        }
        let n = ptys.len() as u32;
        self.b.sig = self.b.signature(ptys[0..ptys.len()], n, false, ret);
        let b0 = self.b.add_block(etys[0..etys.len()]);
        self.b.begin(b0);
        if !by_val && !need_conv {
            let skip = ast::pick(env, 0u32, 1u32);
            let csig = if env {
                self.b.sig
            } else {
                self.b.signature(ptys[1..ptys.len()], n - 1, false, ret)
            };
            let mut args = Vector::<Value>::new();
            for k in skip..etys.len() as u32 {
                args.push(self.b.param(b0, k));
            }
            let kf = self.sym(callee, SK_FUNC);
            let at_p = self.b.pool_list(args[0..args.len()]);
            let r = self.inst(O_CALL, rty, args.len() as u16, kf, csig, at_p);
            let _ = self.inst(O_RET, T_NONE, 0, ast::pick(rty != T_NONE, r, VNONE), VNONE, VNONE);
            return true;
        }
        let mut cptys = Vector::<u32>::new();
        let mut cargs = Vector::<Value>::new();
        if env {
            let self_p = self.b.param(b0, 0);
            if !by_val {
                cptys.push(T_PTR);
                cargs.push(self_p);
            } else {
                let mut sti = TyI { cls: 0 };
                if !self.ty(c, srm, srt, &mut sti) {
                    return false;
                }
                if sti.cls == VC_ZST {
                    // ZST receiver: no value argument, no heap deallocation.
                } else if sti.cls == VC_SCALAR {
                    let sv = self.load(sti.mty, self_p, 0, false);
                    if !self.dyn_dealloc_ptr(c, self_p, sti, am, at) {
                        return false;
                    }
                    cptys.push(sig_code(sti.mty, Lower::signed(c, srm, srt)));
                    cargs.push(sv);
                } else {
                    let sslot = self.new_slot(sti);
                    self.memcpy(sslot, self_p, sti.size);
                    if !self.dyn_dealloc_ptr(c, self_p, sti, am, at) {
                        return false;
                    }
                    cptys.push(self.param_sig(c, srm, srt, sti));
                    cargs.push(sslot);
                }
            }
        }
        for k in 1..n_non_sret {
            cptys.push(ptys[k as usize]);
            cargs.push(self.b.param(b0, k));
        }
        if !need_conv {
            let cn = cptys.len() as u32;
            let csig = self.b.signature(cptys[0..cptys.len()], cn, false, ret);
            if (ret & AGG) != 0 {
                cargs.push(self.b.param(b0, n_non_sret));
            }
            let kf = self.sym(callee, SK_FUNC);
            let at_p = self.b.pool_list(cargs[0..cargs.len()]);
            let r = self.inst(O_CALL, rty, cargs.len() as u16, kf, csig, at_p);
            let _ = self.inst(O_RET, T_NONE, 0, ast::pick(rty != T_NONE, r, VNONE), VNONE, VNONE);
            return true;
        }
        // Push `Self := (srm, srt)` while lowering concrete return and conversion.
        c.mg.push_sub(self_iface.module, self_iface.node, srm, srt);
        let mut cret = T_NONE as u32;
        let mut crty = T_NONE;
        let mut raw_slot = VNONE;
        let mut raw_ti = TyI { cls: 0 };
        let mut raw_offs = Vector::<u32>::new();
        let mut ok = true;
        if raw_rs.len() == 1 {
            if !self.ty(c, m, raw_rs[0], &mut raw_ti) {
                ok = false;
            } else if raw_ti.cls == VC_SCALAR {
                cret = ret_code(c, m, raw_rs[0], raw_ti.mty);
                crty = raw_ti.mty;
            } else if raw_ti.cls == VC_MEM {
                cret = AGG | self.layout_of(c, m, raw_rs[0], raw_ti);
                raw_slot = self.new_slot(raw_ti);
                cargs.push(raw_slot);
            }
        } else if raw_rs.len() > 1 {
            let saved = replace(&mut self.ret_off, Vector::<u32>::new());
            let rlt = self.pack(c, m, raw_rs);
            raw_offs = replace(&mut self.ret_off, saved);
            if rlt == NONE && self.err.len() != 0 {
                ok = false;
            } else if rlt != NONE {
                cret = AGG | rlt;
                let rsz = self.b.pool[rlt as usize];
                let ral = 1u32 << self.b.pool[rlt as usize + 1];
                raw_slot = self.new_slot(TyI { cls: VC_MEM, mty: T_NONE, size: rsz, align: ral });
                cargs.push(raw_slot);
            }
        }
        if !ok {
            c.mg.pop_subs(1);
            return false;
        }
        let cn = cptys.len() as u32;
        let csig = self.b.signature(cptys[0..cptys.len()], cn, false, cret);
        let kf = self.sym(callee, SK_FUNC);
        let at_p = self.b.pool_list(cargs[0..cargs.len()]);
        let cr = self.inst(O_CALL, crty, cargs.len() as u16, kf, csig, at_p);
        if crty != T_NONE {
            raw_slot = self.new_slot(raw_ti);
            self.store(cr, raw_slot, 0, false);
        }
        let out_addr = if (ret & AGG) != 0 {
            self.b.param(b0, n_non_sret)
        } else if rty != T_NONE {
            self.new_slot(er_ti)
        } else {
            VNONE
        };
        if erased_rs.len() == 1 {
            if out_addr != VNONE {
                ok = self.lir_dyn_ret_conv(
                    c,
                    m,
                    raw_rs[0],
                    erased_rs[0],
                    self_iface,
                    srm,
                    srt,
                    vpm,
                    vdt,
                    raw_slot,
                    out_addr,
                    0,
                );
            }
        } else if erased_rs.len() > 1 && out_addr != VNONE {
            self.memset0(out_addr, er_size);
            for k in 0..erased_rs.len() {
                let mut efi = TyI { cls: 0 };
                if !self.ty(c, m, erased_rs[k], &mut efi) {
                    ok = false;
                    break;
                }
                if efi.cls == VC_ZST {
                    continue;
                }
                let mut rfi = TyI { cls: 0 };
                if !self.ty(c, m, raw_rs[k], &mut rfi) {
                    ok = false;
                    break;
                }
                let sp = if raw_slot == VNONE || rfi.cls == VC_ZST {
                    VNONE
                } else if raw_offs[k] == 0 {
                    raw_slot
                } else {
                    self.inst(O_PTRADD, T_PTR, 0, raw_slot, VNONE, raw_offs[k])
                };
                let dp = if er_offs[k] == 0 {
                    out_addr
                } else {
                    self.inst(O_PTRADD, T_PTR, 0, out_addr, VNONE, er_offs[k])
                };
                if !self.lir_dyn_ret_conv(c, m, raw_rs[k], erased_rs[k], self_iface, srm, srt, vpm, vdt, sp, dp, 0) {
                    ok = false;
                    break;
                }
            }
        }
        c.mg.pop_subs(1);
        if !ok {
            return false;
        }
        let rv = if rty != T_NONE {
            self.load(rty, out_addr, 0, false)
        } else {
            VNONE
        };
        let _ = self.inst(O_RET, T_NONE, 0, rv, VNONE, VNONE);
        return true;
    }

    /// Lower owned dyn `__free` slot `sym(self)`: drops `(sm, st)` and deallocates via `Global` or default-constructed `(am, at)`.
    pub(package) fn dyn_free(
        self: &mut Self,
        c: &mut cbe::CEmit,
        sm: ModuleId,
        st: TypeId,
        am: ModuleId,
        at: TypeId,
        sym: str,
        unit: ModuleId,
    ) bool {
        if self.defined(sym) {
            return true;
        }
        let (cd, ro) = self.synth_begin(c, sm);
        let ok = self.dyn_free_i(c, sm, st, am, at);
        if !self.synth_end(c, cd, ro, sym, ok) {
            return false;
        }
        self.own_last(unit);
        return true;
    }

    fn dyn_free_i(self: &mut Self, c: &mut cbe::CEmit, sm: ModuleId, st: TypeId, am: ModuleId, at: TypeId) bool {
        let one: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(one, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let p = self.b.param(b0, 0);
        let mut rm = sm;
        let mut rt = TYPE_NONE;
        let _ = Lower::resolved(c, sm, st, &mut rm, &mut rt);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, sm, st, &mut ti) || c.is_destructible(rm, rt) && !self.drop_at(c, rm, rt, p, 0) {
            return false;
        }
        if !self.dyn_dealloc_ptr(c, p, ti, am, at) {
            return false;
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    /// Emit dyn vtable data `sym`: optional `__free` slot, optional type-id string when `named`, then function/subtable `slots`.
    pub(package) fn dyn_table(
        self: &mut Self,
        sym: str,
        stem: u64,
        free: str,
        named: bool,
        tid: str,
        slots: &Vector<String>,
        data: &Vector<bool>,
        unit: ModuleId,
    ) bool {
        if self.defined(sym) {
            return true;
        }
        let pb = self.pkg.ptr_bytes;
        let mut rs = Vector::<Reloc>::with_capacity(slots.len() + 2);
        let mut at: u32 = 0;
        if free.len() != 0 {
            rs.push(Reloc { offset: 0, sym: self.pkg.symbol(free, SK_FUNC), addend: 0 });
        }
        at += pb;
        if named {
            let mut bytes = String::from_str(tid);
            rs.push(Reloc { offset: at, sym: self.rodata(&mut bytes), addend: 0 });
            at += pb;
        }
        for k in 0..slots.len() {
            if slots.at(k).len() != 0 {
                let kd = ast::pick(data[k], SK_DATA, SK_FUNC);
                rs.push(Reloc { offset: at, sym: self.pkg.symbol(slots.at(k).as_str(), kd), addend: 0 });
            }
            at += pb;
        }
        let s = self.pkg.symbol(sym, SK_DATA);
        let none: []u8 = [];
        if !self.pkg.add_data(s, at, log2(pb) as u8, true, none, rs[0..rs.len()]) {
            return false;
        }
        self.pkg.syms.index_mut(s as usize).unit = unit;
        self.pkg.syms.index_mut(s as usize).synth = true;
        if named {
            self.pkg.dyn_tabs.push((s, stem));
        }
        return true;
    }

    pub(module) fn dyn_use(self: &mut Self, k: u64) {
        if !self.pkg.dyn_used.contains(&k) {
            self.pkg.dyn_used.insert(k);
        }
        self.pend_dyn.push(k);
    }

    fn call_fn(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, f: NodeId, args: []Value) bool {
        let mut s = String::new();
        if !c.mg.fn_sym(m, f, c.mg.method_target(m, f), &mut s) {
            return self.fail("test-sym");
        }
        let k = self.sym(&s, SK_FUNC);
        let mut pt = Vector::<u32>::new();
        for _ in 0..args.len() {
            pt.push(T_PTR);
        }
        let sg = self.b.signature(pt[0..pt.len()], args.len() as u32, false, T_NONE);
        let at = self.b.pool_list(args);
        let _ = self.inst(O_CALL, T_NONE, args.len() as u16, k, sg, at);
        return true;
    }

    /// Lower global test environment hooks `__sc_test_genv_init` and `__sc_test_genv_free`.
    pub(package) fn test_genv(self: &mut Self, c: &mut cbe::CEmit, gm: ModuleId, ginit: NodeId, gfree: NodeId) bool {
        let gt = c.fn_ret_ty(gm, ginit);
        if gt == TYPE_NONE {
            return false;
        }
        let (cd, ro) = self.synth_begin(c, gm);
        let ok = self.genv_init_i(c, gm, ginit, gt);
        if !self.synth_end(c, cd, ro, "__sc_test_genv_init", ok) {
            return false;
        }
        let (cd2, ro2) = self.synth_begin(c, gm);
        let ok2 = self.genv_free_i(c, gm, gfree, gt);
        return self.synth_end(c, cd2, ro2, "__sc_test_genv_free", ok2);
    }

    fn genv_init_i(self: &mut Self, c: &mut cbe::CEmit, gm: ModuleId, ginit: NodeId, gt: TypeId) bool {
        let none: []u32 = [];
        self.b.sig = self.b.signature(none, 0, false, T_PTR);
        let pb: []u8 = [];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let mut ti = TyI { cls: 0 };
        if !self.ty(c, gm, gt, &mut ti) {
            return false;
        }
        let mut r = VNONE;
        if ti.cls == VC_ZST {
            r = self.call_init(c, gm, ginit, gt);
        } else {
            let s = self.pkg.symbol("__sc_test_genv", SK_DATA);
            if self.pkg.syms[s as usize].def == NONE {
                let nb: []u8 = [];
                let nr: []Reloc = [];
                let _ = self.pkg.add_data(s, ti.size, log2(ti.align) as u8, false, nb, nr);
                self.pend.push(s);
            }
            let v = self.call_init(c, gm, ginit, gt);
            if v == VNONE {
                return false;
            }
            r = self.symaddr("__sc_test_genv", SK_DATA);
            self.memcpy(r, v, ti.size);
        }
        if r == VNONE {
            return false;
        }
        let _ = self.inst(O_RET, T_NONE, 0, r, VNONE, VNONE);
        return true;
    }

    fn genv_free_i(self: &mut Self, c: &mut cbe::CEmit, gm: ModuleId, gfree: NodeId, gt: TypeId) bool {
        let pt: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(pt, 1, false, T_NONE);
        let pb: []u8 = [T_PTR];
        let b0 = self.b.add_block(pb);
        self.b.begin(b0);
        let p = self.b.param(b0, 0);
        if gfree != NODE_NONE {
            let one: []Value = [p];
            if !self.call_fn(c, gm, gfree, one) {
                return false;
            }
        }
        if c.is_destructible(gm, gt) && !self.drop_at(c, gm, gt, p, 0) {
            return false;
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    /// Lower C entry `main(argc, argv)` forwarding to `__sc_user_main`, registering active profiling/instrumentation hooks, and tearing down linked parallel runtimes.
    pub(package) fn main_wrapper(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, argv: bool, shut: u32) bool {
        let (cd, ro) = self.synth_begin(c, m);
        let ok = self.main_i(c, argv, shut);
        return self.synth_end(c, cd, ro, "main", ok);
    }

    /// Pack `-fblock-counts` counters into `__sc_bcr.main`, rewrite body `O_SYMADDR`s to buffer offsets, and emit sorted registry accessors in `unit`.
    pub(package) fn count_registry(self: &mut Self, unit: u32, file: str) {
        let mut ctrs = Vector::<(String, u32)>::new();
        for s in 0..self.pkg.syms.len() {
            let y = self.pkg.syms[s];
            let nm = self.pkg.spell(y.name);
            if y.kind == SK_DATA && y.def != NONE && nm.starts_with(COUNTER_PREFIX) {
                ctrs.push((String::from_str(nm.slice(COUNTER_PREFIX.len(), nm.len())), s as u32));
            }
        }
        ctrs.sort_by(|a: &(String, u32), b: &(String, u32)| a.0.cmp(&b.0));
        let pb = self.pkg.ptr_bytes;
        let mut names = Vector::<u8>::new();
        let mut init = Vector::<u8>::new();
        let mut relocs = Vector::<Reloc>::new();
        init.resize_default(ctrs.len() * 4 * pb as usize);
        let ns = self.pkg.symbol("__sc_bcr.names", SK_DATA);
        let mut sym_off = Vector::<u32>::new();
        sym_off.assign_fill(self.pkg.syms.len(), NONE);
        let mut total_words: u64 = 0;
        for k in 0..ctrs.len() {
            let e = k as u32 * 4 * pb;
            let n = ctrs[k].0.as_str();
            let cs = ctrs[k].1;
            let words = self.pkg.data[self.pkg.syms[cs as usize].def as usize].size as u64 / 8;
            sym_off.set(cs as usize, (total_words * 8) as u32);
            relocs.push(Reloc { offset: e, sym: ns, addend: names.len() as i64 });
            for j in 0..pb {
                init.set((e + pb + j) as usize, (n.len() as u64 >> (8 * j) as u64) as u8);
                init.set((e + 2 * pb + j) as usize, (total_words >> (8 * j) as u64) as u8);
                init.set((e + 3 * pb + j) as usize, (words >> (8 * j) as u64) as u8);
            }
            total_words += words;
            for j in 0..n.len() {
                names.push(n.byte_at(j));
            }
        }
        let main_sym = self.pkg.symbol("__sc_bcr.main", SK_DATA);
        let empty_b: []u8 = [];
        let nr: []Reloc = [];
        let _ = self.pkg.add_data(main_sym, ((total_words * 8) as u32).max(8), 3, false, empty_b, nr);
        let delta_sym = self.pkg.symbol("__sc_bc_delta", SK_TLS);
        let z8: [u8; 8] = [0; 8];
        let _ = self.pkg.add_data(delta_sym, pb, log2(pb) as u8, false, z8[0..pb as usize], nr);
        let mut q_off = Vector::<u32>::new();
        for bi in 0..self.pkg.bodies.len() {
            let b = self.pkg.bodies.index_mut(bi);
            let mut has = false;
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                if sy < sym_off.len() && sym_off[sy] != NONE {
                    has = true;
                    break;
                }
            }
            if !has {
                continue;
            }
            q_off.truncate(0);
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                let off = if sy < sym_off.len() {
                    sym_off[sy]
                } else {
                    NONE
                };
                q_off.push(off);
                if off != NONE {
                    b.syms.set(q, main_sym);
                }
            }
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op == O_SYMADDR && q_off[t.a as usize] != NONE {
                    b.insts.set(
                        i,
                        Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: t.a, b: q_off[t.a as usize] + t.b, c: VNONE },
                    );
                }
            }
        }
        for k in 0..ctrs.len() {
            let cs = ctrs[k].1 as usize;
            self.pkg.syms.index_mut(cs).def = NONE;
            self.pkg.syms.index_mut(cs).own = false;
        }
        let _ = self.pkg.add_data(ns, (names.len() as u32).max(1), 0, true, names[0..names.len()], nr);
        let ts = self.pkg.symbol("__sc_bcr.entries", SK_DATA);
        let _ = self.pkg.add_data(
            ts,
            (init.len() as u32).max(pb),
            log2(pb) as u8,
            false,
            init[0..init.len()],
            relocs[0..relocs.len()],
        );
        for s in [ns, ts, main_sym, delta_sym] {
            self.pkg.syms.index_mut(s as usize).unit = unit;
            self.pkg.syms.index_mut(s as usize).own = true;
        }
        let fid = self.pkg.add_file(file);
        self.reg_fn(unit, fid, "__sc_bc_table", "__sc_bcr.entries", 0);
        self.reg_fn(unit, fid, "__sc_bc_len", "", ctrs.len() as u64);
        self.reg_fn(unit, fid, "__sc_bc_main", "__sc_bcr.main", 0);
        self.reg_fn(unit, fid, "__sc_bc_words", "", total_words);
        self.reg_set_delta(unit, fid);
        // Bootstrap compatibility: older `std::rt::base` builds lack `__sc_rt_bc_hooks`.
        let hooks = self.pkg.symbol("__sc_rt_bc_hooks", SK_FUNC);
        if self.pkg.syms[hooks as usize].def == NONE {
            self.reg_noop_hooks(unit, fid);
        }
    }

    pub(module) fn record_branch_hint(self: &mut Self, c: &mut cbe::CEmit, cond: Value, is_likely: bool) {
        let seq = self.bh_seq;
        self.bh_seq += 1;
        let line = if self.loc as usize < self.b.lines.len() {
            self.b.lines[self.loc as usize].line
        } else {
            0u32
        };
        let file = Lower::p(c).modules.at(self.m as usize).file.as_str();
        let kind = if is_likely {
            "L"
        } else {
            "U"
        };
        let sym_name = format("{}{}\t{}\t{}\t{}\t{}", BH_PREFIX, self.bh_fn.as_str(), seq, kind, line, file);
        let sym = self.pkg.symbol(&sym_name, SK_DATA);
        if self.pkg.syms[sym as usize].def == NONE {
            let nb: []u8 = [];
            let nr: []Reloc = [];
            let _ = self.pkg.add_data(sym, 16, 3, false, nb, nr);
            self.pend.push(sym);
        }
        let nz = self.icmp(C_NE, cond, self.iconst(T_I8, 0));
        let miss = if is_likely {
            self.arith(O_XOR, nz, self.iconst(T_I8, 1))
        } else {
            nz
        };
        let base = self.symaddr(&sym_name, SK_DATA);
        let idx = self.int_to(miss, self.ptr_int(), false);
        let slot = self.inst(O_PTRADD, T_PTR, 8, base, idx, 0);
        let one = self.iconst(T_I64, 1);
        let _ = self.inst(O_ARMW, T_I64, MO_RELAXED | RMW_ADD << 4, slot, one, 0);
    }

    /// Pack `-fbranch-hint-check` site counters into `__sc_bhr.counts`, rewrite site `O_SYMADDR`s to offsets, and emit registry accessors in `unit`.
    pub(package) fn branch_hint_registry(self: &mut Self, unit: u32, file: str) {
        let mut sites = Vector::<(String, u32)>::new();
        for s in 0..self.pkg.syms.len() {
            let y = self.pkg.syms[s];
            let nm = self.pkg.spell(y.name);
            if y.kind == SK_DATA && y.def != NONE && nm.starts_with(BH_PREFIX) {
                sites.push((String::from_str(nm.slice(BH_PREFIX.len(), nm.len())), s as u32));
            }
        }
        sites.sort_by(|a: &(String, u32), b: &(String, u32)| a.0.cmp(&b.0));
        let pb = self.pkg.ptr_bytes;
        let mut strings = Vector::<u8>::new();
        let mut init = Vector::<u8>::new();
        let mut relocs = Vector::<Reloc>::new();
        init.resize_default(sites.len() * 6 * pb as usize);
        let ss = self.pkg.symbol("__sc_bhr.strings", SK_DATA);
        let mut sym_off = Vector::<u32>::new();
        sym_off.assign_fill(self.pkg.syms.len(), NONE);
        for k in 0..sites.len() {
            let e = k as u32 * 6 * pb;
            let raw = sites[k].0.as_str();
            let cs = sites[k].1;
            sym_off.set(cs as usize, k as u32 * 16);
            let mut tabs: [usize; 4] = [0; 4];
            let mut nt: usize = 0;
            for i in 0..raw.len() {
                if raw.byte_at(i) == b'\t' && nt < 4 {
                    tabs[nt] = i;
                    nt += 1;
                }
            }
            let func_s = if nt >= 1 {
                raw.slice(0, tabs[0])
            } else {
                raw
            };
            let kind_s = if nt >= 3 {
                raw.slice(tabs[1] + 1, tabs[2])
            } else {
                "L"
            };
            let line_s = if nt >= 4 {
                raw.slice(tabs[2] + 1, tabs[3])
            } else {
                "0"
            };
            let file_s = if nt >= 4 {
                raw.slice(tabs[3] + 1, raw.len())
            } else {
                ""
            };
            let expect_true: u64 = if kind_s == "L" {
                1
            } else {
                0
            };
            let mut line_num: u64 = 0;
            for i in 0..line_s.len() {
                let ch = line_s.byte_at(i);
                if ch >= b'0' && ch <= b'9' {
                    line_num = line_num * 10 + (ch - b'0') as u64;
                }
            }
            let file_off = strings.len() as i64;
            for j in 0..file_s.len() {
                strings.push(file_s.byte_at(j));
            }
            let func_off = strings.len() as i64;
            for j in 0..func_s.len() {
                strings.push(func_s.byte_at(j));
            }
            relocs.push(Reloc { offset: e, sym: ss, addend: file_off });
            relocs.push(Reloc { offset: e + 2 * pb, sym: ss, addend: func_off });
            for j in 0..pb {
                init.set((e + pb + j) as usize, (file_s.len() as u64 >> (8 * j) as u64) as u8);
                init.set((e + 3 * pb + j) as usize, (func_s.len() as u64 >> (8 * j) as u64) as u8);
                init.set((e + 4 * pb + j) as usize, (line_num >> (8 * j) as u64) as u8);
                init.set((e + 5 * pb + j) as usize, (expect_true >> (8 * j) as u64) as u8);
            }
        }
        let cnt_sym = self.pkg.symbol("__sc_bhr.counts", SK_DATA);
        let empty_b: []u8 = [];
        let nr: []Reloc = [];
        let _ = self.pkg.add_data(cnt_sym, (sites.len() as u32 * 16).max(16), 3, false, empty_b, nr);
        let mut q_off = Vector::<u32>::new();
        for bi in 0..self.pkg.bodies.len() {
            let b = self.pkg.bodies.index_mut(bi);
            let mut has = false;
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                if sy < sym_off.len() && sym_off[sy] != NONE {
                    has = true;
                    break;
                }
            }
            if !has {
                continue;
            }
            q_off.truncate(0);
            for q in 0..b.syms.len() {
                let sy = b.syms[q] as usize;
                let off = if sy < sym_off.len() {
                    sym_off[sy]
                } else {
                    NONE
                };
                q_off.push(off);
                if off != NONE {
                    b.syms.set(q, cnt_sym);
                }
            }
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op == O_SYMADDR && q_off[t.a as usize] != NONE {
                    b.insts.set(
                        i,
                        Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: t.a, b: q_off[t.a as usize] + t.b, c: VNONE },
                    );
                }
            }
        }
        for k in 0..sites.len() {
            let cs = sites[k].1 as usize;
            self.pkg.syms.index_mut(cs).def = NONE;
            self.pkg.syms.index_mut(cs).own = false;
        }
        let _ = self.pkg.add_data(ss, (strings.len() as u32).max(1), 0, true, strings[0..strings.len()], nr);
        let ts = self.pkg.symbol("__sc_bhr.entries", SK_DATA);
        let _ = self.pkg.add_data(
            ts,
            (init.len() as u32).max(pb),
            log2(pb) as u8,
            false,
            init[0..init.len()],
            relocs[0..relocs.len()],
        );
        for s in [ss, ts, cnt_sym] {
            self.pkg.syms.index_mut(s as usize).unit = unit;
            self.pkg.syms.index_mut(s as usize).own = true;
        }
        let fid = self.pkg.add_file(file);
        self.reg_fn(unit, fid, "__sc_bh_table", "__sc_bhr.entries", 0);
        self.reg_fn(unit, fid, "__sc_bh_len", "", sites.len() as u64);
        self.reg_fn(unit, fid, "__sc_bh_counts", "__sc_bhr.counts", 0);
    }

    fn reg_fn(self: &mut Self, unit: u32, fid: u32, name: str, sym: str, n: u64) {
        self.nbodies += 1;
        self.err = "";
        self.reset(unit as ModuleId);
        self.bm = unit as ModuleId;
        self.noret = false;
        self.file = fid;
        let pi = self.ptr_int();
        let none: []u32 = [];
        let addr = sym.len() != 0;
        self.b.sig = self.b.signature(none, 0, false, ast::pick(addr, T_PTR, pi));
        let pb0: []u8 = [];
        let b0 = self.b.add_block(pb0);
        self.b.begin(b0);
        let v = if addr {
            self.symaddr(sym, SK_DATA)
        } else {
            self.iconst(pi, n)
        };
        let _ = self.inst(O_RET, T_NONE, 0, v, VNONE, VNONE);
        let _ = self.finish();
        self.tidy();
        let s = self.pkg.symbol(name, SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pkg.syms.index_mut(s as usize).unit = unit;
        self.pkg.syms.index_mut(s as usize).own = true;
    }

    fn reg_set_delta(self: &mut Self, unit: u32, fid: u32) {
        self.nbodies += 1;
        self.err = "";
        self.reset(unit as ModuleId);
        self.bm = unit as ModuleId;
        self.noret = false;
        self.file = fid;
        let pi = self.ptr_int();
        let tys: []u32 = [pi as u32];
        self.b.sig = self.b.signature(tys, 1, false, T_NONE);
        let pt: []u8 = [pi];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let d = self.b.param(b0, 0);
        let td = self.symaddr("__sc_bc_delta", SK_TLS);
        self.store(d, td, 0, false);
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        let _ = self.finish();
        self.tidy();
        let s = self.pkg.symbol("__sc_bc_set_delta", SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pkg.syms.index_mut(s as usize).unit = unit;
        self.pkg.syms.index_mut(s as usize).own = true;
    }

    fn reg_noop_hooks(self: &mut Self, unit: u32, fid: u32) {
        self.nbodies += 1;
        self.err = "";
        self.reset(unit as ModuleId);
        self.bm = unit as ModuleId;
        self.noret = false;
        self.file = fid;
        let tys: []u32 = [T_PTR as u32, T_PTR as u32];
        self.b.sig = self.b.signature(tys, 2, false, T_NONE);
        let pt: []u8 = [T_PTR, T_PTR];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        let _ = self.finish();
        self.tidy();
        let s = self.pkg.symbol("__sc_rt_bc_hooks", SK_FUNC);
        let _ = self.pkg.define(s, &self.b);
        self.pkg.syms.index_mut(s as usize).unit = unit;
        self.pkg.syms.index_mut(s as usize).own = true;
    }

    fn main_i(self: &mut Self, c: &mut cbe::CEmit, wants: bool, shut: u32) bool {
        let pb = self.pkg.ptr_bytes;
        let pi = self.ptr_int();
        let np = wants as u32;
        let tys: []u32 = [T_I32 as u32, T_PTR as u32];
        self.b.sig = self.b.signature(tys, 2, false, T_I32);
        let pt: []u8 = [T_I32, T_PTR];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let argc = self.b.param(b0, 0);
        let argv = self.b.param(b0, 1);
        if self.counts {
            let noa: []Value = [];
            let not: []u32 = [];
            let _ = self.call_sym("__sc_bc_init", noa, not, T_NONE);
            let f = self.symaddr("__sc_bc_dump", SK_FUNC);
            let fa: []Value = [f];
            let ft: []u32 = [T_PTR as u32];
            let _ = self.call_sym("atexit", fa, ft, T_I32);
        }
        if self.branch_hints {
            let f = self.symaddr("__sc_bh_dump", SK_FUNC);
            let fa: []Value = [f];
            let ft: []u32 = [T_PTR as u32];
            let _ = self.call_sym("atexit", fa, ft, T_I32);
        }
        if self.sample_profile {
            let noa: []Value = [];
            let not: []u32 = [];
            let _ = self.call_sym("__sc_sp_init", noa, not, T_NONE);
            let f = self.symaddr("__sc_sp_dump", SK_FUNC);
            let fa: []Value = [f];
            let ft: []u32 = [T_PTR as u32];
            let _ = self.call_sym("atexit", fa, ft, T_I32);
        }
        let mut args = Vector::<Value>::new();
        let mut atys = Vector::<u32>::new();
        if wants {
            let al = log2(pb);
            let mut leaves = Vector::<(u32, u8)>::new();
            leaves.push((0u32, T_PTR));
            leaves.push((pb, pi));
            leaves.push((2 * pb, pi));
            let lt = self.layout(3 * pb, al, &leaves);
            let vec = self.new_slot(TyI { cls: VC_MEM, mty: T_NONE, size: 3 * pb, align: pb });
            let zero = self.iconst(pi, 0);
            for k in 0..3u32 {
                self.store(zero, vec, k * pb, false);
            }
            let n = self.int_to(argc, pi, true);
            let some = self.icmp(C_SGT, argc, self.iconst(T_I32, 0));
            let done = self.block();
            self.split(some, done, false);
            let bytes = self.arith(O_MUL, n, self.iconst(pi, 2 * pb as u64));
            let atys3: []u32 = [T_PTR as u32, pi as u32, pi as u32];
            let sg = self.b.signature(atys3, 3, false, T_PTR);
            let g = self.sentinel1(c);
            let alv = self.iconst(pi, pb);
            let av: []Value = [g, bytes, alv];
            let at = self.b.pool_list(av);
            let k = self.sym("Global__alloc", SK_FUNC);
            let buf = self.inst(O_CALL, T_PTR, 3, k, sg, at);
            self.store(buf, vec, 0, false);
            self.store(n, vec, pb, false);
            self.store(n, vec, 2 * pb, false);
            let islot = self.new_slot(TyI { cls: VC_SCALAR, mty: pi, size: pb, align: pb });
            self.store(zero, islot, 0, false);
            let lp = self.block();
            self.jmp(lp);
            self.b.begin(lp);
            let i = self.load(pi, islot, 0, false);
            let pa = self.ptradd(argv, i, pb, 0);
            let s = self.load(T_PTR, pa, 0, false);
            let st: []u32 = [T_PTR as u32];
            let ssg = self.b.signature(st, 1, false, pi);
            let sv: []Value = [s];
            let sat = self.b.pool_list(sv);
            let sk = self.sym("strlen", SK_FUNC);
            let len = self.inst(O_CALL, pi, 1, sk, ssg, sat);
            let ea = self.ptradd(buf, i, 2 * pb, 0);
            self.store(s, ea, 0, false);
            self.store(len, ea, pb, false);
            let i1 = self.arith(O_ADD, i, self.iconst(pi, 1));
            self.store(i1, islot, 0, false);
            let more = self.icmp(C_ULT, i1, n);
            self.br(more, lp, done);
            self.b.begin(done);
            args.push(vec);
            atys.push(AGG | lt);
        }
        let usg = self.b.signature(atys[0..atys.len()], np, false, T_I32);
        let uat = self.b.pool_list(args[0..args.len()]);
        let uk = self.sym("__sc_user_main", SK_FUNC);
        let r = self.inst(O_CALL, T_I32, np as u16, uk, usg, uat);
        if shut != 0 {
            let noa: []Value = [];
            let not: []u32 = [];
            if (shut & 1) != 0 {
                let _ = self.call_sym("__sc_parallel_io_auto_shutdown", noa, not, T_NONE);
            }
            if (shut & 2) != 0 {
                let _ = self.call_sym("__sc_parallel_blocking_auto_shutdown", noa, not, T_NONE);
            }
            if (shut & 4) != 0 {
                let _ = self.call_sym("__sc_parallel_runtime_auto_shutdown", noa, not, T_NONE);
            }
        }
        let _ = self.inst(O_RET, T_NONE, 0, r, VNONE, VNONE);
        return true;
    }

    fn box_global_inner(
        self: &Self,
        c: &mut cbe::CEmit,
        bm: ModuleId,
        bt: TypeId,
        out_m: &mut ModuleId,
        out_t: &mut TypeId,
    ) bool {
        let by = *Lower::ast(c, bm).type_at(bt);
        let boxd = Lower::p(c).prelude_lookup("Box", true);
        if by.kind != TypeKind::TYPE_INSTANCE || boxd.node == NODE_NONE {
            return false;
        }
        let bit = *Lower::ast(c, bm).instance(by.as_data.inst);
        if bit.module != boxd.mid || bit.decl != boxd.node || bit.n < 1 || bit.n > 2 {
            return false;
        }
        if bit.n == 2 {
            let mut am = bm;
            let mut at = TYPE_NONE;
            if !c.mg.resolve(bm, bit.args[1], &mut am, &mut at) || !c.mg.is_global(am, at) {
                return false;
            }
        }
        return c.mg.resolve(bm, bit.args[0], out_m, out_t);
    }

    fn self_rec_kind(self: &mut Self, c: &mut cbe::CEmit, fm: ModuleId, ft: TypeId, self_m: str) u8 {
        let mut im = fm;
        let mut it = TYPE_NONE;
        if self.box_global_inner(c, fm, ft, &mut im, &mut it) {
            let mut ms = String::new();
            if c.mg.type_m(im, it, &mut ms) && ms.as_str() == self_m {
                return 1;
            }
            return 0;
        }
        if !Lower::is_enum(c, fm, ft) {
            return 0;
        }
        let mut nel = EnumL { ok: false };
        let pb = self.pkg.ptr_bytes;
        if !self.enum_of(c, fm, ft, &mut nel) || !nel.ok || nel.niche.kind != lay::NK_BOX || nel.niche.off != 0 || nel.niche.none != 0 || nel.niche.bytes != pb || nel.payload_off != 0 || nel.size != pb || nel.some == NODE_NONE {
            return 0;
        }
        let ny = *Lower::ast(c, fm).type_at(ft);
        let (ndm, ndn) = if ny.kind == TypeKind::TYPE_INSTANCE {
            let nit = *Lower::ast(c, fm).instance(ny.as_data.inst);
            (nit.module, nit.decl)
        } else {
            (ny.module, ny.as_data.decl)
        };
        let optd = Lower::p(c).prelude_lookup("Option", true);
        let is_std_opt = optd.node != NODE_NONE && ndm == optd.mid && ndn == optd.node;
        let mut fext = NODE_NONE;
        if ndn == NODE_NONE || !is_std_opt && c.mg.free_method(ndm, ndn, &mut fext) != NODE_NONE {
            return 0;
        }
        let mut nfl = self.take_fields();
        let ok = self.fields_of(c, fm, ft, &mut nfl) && nfl.len() == 1 && nfl[0].variant == nel.some && nfl[0].off == 0;
        let mut bm = fm;
        let mut bt = TYPE_NONE;
        let resolved = ok && c.mg.resolve(nfl[0].m, nfl[0].t, &mut bm, &mut bt);
        self.give_fields(nfl);
        if !resolved || !self.box_global_inner(c, bm, bt, &mut im, &mut it) {
            return 0;
        }
        let mut ms = String::new();
        if c.mg.type_m(im, it, &mut ms) && ms.as_str() == self_m {
            return 2;
        }
        return 0;
    }

    fn emit_glue_groups(
        self: &mut Self,
        c: &mut cbe::CEmit,
        dm: ModuleId,
        fl: &Vector<FieldAt>,
        el: &EnumL,
        is_enum: bool,
        fb: str,
        fields: []NodeId,
        base_ptr: Value,
        tag: Value,
        rec_at: &Vector<usize>,
        next_slot: Value,
    ) bool {
        let mut total_drops: usize = 0;
        for j in 0..fl.len() {
            if Lower::listed(fb, fields, fl[j].node) && self.freed(c, fl[j]).1 != TYPE_NONE {
                total_drops += 1;
            }
        }
        let saved_dni = self.drop_noinline;
        if total_drops >= 2 {
            self.drop_noinline = true;
        }
        let mut fr = Vector::<(ModuleId, TypeId)>::new();
        let mut k: usize = 0;
        let mut gi: usize = 0;
        for _ in 0..fl.len() {
            if k >= fl.len() {
                break;
            }
            let v = fl[k].variant;
            let mut end = k + 1;
            while end < fl.len() && fl[end].variant == v {
                end += 1;
            }
            fr.truncate(0);
            let mut any = false;
            for j in k..end {
                let r = if Lower::listed(fb, fields, fl[j].node) {
                    self.freed(c, fl[j])
                } else {
                    (fl[j].m, TYPE_NONE)
                };
                any = any || r.1 != TYPE_NONE;
                fr.push(r);
            }
            let rj = if gi < rec_at.len() {
                rec_at[gi]
            } else {
                usize::MAX
            };
            if any {
                let mut skip = NONE;
                if is_enum && v != NODE_NONE {
                    let mut hit = tag;
                    if el.niche.kind == lay::NK_NONE {
                        let mut d: i64 = 0;
                        if !self.variant_value(c, dm, v, &mut d) {
                            self.drop_noinline = saved_dni;
                            return false;
                        }
                        let dv = self.iconst(el.tag, d as u64);
                        hit = self.icmp(C_EQ, tag, dv);
                    }
                    let body = self.block();
                    skip = self.block();
                    self.br(hit, body, skip);
                    self.b.begin(body);
                }
                for j in k..end {
                    let (frm, frt) = fr[j - k];
                    if frt != TYPE_NONE {
                        let at = self.ptradd(base_ptr, VNONE, 0, fl[j].off);
                        if j == rj {
                            let np = self.load(T_PTR, at, 0, false);
                            self.store(np, next_slot, 0, false);
                        } else {
                            let _ = self.drop_at(c, frm, frt, at, 0);
                        }
                    }
                    if self.err.len() != 0 {
                        self.drop_noinline = saved_dni;
                        return false;
                    }
                }
                if skip != NONE {
                    self.jmp(skip);
                    self.b.begin(skip);
                }
            }
            k = end;
            gi += 1;
        }
        self.drop_noinline = saved_dni;
        return true;
    }

    fn glue_i(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, fb: str, fields: []NodeId) bool {
        let tys: []u32 = [T_PTR as u32];
        self.b.sig = self.b.signature(tys, 1, false, T_NONE);
        let pt: []u8 = [T_PTR];
        let b0 = self.b.add_block(pt);
        self.b.begin(b0);
        let me = self.b.param(b0, 0);
        let mut fl = Vector::<FieldAt>::new();
        let y = *Lower::ast(c, rm).type_at(rt);
        let decl = if y.kind == TypeKind::TYPE_ENUM {
            y.as_data.decl
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            Lower::ast(c, rm).instance(y.as_data.inst).decl
        } else {
            NODE_NONE
        };
        let dm = if y.kind == TypeKind::TYPE_INSTANCE {
            Lower::ast(c, rm).instance(y.as_data.inst).module
        } else {
            y.module
        };
        let is_enum = decl != NODE_NONE && Lower::ast(c, dm).at_const(decl).kind == NodeKind::NODE_ENUM;
        if is_enum && !Lower::ast(c, dm).enum_has_payload(decl) || y.kind != TypeKind::TYPE_FUNCTION && y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            if fb.len() != 0 {
                let k = self.sym(fb, SK_FUNC);
                let sg = self.b.signature(tys, 1, false, T_NONE);
                let ms: []Value = [me];
                let at = self.b.pool_list(ms);
                let _ = self.inst(O_CALL, T_NONE, 1, k, sg, at);
            }
            let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        if !self.fields_of(c, rm, rt, &mut fl) {
            return self.fail("glue-fields");
        }
        let mut el = EnumL { ok: false };
        if is_enum && !self.enum_of(c, rm, rt, &mut el) {
            return self.fail("glue-enum");
        }
        let mut rec_at = Vector::<usize>::new();
        let mut self_ti = TyI { cls: 0 };
        let mut self_m = String::new();
        let mut iter_ok = y.kind != TypeKind::TYPE_FUNCTION && (decl == NODE_NONE || !Lower::ast(c, dm).ext_agg(decl).is_union) && self.ty(
            c,
            rm,
            rt,
            &mut self_ti,
        ) && self_ti.size != 0 && c.mg.type_m(rm, rt, &mut self_m);
        let mut any_rec = false;
        if iter_ok {
            let mut k: usize = 0;
            for _ in 0..fl.len() {
                if k >= fl.len() {
                    break;
                }
                let v = fl[k].variant;
                let mut end = k + 1;
                while end < fl.len() && fl[end].variant == v {
                    end += 1;
                }
                let mut rj = usize::MAX;
                for j in k..end {
                    let (frm, frt) = if Lower::listed(fb, fields, fl[j].node) {
                        self.freed(c, fl[j])
                    } else {
                        (fl[j].m, TYPE_NONE)
                    };
                    if frt == TYPE_NONE {
                        continue;
                    }
                    if self.self_rec_kind(c, frm, frt, &self_m) != 0 {
                        if rj != usize::MAX {
                            iter_ok = false;
                            break;
                        }
                        rj = j;
                        any_rec = true;
                    } else if rj != usize::MAX {
                        iter_ok = false;
                        break;
                    }
                }
                if !iter_ok {
                    break;
                }
                rec_at.push(rj);
                k = end;
            }
        }
        if iter_ok && any_rec {
            let pb = self.pkg.ptr_bytes;
            let pi = self.ptr_int();
            let cur_slot = self.new_slot(TyI { cls: VC_SCALAR, mty: T_PTR, size: pb, align: pb });
            let free_slot = self.new_slot(TyI { cls: VC_SCALAR, mty: T_I8, size: 1, align: 1 });
            let next_slot = self.new_slot(TyI { cls: VC_SCALAR, mty: T_PTR, size: pb, align: pb });
            self.store(me, cur_slot, 0, false);
            self.store(self.iconst(T_I8, 0), free_slot, 0, false);
            let head = self.block();
            self.jmp(head);
            self.b.begin(head);
            let cur = self.load(T_PTR, cur_slot, 0, false);
            self.store(self.zero(T_PTR), next_slot, 0, false);
            if fb.len() != 0 {
                let k = self.sym(fb, SK_FUNC);
                let sg = self.b.signature(tys, 1, false, T_NONE);
                let ms: []Value = [cur];
                let at = self.b.pool_list(ms);
                let _ = self.inst(O_CALL, T_NONE, 1, k, sg, at);
            }
            let tag = if is_enum {
                if el.niche.kind != lay::NK_NONE {
                    self.niche_some(el.niche, cur)
                } else {
                    self.load(el.tag, cur, 0, false)
                }
            } else {
                VNONE
            };
            if !self.emit_glue_groups(c, dm, &fl, &el, is_enum, fb, fields, cur, tag, &rec_at, next_slot) {
                return false;
            }
            let do_free = self.block();
            let after_free = self.block();
            let fc = self.load(T_I8, free_slot, 0, false);
            let is_heap = self.icmp(C_NE, fc, self.iconst(T_I8, 0));
            self.br(is_heap, do_free, after_free);
            self.b.begin(do_free);
            if self_ti.align > 2 * pb {
                let dt: []u32 = [T_PTR as u32];
                let args: []Value = [cur];
                let _ = self.call_sym("sc_lk_aligned_free", args, dt, T_NONE);
                self.mark_ext("sc_lk_aligned_free");
            } else {
                let sz = self.iconst(pi, self_ti.size);
                let dt: []u32 = [T_PTR as u32, pi as u32];
                let args: []Value = [cur, sz];
                let _ = self.call_sym("sc_lk_free_sized", args, dt, T_NONE);
                self.mark_ext("sc_lk_free_sized");
            }
            self.jmp(after_free);
            self.b.begin(after_free);
            let nx = self.load(T_PTR, next_slot, 0, false);
            let more = self.icmp(C_NE, nx, self.zero(T_PTR));
            let cont = self.block();
            let done = self.block();
            self.br(more, cont, done);
            self.b.begin(cont);
            self.store(nx, cur_slot, 0, false);
            self.store(self.iconst(T_I8, 1), free_slot, 0, false);
            self.jmp(head);
            self.b.begin(done);
            let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
            return true;
        }
        if fb.len() != 0 {
            let k = self.sym(fb, SK_FUNC);
            let sg = self.b.signature(tys, 1, false, T_NONE);
            let ms: []Value = [me];
            let at = self.b.pool_list(ms);
            let _ = self.inst(O_CALL, T_NONE, 1, k, sg, at);
        }
        let tag = if is_enum {
            if el.niche.kind != lay::NK_NONE {
                self.niche_some(el.niche, me)
            } else {
                self.load(el.tag, me, 0, false)
            }
        } else {
            VNONE
        };
        rec_at.truncate(0);
        if !self.emit_glue_groups(c, dm, &fl, &el, is_enum, fb, fields, me, tag, &rec_at, VNONE) {
            return false;
        }
        let _ = self.inst(O_RET, T_NONE, 0, VNONE, VNONE, VNONE);
        return true;
    }

    const fn listed(fb: str, fields: []NodeId, node: NodeId) bool {
        if fb.len() == 0 {
            return true;
        }
        for i in 0..fields.len() {
            if fields[i] == node {
                return true;
            }
        }
        return false;
    }

    fn freed(self: &mut Self, c: &mut cbe::CEmit, f: FieldAt) (ModuleId, TypeId) {
        if f.t == TYPE_NONE || f.idx == 0xFFFFFFFF {
            return (f.m, TYPE_NONE);
        }
        let mut frm = f.m;
        let mut frt = f.t;
        if !c.mg.resolve(f.m, f.t, &mut frm, &mut frt) || !c.is_destructible(frm, frt) {
            return (f.m, TYPE_NONE);
        }
        return (frm, frt);
    }
}
