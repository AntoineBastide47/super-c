// CTFE generic unification, extend/interface conformance dispatch, direct calls, fast ops,
// and runtime/memory/allocator intercepts.
import ir::interp::core as *;
import ir::interp::exec as *;
import ir::interp::vm as *;
import std::spec::seq as *;
import math;
import ast::ast as *;
import module::loader as loader;
import ir::core as ir;
import ir::layout as lay;
import borrowck::facts as bcf;
import lexer::token as tok;
import lexer::token_type as *;
import utils::persist as *;

extend Interp {
    pub(module) fn subst_add(
        self: &mut Self,
        list: &mut Vector<ISub>,
        pmod: ModuleId,
        pnode: NodeId,
        am: ModuleId,
        at: TypeId,
    ) bool {
        for i in 0..list.len() {
            let sb = *list.at(i);
            if sb.pmod == pmod && sb.pnode == pnode {
                return self.teq(sb.am, sb.at, am, at);
            }
        }
        if list.len() >= 8 || list.len() != 0 && list.at(0).pmod != pmod {
            return false;
        }
        list.push(ISub { pmod: pmod, pnode: pnode, am: am, at: at });
        return true;
    }

    fn iunify(
        self: &mut Self,
        pm: ModuleId,
        pt: TypeId,
        am: ModuleId,
        at: TypeId,
        gm: ModuleId,
        gens: NodeList,
        list: &mut Vector<ISub>,
        depth: u32,
    ) bool {
        if depth > 8 || pt == TYPE_NONE || at == TYPE_NONE {
            return false;
        }
        let pa = self.p().module_ast_const(pm);
        let py = *pa.type_at(pt);
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if !self.rty(am, at, &mut rm, &mut rt) {
            return false;
        }
        if py.kind == TypeKind::TYPE_GENERIC && py.module == gm {
            let ga = self.p().module_ast_const(gm);
            for i in 0..gens.len {
                if ga.list(gens)[i as usize] == py.as_data.decl {
                    return self.subst_add(list, gm, py.as_data.decl, rm, rt);
                }
            }
        }
        if pa.type_concrete(pt) {
            return self.teq(pm, pt, rm, rt);
        }
        let ra = self.p().module_ast_const(rm);
        let ay = *ra.type_at(rt);
        if py.kind != ay.kind {
            return false;
        }
        if py.kind == TypeKind::TYPE_INSTANCE {
            let pi = *pa.instance(py.as_data.inst);
            let ai = *ra.instance(ay.as_data.inst);
            if pi.module != ai.module || pi.decl != ai.decl || pi.n != ai.n {
                return false;
            }
            for k in 0..pi.n {
                if !self.iunify(pm, pi.args[k as usize], rm, ai.args[k as usize], gm, gens, list, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if py.arr_like() {
            if py.kind != TypeKind::TYPE_MASK && !self.iunify(
                pm,
                py.as_data.arr.elem,
                rm,
                ay.as_data.arr.elem,
                gm,
                gens,
                list,
                depth + 1,
            ) {
                return false;
            }
            if py.is_vec() || py.arr_sym() && ay.arr_sym() {
                return self.iunify(pm, py.as_data.arr.len, rm, ay.as_data.arr.len, gm, gens, list, depth + 1);
            }
            if py.arr_sym() && !ay.arr_sym() {
                let ly = *pa.type_at(py.as_data.arr.len);
                let bt = if ly.kind == TypeKind::TYPE_GENERIC && ly.module == gm {
                    self.p().const_param_bt(gm, ly.as_data.decl)
                } else if ly.kind == TypeKind::TYPE_CONST {
                    ly.builtin()
                } else {
                    BuiltinType::BT_USIZE
                };
                let ct = unsafe (*self.p().module_ast_ptr(rm)).const_value(ay.as_data.arr.len, bt);
                return self.iunify(pm, py.as_data.arr.len, rm, ct, gm, gens, list, depth + 1);
            }
            if ay.arr_sym() {
                let ct = unsafe (*self.p().module_ast_ptr(pm)).const_value(py.as_data.arr.len, BuiltinType::BT_USIZE);
                return self.teq(pm, ct, rm, ay.as_data.arr.len);
            }
            return py.as_data.arr.len == ay.as_data.arr.len;
        }
        if py.kind == TypeKind::TYPE_REFERENCE || py.kind == TypeKind::TYPE_POINTER || py.kind == TypeKind::TYPE_SLICE {
            return self.iunify(pm, py.as_data.elem, rm, ay.as_data.elem, gm, gens, list, depth + 1);
        }
        return false;
    }

    fn match_conf_args(
        self: &mut Self,
        xm: ModuleId,
        iid: NodeId,
        gens: NodeList,
        dt: TypeId,
        dn: u8,
        wm: []ModuleId,
        wt: []TypeId,
        bmod: ModuleId,
        list: &mut Vector<ISub>,
        obinds: &mut Vector<ISub>,
    ) bool {
        let xa = self.p().module_syntax(xm);
        let ci = *xa.instance(xa.type_at(dt).as_data.inst);
        if ci.n != dn {
            return false;
        }
        for k in 0..ci.n {
            if !self.iunify(xm, ci.args[k as usize], wm[k as usize], wt[k as usize], xm, gens, list, 0) {
                return false;
            }
        }
        if !self.isub_bounds_hold(xm, iid, list, bmod) {
            return false;
        }
        for q in 0..list.len() {
            obinds.push(*list.at(q));
        }
        return true;
    }

    fn resolve_iface_args(self: &mut Self, bmod: ModuleId, iface: TypeId, wm: []mut ModuleId, wt: []mut TypeId) (
        bool,
        DefId,
        u8
    ) {
        let ba = self.p().module_ast_const(bmod);
        let di = *ba.instance(ba.type_at(iface).as_data.inst);
        for k in 0..di.n {
            if !self.rty(bmod, di.args[k as usize], &mut wm[k as usize], &mut wt[k as usize]) {
                return (false, DefId { module: di.module, node: di.decl }, di.n);
            }
        }
        return (true, DefId { module: di.module, node: di.decl }, di.n);
    }

    fn keyed_conf(
        self: &mut Self,
        b: &ir::CoreBody,
        ifd: DefId,
        iface: TypeId,
        sm: ModuleId,
        st: TypeId,
        obinds: &mut Vector<ISub>,
    ) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let mut wm: [ModuleId; 8] = [[0] = 0];
        let mut wt: [TypeId; 8] = [[0] = TYPE_NONE];
        let mut dn: u8 = 0;
        if iface != TYPE_NONE {
            let (rok, _, n) = self.resolve_iface_args(b.module, iface, wm[0..8], wt[0..8]);
            if !rok {
                return none;
            }
            dn = n;
        }
        let mut cands = Vector::<DefId>::new();
        self.iface_exts(ifd, &mut cands);
        for ci0 in 0..cands.len() {
            let xm = cands.at(ci0).module;
            let iid = cands.at(ci0).node;
            let xa = self.p().module_syntax(xm);
            let ed = xa.ext_extend(iid);
            let bp = ext_blanket_syn(xa, xm, iid);
            if bp < 0 {
                continue;
            }
            if !self.ext_readable(xm, iid) {
                return none;
            }
            let mut list = Vector::<ISub>::new();
            if !self.subst_add(&mut list, xm, xa.list(ed.generics)[bp as usize], sm, st) {
                continue;
            }
            let dt = xa.type_of(ed.interface_type);
            if iface != TYPE_NONE && dt != TYPE_NONE {
                let saved = obinds.len();
                if self.match_conf_args(xm, iid, ed.generics, dt, dn, wm[0..8], wt[0..8], b.module, &mut list, obinds) {
                    if list.len() as u32 == ed.generics.len {
                        return DefId { module: xm, node: iid };
                    }
                    obinds.truncate(saved);
                }
            } else if list.len() as u32 == ed.generics.len && self.isub_bounds_hold(xm, iid, &list, b.module) {
                for q in 0..list.len() {
                    obinds.push(*list.at(q));
                }
                return DefId { module: xm, node: iid };
            }
        }
        return none;
    }

    fn isub_bounds_hold(self: &Self, em: ModuleId, ext: NodeId, list: &Vector<ISub>, dm: ModuleId) bool {
        let xa = self.p().module_ast_const(em);
        let gens = xa.ext(ext).extend_def.generics;
        if gens.len > 8 {
            return true;
        }
        let mut lp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
        let mut la: [TypeId; 8] = [[0] = TYPE_NONE];
        for g in 0..gens.len {
            let gid = xa.list(gens)[g as usize];
            lp[g as usize] = DefId { module: em, node: gid };
            for q in 0..list.len() {
                if list.at(q).pmod == em && list.at(q).pnode == gid {
                    let mut gt = TYPE_NONE;
                    if self.ground_i(list.at(q).am, list.at(q).at, dm, &mut gt, 0) {
                        la[g as usize] = gt;
                    }
                }
            }
        }
        return self.p().ext_bounds_concrete(em, ext, &lp, &la, gens.len, dm, 0);
    }

    fn recv_of(
        self: &Self,
        m0: ModuleId,
        t0: TypeId,
        dm: &mut ModuleId,
        dn: &mut NodeId,
        n: &mut u8,
        am: *mut ModuleId,
        at: *mut TypeId,
    ) bool {
        let mut m = m0;
        let mut t = t0;
        for _ in 0..3 {
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            if !self.rty(m, t, &mut rm, &mut rt) {
                return false;
            }
            m = rm;
            t = rt;
            let y = *self.p().module_ast_const(m).type_at(t);
            if y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_POINTER {
                break;
            }
            t = y.as_data.elem;
        }
        let y = *self.p().module_ast_const(m).type_at(t);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            *dm = y.module;
            *dn = y.as_data.decl;
            *n = 0;
            return true;
        }
        let mut it = TyInstance {};
        if self.p().module_ast_const(m).targs_of(t, &mut it) {
            *dm = it.module;
            *dn = it.decl;
            *n = it.n;
            for i in 0..it.n {
                let mut gm: ModuleId = 0;
                let mut gt = TYPE_NONE;
                if !self.rty(m, it.args[i as usize], &mut gm, &mut gt) {
                    return false;
                }
                let mut g = TYPE_NONE;
                if !self.p().module_ast_const(gm).type_concrete(gt) && self.ground_i(gm, gt, gm, &mut g, 0) {
                    gt = g;
                }
                unsafe am[i as usize] = gm;
                unsafe at[i as usize] = gt;
            }
            return true;
        }
        return false;
    }

    pub(module) fn bind_extend(
        self: &mut Self,
        list: &mut Vector<ISub>,
        xm: ModuleId,
        extnode: NodeId,
        rn: u8,
        ram: *const ModuleId,
        rat: *const TypeId,
    ) bool {
        let xa = self.p().module_ast_const(xm);
        let gens = xa.ext(extnode).extend_def.generics;
        let target = xa.ext(extnode).extend_def.target_type;
        let pat = self.tof(xm, xa, target);
        if gens.len == 0 {
            let mut pi = TyInstance {};
            if rn == 0 || pat == TYPE_NONE || !xa.targs_of(pat, &mut pi) {
                return true;
            }
            if pi.n != rn {
                return false;
            }
            for j in 0..rn {
                if !self.teq(xm, unsafe pi.args[j as usize], unsafe ram[j as usize], unsafe rat[j as usize]) {
                    return false;
                }
            }
            return true;
        }
        if pat != TYPE_NONE && !ext_is_identity(xa, pat, xa, xm, extnode) {
            return self.bind_extend_solved(list, xm, extnode, pat, rn, ram, rat);
        }
        if xa.at_const(target).kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let targs = xa.at_const(target).as_data.type_path.args;
        let mut nt: u32 = 0;
        for k in 0..targs.len {
            nt += (xa.at_const(xa.list(targs)[k as usize]).kind != NodeKind::NODE_LIFETIME) as u32;
        }
        if nt != rn as u32 {
            return false;
        }
        let mut j: u32 = 0;
        for i in 0..rn {
            while xa.at_const(xa.list(targs)[j as usize]).kind == NodeKind::NODE_LIFETIME {
                j += 1;
            }
            let aid = xa.list(targs)[j as usize];
            j += 1;
            let ad = xa.resolution_def(aid);
            let ram_i = unsafe ram[i as usize];
            let rat_i = unsafe rat[i as usize];
            if ad.node != NODE_NONE && self.p().module_ast_const(ad.module).at_const(ad.node).kind == NodeKind::NODE_GENERIC_PARAM {
                if !self.subst_add(list, ad.module, ad.node, ram_i, rat_i) {
                    return false;
                }
            } else {
                let at2 = self.tof(xm, xa, aid);
                if at2 == TYPE_NONE {
                    return false;
                }
                let y2 = *xa.type_at(at2);
                if y2.kind == TypeKind::TYPE_GENERIC {
                    if !self.subst_add(list, y2.module, y2.as_data.decl, ram_i, rat_i) {
                        return false;
                    }
                } else if !self.teq(xm, at2, ram_i, rat_i) {
                    return false;
                }
            }
        }
        return ext_all_bound(list, xa, xm, extnode, pat);
    }

    fn bind_extend_solved(
        self: &mut Self,
        list: &mut Vector<ISub>,
        xm: ModuleId,
        extnode: NodeId,
        pat: TypeId,
        rn: u8,
        ram: *const ModuleId,
        rat: *const TypeId,
    ) bool {
        let xa = self.p().module_ast_const(xm);
        let gens = xa.ext(extnode).extend_def.generics;
        let mut pi = TyInstance {};
        let _ = xa.targs_of(pat, &mut pi);
        let np = ext_arity(xa, extnode, pi.n);
        if np > rn {
            return false;
        }
        for j in 0..np {
            let x = xarg_of(xa, unsafe pi.args[j as usize], xa, xm, gens);
            let ram_j = unsafe ram[j as usize];
            let rat_j = unsafe rat[j as usize];
            if x.kind == XA_FIXED {
                if !self.teq(xm, pi.args[j as usize], ram_j, rat_j) {
                    return false;
                }
                continue;
            }
            let gid = xa.list(gens)[x.par as usize];
            if x.kind == XA_PARAM {
                if !self.subst_add(list, xm, gid, ram_j, rat_j) {
                    return false;
                }
                continue;
            }
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            if x.kind != XA_FORM || !self.rty(ram_j, rat_j, &mut rm, &mut rt) {
                return false;
            }
            let y = *self.p().module_ast_const(rm).type_at(rt);
            let bt = self.p().const_param_bt(xm, gid);
            let mut q = i128::zero();
            if y.kind != TypeKind::TYPE_CONST || !xarg_solve(
                &x,
                y.cval(),
                bt,
                lay::target_for(self.p().arch).ptr == 4,
                &mut q,
            ) {
                return false;
            }
            let ct = unsafe (*self.p().module_ast_ptr(rm)).const_value(cval_bits(q), bt);
            if !self.subst_add(list, xm, gid, rm, ct) {
                return false;
            }
        }
        return ext_all_bound(list, xa, xm, extnode, pat);
    }

    pub(module) fn call(self: &mut Self, b: &ir::CoreBody, env: u32, t: &ir::Terminator) bool {
        let mut args = Vector::<IVal>::new();
        switch self.argpool.pop() {
            Some(v) => {
                args = v;
            },
            None => {},
        }
        args.clear();
        let ok = self.call_in(b, env, t, &mut args);
        self.argpool.push(args);
        return ok;
    }

    fn bind_extend_from(self: &mut Self, binds: &mut Vector<ISub>, m: ModuleId, rty: TypeId, fm: ModuleId, ext: NodeId) bool {
        let mut rdm: ModuleId = 0;
        let mut rdn = NODE_NONE;
        let mut rn: u8 = 0;
        let mut ram: [ModuleId; OBJ_ARGS] = [[0] = 0];
        let mut rat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
        if !self.recv_of(m, rty, &mut rdm, &mut rdn, &mut rn, &mut ram[0], &mut rat[0]) {
            return false;
        }
        let xa = self.p().module_ast_const(fm);
        let pat = self.tof(fm, xa, xa.ext(ext).extend_def.target_type);
        let mut pi = TyInstance {};
        if pat != TYPE_NONE && xa.targs_of(pat, &mut pi) && (pi.module != rdm || pi.decl != rdn) {
            return false;
        }
        return self.bind_extend(binds, fm, ext, rn, &ram[0], &rat[0]);
    }

    fn bind_targs(
        self: &mut Self,
        binds: &mut Vector<ISub>,
        b: &ir::CoreBody,
        start: u32,
        fm: ModuleId,
        ids: []NodeId,
        n: u32,
    ) bool {
        for i in 0..n {
            let mut am2: ModuleId = 0;
            let mut at2 = TYPE_NONE;
            if !self.rty_ground(b.module, b.targ_pool[(start + i) as usize], &mut am2, &mut at2) {
                return false;
            }
            if self.ty_no_const(am2, at2, 0) {
                return false;
            }
            if !self.subst_add(binds, fm, ids[i as usize], am2, at2) {
                return false;
            }
        }
        return true;
    }

    fn autoref_args(
        self: &mut Self,
        b: &ir::CoreBody,
        env: u32,
        t: &ir::Terminator,
        fm: ModuleId,
        fnode: NodeId,
        args: &mut Vector<IVal>,
    ) bool {
        let fa = self.p().module_ast_const(fm);
        let ps = fa.ext(fnode).function.params;
        let n = (t.args_len as usize).min(ps.len as usize);
        for i in 0..n {
            let v = *args.at(i);
            if i == 0 && v.kind == IV_PTR {
                let pn0 = fa.at_const(fa.list(ps)[0]);
                let pt0 = if pn0.kind == NodeKind::NODE_PARAMETER && pn0.as_data.parameter.ty != NODE_NONE {
                    self.tof(fm, fa, pn0.as_data.parameter.ty)
                } else {
                    TYPE_NONE
                };
                let ot = b.operand(b.oper_arg(t.args_start as usize)).ty;
                if pt0 != TYPE_NONE && fa.type_at(pt0).kind == TypeKind::TYPE_BUILTIN && ot != TYPE_NONE && self.p().module_ast_const(
                    b.module,
                ).type_at(ot).kind == TypeKind::TYPE_REFERENCE {
                    let mut lv = none();
                    if !self.loadp(v, &mut lv) {
                        return false;
                    }
                    args.set(0, lv);
                }
                continue;
            }
            if v.kind == IV_PTR {
                continue;
            }
            let pn = fa.at_const(fa.list(ps)[i]);
            if pn.kind != NodeKind::NODE_PARAMETER || pn.as_data.parameter.ty == NODE_NONE {
                continue;
            }
            let pty = self.tof(fm, fa, pn.as_data.parameter.ty);
            if pty == TYPE_NONE || fa.type_at(pty).kind != TypeKind::TYPE_REFERENCE {
                continue;
            }
            let op = b.operand(b.oper_arg(t.args_start as usize + i));
            if v.kind == IV_OBJ && op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                continue;
            }
            let mut obj: u32 = 0;
            let mut slot: u32 = 0;
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                if !self.resolve_place(b, env, op.data, &mut obj, &mut slot) {
                    return false;
                }
            } else {
                obj = self.obj_new(1);
                if obj == 0 {
                    return false;
                }
                self.obj_mut(obj).slots.set(0, v);
            }
            args.set(i, iv_ptr(fm, pty, obj, slot));
        }
        return true;
    }

    // Dispatch a Core IR `TM_CALL` terminator in the interpreter: evaluates arguments, resolves indirect
    // function/closure handles, short-circuits fast core integer ops and `extern` libm/malloc/panic
    // intercepts, resolves interface/extend generic bindings, checks `call_memo`, lowers/executes the
    // callee in a bounded call frame (`IT_MAX_FRAMES`), and writes single or multi-return outputs.
    fn call_in(self: &mut Self, b: &ir::CoreBody, env: u32, t: &ir::Terminator, args: &mut Vector<IVal>) bool {
        // Phase 1: evaluate argument operands and resolve indirect function-pointer or closure-env callees.
        let mut fm = t.callee.module;
        let mut fnode = t.callee.node;
        if t.is_variadic {
            return self.fail();
        }
        for i in 0..t.args_len {
            let opid = b.oper_arg((t.args_start + i) as usize);
            let v = self.operand(b, env, opid);
            if self.failed {
                return false;
            }
            args.push(v);
        }
        let mut closure = false;
        let mut clos_tm: ModuleId = 0;
        let mut clos_ty = TYPE_NONE;
        if fnode == NODE_NONE {
            let fv = self.operand(b, env, t.a);
            if self.failed {
                return false;
            }
            if fv.kind == IV_FN {
                fm = (fv.i >> 32) as ModuleId;
                fnode = (fv.i & 0xFFFFFFFF) as NodeId;
            } else if fv.kind == IV_OBJ {
                let op = self.obj_ptr(fv.i as u32);
                if op == null || unsafe (*op).clos == 0 {
                    return self.fail();
                }
                fm = unsafe (*op).dm;
                fnode = unsafe (*op).dn;
                closure = true;
                clos_tm = fv.tm;
                clos_ty = fv.ty;
                let ncap = unsafe (*op).slots.len();
                for ci in 0..ncap {
                    args.push(self.obj_ref(fv.i as u32).slots[ci]);
                }
            } else {
                return self.fail();
            }
        }
        let mut binds = Vector::<ISub>::new();
        if closure && clos_ty != TYPE_NONE {
            let mut ctm = clos_tm;
            let mut ctt = clos_ty;
            let _ = self.rty(clos_tm, clos_ty, &mut ctm, &mut ctt);
            let cy = *self.p().module_ast_const(ctm).type_at(ctt);
            if cy.fn_inst() {
                let it = *self.p().module_ast_const(ctm).instance(cy.as_data.fnp.sig);
                let mut pbuf: [NodeId; 8] = [[0] = NODE_NONE];
                let np = self.p().module_ast_const(it.module).fn_enclosing_generics(it.decl, &mut pbuf);
                let mut k: u32 = 0;
                while k < np && k < it.n as u32 {
                    binds.push(ISub { pmod: it.module, pnode: pbuf[k as usize], am: ctm, at: it.args[k as usize] });
                    k += 1;
                }
            }
        }
        let mut ext_bound = false;
        let mut is_extern = false;
        {
            if Ast::in_body(fnode) {
                closure = true;
            } else {
                let da = self.p().module_ast_const(fm);
                let k = da.at_const(fnode).kind;
                if closure || k == NodeKind::NODE_CLOSURE {
                    closure = true;
                    if k != NodeKind::NODE_CLOSURE {
                        return self.fail();
                    }
                } else {
                    if k != NodeKind::NODE_FUNCTION {
                        return self.fail();
                    }
                    if da.ext(fnode).function.needs_features() {
                        let nm = da.at_const(da.ext_name(fnode)).as_data.name.text;
                        self.it_trap_text(
                            IT_TRAP_UNSUPPORTED,
                            format(
                                "`{}` has no compile-time value",
                                self.src_of(fm).slice(nm.start as usize, nm.end as usize),
                            ),
                        );
                        return false;
                    }
                    is_extern = da.ext(fnode).function.is_extern() && da.ext(fnode).function.body == NODE_NONE;
                }
            }
        }
        // Phase 2: try zero-frame fast integer ops, `extern` libm/runtime intercepts, and cancel-probe stubs.
        if !closure && t.targs_len == 0 && t.iface == TYPE_NONE && t.dests_len <= 1 && !Ast::in_body(fnode) && (is_extern || fm == self.p().core_module) {
            if self.try_fast_op(b, env, t, fm, fnode, is_extern, args) {
                return !self.failed;
            }
        }
        if is_extern {
            let ld = self.libm_def(fm, fnode);
            if ld == NODE_NONE {
                return self.intercept(b, env, t, fm, fnode, args);
            }
            fm = self.p().rt_libm as ModuleId;
            fnode = ld;
        }
        let probe = self.p().sugar_item(loader::SugarItem::SI_CANCEL_PROBE);
        if !closure && fnode == probe.node && fm == probe.module {
            if t.dests_len >= 1 {
                let dp = b.dest_arg(t.dests_start as usize);
                self.write_place(b, env, dp, iv_int(b.module, b.place(dp).ty, 0));
            }
            return !self.failed;
        }
        // Phase 3: resolve interface dispatch to a concrete conformance method and collect extend/function generic bindings.
        if !closure {
            let mut container = NODE_NONE;
            let ck2 = self.container_of(fm, fnode, &mut container);
            if ck2 == 2 {
                let mut st_t = t.recv;
                if st_t == TYPE_NONE && t.args_len != 0 {
                    st_t = b.operand(b.oper_arg(t.args_start as usize)).ty;
                } else if st_t == TYPE_NONE && t.dests_len >= 1 {
                    st_t = b.place(b.dest_arg(t.dests_start as usize)).ty;
                }
                let mut sm2: ModuleId = 0;
                let mut st2 = TYPE_NONE;
                if st_t != TYPE_NONE && !self.rty(b.module, st_t, &mut sm2, &mut st2) {
                    if t.args_len != 0 && self.p().self_typed_param0(DefId { module: fm, node: fnode }) {
                        st_t = b.operand(b.oper_arg(t.args_start as usize)).ty;
                    } else if t.dests_len >= 1 {
                        st_t = b.place(b.dest_arg(t.dests_start as usize)).ty;
                    }
                }
                if st_t == TYPE_NONE || !self.rty(b.module, st_t, &mut sm2, &mut st2) {
                    return self.fail();
                }
                for _ in 0..3 {
                    let y2 = *self.p().module_ast_const(sm2).type_at(st2);
                    if y2.kind != TypeKind::TYPE_REFERENCE && y2.kind != TypeKind::TYPE_POINTER {
                        break;
                    }
                    let mut pm2: ModuleId = 0;
                    let mut pt2 = TYPE_NONE;
                    if !self.rty(sm2, y2.as_data.elem, &mut pm2, &mut pt2) {
                        return self.fail();
                    }
                    sm2 = pm2;
                    st2 = pt2;
                }
                let mut rdm: ModuleId = 0;
                let mut rdn = NODE_NONE;
                let mut rn: u8 = 0;
                let mut ram: [ModuleId; OBJ_ARGS] = [[0] = 0];
                let mut rat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
                let mut rb = BuiltinType::BT_COUNT;
                let yr = *self.p().module_ast_const(sm2).type_at(st2);
                if yr.kind == TypeKind::TYPE_BUILTIN {
                    rb = yr.builtin();
                } else if !self.recv_of(sm2, st2, &mut rdm, &mut rdn, &mut rn, &mut ram[0], &mut rat[0]) {
                    return self.fail();
                }
                let fa0 = self.p().module_ast_const(fm);
                let mnm = fa0.at_const(fa0.ext_name(fnode)).as_data.name.text;
                if rb != BuiltinType::BT_COUNT {
                    rdm = self.p().core_module;
                    rdn = self.p().builtin_decl(rb);
                }
                let mut kbinds = Vector::<ISub>::new();
                let mut kext = DefId { module: 0, node: NODE_NONE };
                let md = if t.iface != TYPE_NONE {
                    let mut ext = DefId { module: 0, node: NODE_NONE };
                    if rdn == NODE_NONE || !self.conf_by_args(
                        b,
                        t.iface,
                        rdm,
                        rdn,
                        rn,
                        &ram[0],
                        &rat[0],
                        &mut ext,
                        &mut kbinds,
                    ) {
                        if self.failed {
                            return false;
                        }
                        kbinds.clear();
                        ext = self.keyed_conf(b, DefId { module: fm, node: container }, t.iface, sm2, st2, &mut kbinds);
                        if ext.node == NODE_NONE {
                            return self.fail();
                        }
                    }
                    kext = ext;
                    let own = self.ext_own_method(ext, fm, mnm);
                    if own.node == NODE_NONE {
                        let di = *self.p().module_ast_const(b.module).instance(
                            self.p().module_ast_const(b.module).type_at(t.iface).as_data.inst,
                        );
                        let igens = fa0.ext(container).interface_def.generics;
                        let mut gi: u32 = 0;
                        while gi < igens.len && gi < di.n as u32 {
                            let mut wm: ModuleId = 0;
                            let mut wt = TYPE_NONE;
                            if !self.rty_ground(b.module, di.args[gi as usize], &mut wm, &mut wt) || !self.subst_add(
                                &mut binds,
                                fm,
                                fa0.list(igens)[gi as usize],
                                wm,
                                wt,
                            ) {
                                return self.fail();
                            }
                            gi += 1;
                        }
                    }
                    own
                } else {
                    let m0 = self.iface_method(
                        rdm,
                        rdn,
                        rb,
                        rn,
                        &ram[0],
                        &rat[0],
                        DefId { module: fm, node: container },
                        b.module,
                        fnode,
                        mnm,
                    );
                    if m0.node == NODE_NONE && !self.failed {
                        kext = self.keyed_conf(
                            b,
                            DefId { module: fm, node: container },
                            TYPE_NONE,
                            sm2,
                            st2,
                            &mut kbinds,
                        );
                    }
                    if self.failed {
                        return false;
                    }
                    let mk = if kext.node != NODE_NONE {
                        self.ext_own_method(kext, fm, mnm)
                    } else {
                        m0
                    };
                    mk
                };
                if md.node != NODE_NONE && kext.node != NODE_NONE && ext_keyed(
                    self.p().module_ast_const(kext.module),
                    kext.node,
                ) {
                    for q in 0..kbinds.len() {
                        if !self.subst_add(
                            &mut binds,
                            kbinds.at(q).pmod,
                            kbinds.at(q).pnode,
                            kbinds.at(q).am,
                            kbinds.at(q).at,
                        ) {
                            return self.fail();
                        }
                    }
                    ext_bound = true;
                }
                if md.node != NODE_NONE {
                    fm = md.module;
                    fnode = md.node;
                    let fa1 = self.p().module_ast_const(fm);
                    if fa1.at_const(fnode).kind != NodeKind::NODE_FUNCTION || fa1.ext(fnode).function.body == NODE_NONE {
                        return self.fail();
                    }
                } else if fa0.ext(fnode).function.body != NODE_NONE {
                    let mut gm2: ModuleId = 0;
                    let mut gt2 = TYPE_NONE;
                    if !self.rty_ground(sm2, st2, &mut gm2, &mut gt2) || !self.subst_add(
                        &mut binds,
                        fm,
                        container,
                        gm2,
                        gt2,
                    ) {
                        return self.fail();
                    }
                } else {
                    return self.fail();
                }
            }
            {
                let fa9 = self.p().module_ast_const(fm);
                if fa9.ext(fnode).function.body == NODE_NONE {
                    return self.fail();
                }
            }
            let mut ext = NODE_NONE;
            if !ext_bound && self.container_of(fm, fnode, &mut ext) == 1 {
                let xa = self.p().module_ast_const(fm);
                let xgens = xa.ext(ext).extend_def.generics;
                if xgens.len != 0 {
                    let mut bound = false;
                    if ext_keyed(xa, ext) && t.targs_len >= xgens.len {
                        if !self.bind_targs(&mut binds, b, t.targs_start, fm, xa.list(xgens), xgens.len) {
                            return self.fail();
                        }
                        bound = true;
                    } else if t.recv != TYPE_NONE {
                        bound = self.bind_extend_from(&mut binds, b.module, t.recv, fm, ext);
                    } else if t.args_len != 0 && self.p().self_first(DefId { module: fm, node: fnode }) {
                        let rty = b.operand(b.oper_arg(t.args_start as usize)).ty;
                        bound = self.bind_extend_from(&mut binds, b.module, rty, fm, ext);
                    }
                    if !bound && t.dests_len >= 1 {
                        let dty = b.place(b.dest_arg(t.dests_start as usize)).ty;
                        bound = dty != TYPE_NONE && self.bind_extend_from(&mut binds, b.module, dty, fm, ext);
                    }
                    if !bound {
                        let own = self.p().module_ast_const(fm).ext(fnode).function.generics.len;
                        if t.targs_len < xgens.len + own {
                            return self.fail();
                        }
                        if !self.bind_targs(&mut binds, b, t.targs_start, fm, xa.list(xgens), xgens.len) {
                            return self.fail();
                        }
                    }
                }
            }
            let fa = self.p().module_ast_const(fm);
            let fg = fa.ext(fnode).function.generics;
            if fg.len != 0 {
                if t.targs_len < fg.len {
                    return self.fail();
                }
                let skip = t.targs_len - fg.len;
                if !self.bind_targs(&mut binds, b, t.targs_start + skip, fm, fa.list(fg), fg.len) {
                    return self.fail();
                }
            }
        }
        // Phase 4: auto-ref arguments, probe `call_memo`, push a frame/region, run the lowered body, and write return slots.
        if !closure && !self.autoref_args(b, env, t, fm, fnode, args) {
            return false;
        }
        let mut memoable = t.dests_len <= 1 && binds.len() == 0 && !closure;
        for i in 0..args.len() {
            let ak = args.at(i).kind;
            if ak == IV_OBJ || ak == IV_PTR {
                memoable = false;
            }
        }
        let mkey = memo_key(fm, fnode, args);
        if memoable {
            let mut hv = none();
            if self.call_memo.find(mkey, fm, fnode, args, &mut hv) {
                if t.dests_len >= 1 {
                    let dp = b.dest_arg(t.dests_start as usize);
                    self.write_place(b, env, dp, hv);
                }
                return !self.failed;
            }
        }
        let mut is_constfn = false;
        if !closure {
            let fa2 = self.p().module_ast_const(fm);
            is_constfn = fa2.ext(fnode).function.is_const();
        }
        let bidx = self.body_of(fm, fnode, &binds, closure);
        if bidx < 0 {
            if is_constfn {
                self.constfn_fail();
            }
            return self.fail();
        }
        if self.nframes >= IT_MAX_FRAMES {
            self.it_trap(IT_TRAP_BUDGET_DEPTH, "const-eval call depth exceeded");
            return false;
        }
        let bb = self.body_at(bidx);
        let sb0 = self.subst.len();
        for i in 0..binds.len() {
            self.subst.push(*binds.at(i));
        }
        let prev_base = self.sub_base;
        self.sub_base = sb0;
        if binds.len() != 0 && !closure {
            let bad = self.steps_fail(fm, fnode);
            if bad != 0 {
                self.sub_base = prev_base;
                self.subst.truncate(sb0);
                if bad == 1 {
                    self.it_trap(IT_TRAP_UNSUPPORTED, "arithmetic overflow in a const-generic expression");
                } else if bad == 3 {
                    self.it_trap(IT_TRAP_UNSUPPORTED, "an index past the end of a const-generic array");
                } else {
                    self.it_trap(IT_TRAP_UNSUPPORTED, "a const-generic division truncates a negative quotient");
                }
                if is_constfn {
                    self.constfn_fail();
                }
                return false;
            }
        }
        self.fstack[self.nframes as usize] = DefId { module: fm, node: fnode };
        self.nframes += 1;
        let l0 = self.lvl;
        let a0 = self.alog.len();
        self.lvl = self.nframes as u8;
        self.ndepth += 1;
        let mut r = self.run_bidx(bidx, unsafe &*bb, args);
        self.ndepth -= 1;
        self.lvl = l0;
        self.region_close(a0, self.nframes as u8, l0);
        self.nframes -= 1;
        self.sub_base = prev_base;
        self.subst.truncate(sb0);

        if self.failed {
            if is_constfn {
                self.constfn_fail();
            } else if self.trap_kind != IT_TRAP_PANIC && !it_trap_is_ub(self.trap_kind) {
                self.trap_in_constfn = false;
            }
            return false;
        }
        if args.len() == 0 && binds.len() == 0 && !closure && !self.deferred {
            self.ran0.insert(fm as u64 << 32 | fnode as u64);
        }
        if t.dests_len == 1 && self.rets.len() > 1 {
            let id = self.obj_decl(self.rets.len() as u32, 0, NODE_NONE);
            if id == 0 {
                return false;
            }
            for k in 0..self.rets.len() {
                let rv = *self.rets.at(k);
                self.obj_mut(id).slots.set(k, rv);
            }
            let dty = b.place(b.dest_arg(t.dests_start as usize)).ty;
            r = IVal { kind: IV_OBJ, tm: b.module, ty: self.vty(b, dty), i: id, f: 0.0 };
        }
        if memoable && r.kind != IV_OBJ && r.kind != IV_PTR && !self.deferred {
            self.call_memo.put(mkey, fm, fnode, args, r);
        }
        for di in 0..t.dests_len {
            if di as usize >= self.rets.len() && di != 0 {
                break;
            }
            let dv = if di == 0 {
                r
            } else {
                *self.rets.at(di as usize)
            };
            let dp = b.dest_arg((t.dests_start + di) as usize);
            self.write_place(b, env, dp, dv);
        }
        return !self.failed;
    }

    const fn c_sym(self: &Self, fm: ModuleId, fnode: NodeId) tok::Span {
        let da = self.p().module_ast_const(fm);
        let pin = da.attr_of(fnode, AttrKind::ATTR_IMPORT);
        if pin != null {
            return unsafe (*pin).str_span;
        }
        return da.at_const(da.ext_name(fnode)).as_data.name.text;
    }

    fn libm_def(self: &mut Self, fm: ModuleId, fnode: NodeId) NodeId {
        let lm = self.p().rt_libm;
        if lm < 0 {
            return NODE_NONE;
        }
        let la = self.p().module_ast_const(lm as ModuleId);
        let ls = self.src_of(lm as ModuleId);
        if !self.libm_built {
            self.libm_built = true;
            for i in 0..la.attrs.len() {
                let at = la.attrs.at(i);
                if at.kind == AttrKind::ATTR_EXPORT as u8 && la.at_const(at.owner).kind == NodeKind::NODE_FUNCTION {
                    self.libm_ix.insert(fnv(ls.slice(at.str_span.start as usize, at.str_span.end as usize)), at.owner);
                }
            }
        }
        let cs = self.c_sym(fm, fnode);
        let sym = self.src_of(fm).slice(cs.start as usize, cs.end as usize);
        let d = switch self.libm_ix.get(&fnv(sym)) {
            Some(n) => *n,
            None => NODE_NONE,
        };
        if d == NODE_NONE {
            return NODE_NONE;
        }
        let es = unsafe (*la.attr_of(d, AttrKind::ATTR_EXPORT)).str_span;
        if ls.slice(es.start as usize, es.end as usize) != sym {
            return NODE_NONE;
        }
        return d;
    }

    pub(module) const fn libm_name<'a>(self: &Self, fm: ModuleId, nm: tok::Span, f32suf: &mut bool) str<'a> {
        let ln = (nm.end - nm.start) as usize;
        if ln == 0 || ln >= 24 {
            return "";
        }
        let full = self.src_of(fm).slice(nm.start as usize, nm.end as usize);
        *f32suf = ln > 1 && full.byte_at(ln - 1) == 102;
        if *f32suf {
            return full.slice(0, ln - 1);
        }
        return full;
    }

    fn heap_new(self: &mut Self, bytes: u64, tm: ModuleId, ty: TypeId, out: &mut IVal) bool {
        let o = self.obj_static(0);
        if o == 0 {
            return false;
        }
        self.obj_mut(o).heap = 1;
        self.obj_mut(o).bytes = bytes;
        *out = iv_ptr(tm, ty, o, 0);
        return true;
    }

    fn heap_release(self: &mut Self, id: u32) {
        self.esc_work.truncate(0);
        self.esc_work.push(id);
        while self.esc_work.len() != 0 {
            let oid = self.esc_work[self.esc_work.len() - 1];
            self.esc_work.truncate(self.esc_work.len() - 1);
            let nslots = self.obj_ref(oid).slots.len();
            for k in 0..nslots {
                let sv = self.obj_ref(oid).slots[k];
                if sv.kind == IV_OBJ {
                    let cid = sv.i as u32;
                    if self.obj_valid(cid) && self.obj_ref(cid).dead == 0 {
                        self.esc_work.push(cid);
                    }
                }
            }
            if self.obj_ref(oid).unchg == 0 {
                self.live_slots -= nslots as u64;
            }
            let o = self.obj_mut(oid);
            o.slots.clear();
            o.dead = DEAD_FREED;
        }
    }

    pub(module) fn fast_op_of(self: &mut Self, fm: ModuleId, fnode: NodeId, is_extern: bool) u16 {
        let key = fm as u64 << 32 | fnode as u64;
        switch self.fast_ops.get(&key) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
        let da = self.p().module_ast_const(fm);
        let nm = da.at_const(da.ext_name(fnode)).as_data.name.text;
        let mut tag: u16 = FO_NONE;
        if is_extern {
            let op = if self.span_is(fm, nm, "sc_wadd64") {
                FO_EX_WADD64
            } else if self.span_is(fm, nm, "sc_wsub64") {
                FO_EX_WSUB64
            } else if self.span_is(fm, nm, "sc_wmul64") {
                FO_EX_WMUL64
            } else if self.span_is(fm, nm, "sc_wshl64") {
                FO_EX_WSHL64
            } else if self.span_is(fm, nm, "sc_wshr64") {
                FO_EX_WSHR64
            } else if self.span_is(fm, nm, "sc_wsar64") {
                FO_EX_WSAR64
            } else if self.span_is(fm, nm, "sc_mulo_u64") {
                FO_EX_MULO_U64
            } else if self.span_is(fm, nm, "sc_mulo_i64") {
                FO_EX_MULO_I64
            } else if self.span_is(fm, nm, "sc_ctz64") {
                FO_EX_CTZ64
            } else if self.span_is(fm, nm, "sc_clz64") {
                FO_EX_CLZ64
            } else if self.span_is(fm, nm, "sc_popcount64") {
                FO_EX_POPCNT64
            } else {
                FO_NONE
            };
            tag = op;
        } else if fm == self.p().core_module {
            let fd = da.ext(fnode).function;
            let mut ext = NODE_NONE;
            if fd.is_const() && fd.body != NODE_NONE && fd.generics.len == 0 && self.container_of(fm, fnode, &mut ext) == 1 {
                let xd = da.ext_extend(ext);
                if xd.generics.len == 0 && xd.interface_type == NODE_NONE && xd.target_type != NODE_NONE {
                    let tty = self.tof(fm, da, xd.target_type);
                    if tty != TYPE_NONE {
                        let ty = *da.type_at(tty);
                        if ty.kind == TypeKind::TYPE_BUILTIN {
                            let bt = ty.builtin();
                            if bt_signed(bt) || bt_unsigned(bt) && bt != BuiltinType::BT_CHAR {
                                let op = if self.span_is(fm, nm, "wrapping_add") {
                                    FO_WADD
                                } else if self.span_is(fm, nm, "wrapping_sub") {
                                    FO_WSUB
                                } else if self.span_is(fm, nm, "wrapping_mul") {
                                    FO_WMUL
                                } else if self.span_is(fm, nm, "wrapping_neg") {
                                    FO_WNEG
                                } else if self.span_is(fm, nm, "wrapping_shl") {
                                    FO_WSHL
                                } else if self.span_is(fm, nm, "wrapping_shr") {
                                    FO_WSHR
                                } else if self.span_is(fm, nm, "saturating_add") {
                                    FO_SADD
                                } else if self.span_is(fm, nm, "saturating_sub") {
                                    FO_SSUB
                                } else if self.span_is(fm, nm, "saturating_mul") {
                                    FO_SMUL
                                } else if self.span_is(fm, nm, "rotate_left") {
                                    FO_ROTL
                                } else if self.span_is(fm, nm, "rotate_right") {
                                    FO_ROTR
                                } else if self.span_is(fm, nm, "trailing_zeros") {
                                    FO_CTZ
                                } else if self.span_is(fm, nm, "leading_zeros") {
                                    FO_CLZ
                                } else if self.span_is(fm, nm, "count_ones") {
                                    FO_POPCNT
                                } else {
                                    FO_NONE
                                };
                                if op != FO_NONE {
                                    tag = op as u16 | bt as u16 << 8;
                                }
                            }
                        }
                    }
                }
            }
        }
        self.fast_ops.insert(key, tag);
        return tag;
    }

    // Fast-path scalar evaluation of recognized core integer/bit-manipulation intrinsics and methods
    // (wrapping/saturating arithmetic, rotates, `ctz`/`clz`/`popcnt`, `mulo`) without lowering or pushing a frame.
    // Returns true iff handled (writing `t`'s destination); falls back to normal call execution otherwise.
    fn try_fast_op(
        self: &mut Self,
        b: &ir::CoreBody,
        env: u32,
        t: &ir::Terminator,
        fm: ModuleId,
        fnode: NodeId,
        is_extern: bool,
        args: &Vector<IVal>,
    ) bool {
        // Phase 1: check fast-op cache tag, arity, and integer operand kinds; record dependency edges for non-extern ops.
        if !is_extern && (self.p().icost_on || self.cur_item != loader::ITEM_NONE && self.p().idx().items.at(
            self.cur_item as usize,
        ).module == fm) {
            return false;
        }
        let tag = self.fast_op_of(fm, fnode, is_extern);
        let op = (tag & 0xFF) as u8;
        if op == FO_NONE {
            return false;
        }
        let nargs = args.len();
        let unary = op == FO_WNEG || op == FO_CTZ || op == FO_CLZ || op == FO_POPCNT || op == FO_EX_CTZ64 || op == FO_EX_CLZ64 || op == FO_EX_POPCNT64;
        if unary && (nargs != 1 || args.at(0).kind != IV_INT) {
            return false;
        }
        if !unary && (nargs != 2 || args.at(0).kind != IV_INT || args.at(1).kind != IV_INT) {
            return false;
        }
        if !is_extern {
            self.note_read(fm, fnode);
            self.note_body_edge(fm, fnode);
        }
        let rt = if t.dests_len >= 1 {
            b.place(b.dest_arg(t.dests_start as usize)).ty
        } else {
            TYPE_NONE
        };
        let x = args.at(0).i;
        let y = if unary {
            0i64
        } else {
            args.at(1).i
        };
        // Phase 2: evaluate 64-bit extern ops (`FO_EX_*`) or width-masked core integer wrapping/bit/saturating ops.
        let mut out = none();
        if op >= FO_EX_WADD64 {
            if op == FO_EX_MULO_U64 {
                let (_, o) = (x as u64).overflowing_mul(y as u64);
                out = iv_bool(b.module, rt, o);
            } else if op == FO_EX_MULO_I64 {
                let (_, o) = x.overflowing_mul(y);
                out = iv_bool(b.module, rt, o);
            } else {
                let r = if op == FO_EX_WADD64 {
                    x.wrapping_add(y)
                } else if op == FO_EX_WSUB64 {
                    x.wrapping_sub(y)
                } else if op == FO_EX_WMUL64 {
                    x.wrapping_mul(y)
                } else if op == FO_EX_WSHL64 {
                    x.wrapping_shl(y as u32)
                } else if op == FO_EX_WSHR64 {
                    (x as u64).wrapping_shr(y as u32) as i64
                } else if op == FO_EX_WSAR64 {
                    x.wrapping_shr(y as u32)
                } else if op == FO_EX_CTZ64 {
                    (x as u64).trailing_zeros() as i64
                } else if op == FO_EX_CLZ64 {
                    (x as u64).leading_zeros() as i64
                } else {
                    (x as u64).count_ones() as i64
                };
                out = iv_int(b.module, rt, r);
            }
        } else {
            let bt = (tag >> 8) as BuiltinType;
            let pw = self.pw();
            let bits = bt_bits(bt, pw);
            let mask: u64 = if bits == 64 {
                ~0u64
            } else {
                (1u64 << bits as u64) - 1u64
            };
            let signed = bt_signed(bt);
            let r = if op == FO_WADD {
                wrap_to(bt, x.wrapping_add(y), pw)
            } else if op == FO_WSUB {
                wrap_to(bt, x.wrapping_sub(y), pw)
            } else if op == FO_WMUL {
                wrap_to(bt, x.wrapping_mul(y), pw)
            } else if op == FO_WNEG {
                wrap_to(bt, 0i64.wrapping_sub(x), pw)
            } else if op == FO_WSHL {
                let sh = y as u32 & (bits - 1) as u32;
                wrap_to(bt, (x as u64).wrapping_shl(sh) as i64, pw)
            } else if op == FO_WSHR {
                let sh = y as u32 & (bits - 1) as u32;
                if signed {
                    wrap_to(bt, wrap_to(bt, x, pw).wrapping_shr(sh), pw)
                } else {
                    ((x as u64 & mask) >> sh as u64) as i64
                }
            } else if op == FO_ROTL {
                let sh = y as u32 & (bits - 1) as u32;
                let u = x as u64 & mask;
                let rot = if sh == 0 {
                    u
                } else {
                    (u << sh as u64 | u >> (bits as u32 - sh) as u64) & mask
                };
                wrap_to(bt, rot as i64, pw)
            } else if op == FO_ROTR {
                let sh = y as u32 & (bits - 1) as u32;
                let u = x as u64 & mask;
                let rot = if sh == 0 {
                    u
                } else {
                    (u >> sh as u64 | u << (bits as u32 - sh) as u64) & mask
                };
                wrap_to(bt, rot as i64, pw)
            } else if op == FO_CTZ {
                let u = x as u64 & mask;
                if u == 0 {
                    bits as i64
                } else {
                    u.trailing_zeros() as i64
                }
            } else if op == FO_CLZ {
                let u = x as u64 & mask;
                if u == 0 {
                    bits as i64
                } else {
                    (u.leading_zeros() as i32 - (64 - bits)) as i64
                }
            } else if op == FO_POPCNT {
                (x as u64 & mask).count_ones() as i64
            } else if signed {
                let min_v = if bits == 64 {
                    I64_MIN
                } else {
                    -(1i64 << (bits - 1) as i64)
                };
                let max_v = if bits == 64 {
                    I64_MAX
                } else {
                    (1i64 << (bits - 1) as i64) - 1
                };
                let sx = wrap_to(bt, x, pw);
                let sy = wrap_to(bt, y, pw);
                if op == FO_SADD {
                    let (s, o) = sx.overflowing_add(sy);
                    if o || s < min_v || s > max_v {
                        pick(sy < 0, min_v, max_v)
                    } else {
                        s
                    }
                } else if op == FO_SSUB {
                    let (d, o) = sx.overflowing_sub(sy);
                    if o || d < min_v || d > max_v {
                        pick(sy > 0, min_v, max_v)
                    } else {
                        d
                    }
                } else {
                    let (p, o) = sx.overflowing_mul(sy);
                    if o || p < min_v || p > max_v {
                        pick(sx < 0 != sy < 0, min_v, max_v)
                    } else {
                        p
                    }
                }
            } else {
                let ux = x as u64 & mask;
                let uy = y as u64 & mask;
                if op == FO_SADD {
                    let (s, o) = ux.overflowing_add(uy);
                    if o || s > mask {
                        mask as i64
                    } else {
                        s as i64
                    }
                } else if op == FO_SSUB {
                    if ux < uy {
                        0i64
                    } else {
                        (ux - uy) as i64
                    }
                } else {
                    let (p, o) = ux.overflowing_mul(uy);
                    if o || p > mask {
                        mask as i64
                    } else {
                        p as i64
                    }
                }
            };
            out = iv_int(b.module, rt, r);
        }
        if t.dests_len >= 1 {
            let dp = b.dest_arg(t.dests_start as usize);
            self.write_place(b, env, dp, out);
        }
        return true;
    }

    // Emulate whitelisted `extern` C/runtime calls at compile time: `malloc`/`realloc`/`free` against
    // the abstract heap (`IObj.heap`), `memset`/`memcpy`/`memmove`/`memcmp`, panic/overflow/div-zero
    // traps, capability probes, and deterministic IEEE-754 `libm` math functions.
    // Sets `self.ffi = true` and fails on unrecognized external symbols.
    fn intercept(
        self: &mut Self,
        b: &ir::CoreBody,
        env: u32,
        t: &ir::Terminator,
        fm: ModuleId,
        fnode: NodeId,
        args: &Vector<IVal>,
    ) bool {
        // Phase 1: intercept abstract heap allocator calls (`malloc`/`realloc`/`free`) with UAF and double-free checks.
        let da = self.p().module_ast_const(fm);
        let nm = da.at_const(da.ext_name(fnode)).as_data.name.text;
        let nargs = args.len();
        let mut ci = t.intr;
        if t.callee.node == NODE_NONE {
            ci = ir::ci_of_name(self.src_of(fm).slice(nm.start as usize, nm.end as usize));
        }
        let mut out = none();
        let rt = if t.dests_len >= 1 {
            b.place(b.dest_arg(t.dests_start as usize)).ty
        } else {
            TYPE_NONE
        };
        if self.span_is(fm, nm, "malloc") || self.span_is(fm, nm, "sc_lk_malloc_idx") {
            let want: usize = if self.span_is(fm, nm, "malloc") {
                1
            } else {
                2
            };
            if nargs != want || args.at(0).kind != IV_INT || args.at(0).i < 0 {
                return self.fail();
            }
            if !self.heap_new(args.at(0).i as u64, b.module, rt, &mut out) {
                return false;
            }
        } else if self.span_is(fm, nm, "realloc") {
            if nargs != 2 || args.at(0).kind != IV_PTR || args.at(1).kind != IV_INT || args.at(1).i < 0 {
                return self.fail();
            }
            let nbytes = args.at(1).i as u64;
            let pid = pv_obj(*args.at(0));
            if pid == 0 {
                if !self.heap_new(nbytes, b.module, rt, &mut out) {
                    return false;
                }
            } else {
                let blk = self.obj_ptr(pid);
                if blk == null || unsafe (*blk).heap == 0 || pv_off(*args.at(0)) != 0 {
                    return self.fail();
                }
                if unsafe (*blk).dead != 0 {
                    self.it_trap(IT_TRAP_UB_USE_AFTER_FREE, "use after free");
                    return false;
                }
                if unsafe (*blk).et != TYPE_NONE {
                    let esz = unsafe (*blk).esz;
                    if esz == 0 || nbytes % esz != 0 {
                        return self.fail();
                    }
                    if !self.obj_resize(pid, nbytes / esz) {
                        return false;
                    }
                }
                self.obj_mut(pid).bytes = nbytes;
                out = iv_ptr(b.module, rt, pid, 0);
            }
        } else if self.span_is(fm, nm, "free") || self.span_is(fm, nm, "sc_lk_free_sized") {
            let want: usize = if self.span_is(fm, nm, "free") {
                1
            } else {
                2
            };
            if nargs != want || args.at(0).kind != IV_PTR {
                return self.fail();
            }
            let pid = pv_obj(*args.at(0));
            if pid != 0 {
                let blk = self.obj_ptr(pid);
                if blk == null || unsafe (*blk).heap == 0 || pv_off(*args.at(0)) != 0 {
                    return self.fail();
                }
                if unsafe (*blk).dead != 0 {
                    self.it_trap(IT_TRAP_UB_DOUBLE_FREE, "double free");
                    return false;
                }
                self.heap_release(pid);
            }
            out = iv_unit();
            // Phase 2: intercept byte-memory intrinsics (`memset`/`memcpy`/`memmove`/`memcmp`) and runtime trap/panic hooks.
        } else if ci == ir::CI_MEMSET {
            if !self.mem_set(args, &mut out) {
                return false;
            }
        } else if ci == ir::CI_MEMCPY || ci == ir::CI_MEMMOVE {
            if !self.mem_cpy(args, ci == ir::CI_MEMMOVE, &mut out) {
                return false;
            }
        } else if self.span_is(fm, nm, "memcmp") {
            if !self.mem_cmp(b, args, rt, &mut out) {
                return false;
            }
        } else if self.span_is(fm, nm, "abort") {
            self.it_trap(IT_TRAP_PANIC, "abort reached at compile time");
            return false;
        } else if self.span_is(fm, nm, "__sc_panic_str") || self.span_is(fm, nm, "__sc_panic_str2") || self.span_is(
            fm,
            nm,
            "__sc_panic",
        ) {
            let mut text = Vector::<u8>::new();
            if nargs == 2 && self.ptr_bytes(*args.at(0), *args.at(1), &mut text) || nargs == 4 && self.ptr_bytes(
                *args.at(0),
                *args.at(1),
                &mut text,
            ) && self.ptr_bytes(*args.at(2), *args.at(3), &mut text) {
                let mut msg = String::new();
                msg.push_bytes(text[0..text.len()]);
                self.it_trap_text(IT_TRAP_PANIC, msg);
            } else {
                self.it_trap(IT_TRAP_PANIC, "panic reached at compile time");
            }
            return false;
        } else if self.span_is(fm, nm, "sc_int_overflow") || self.span_is(fm, nm, "sc_int_div_overflow") {
            self.it_trap(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            return false;
        } else if self.span_is(fm, nm, "sc_int_div_zero") {
            self.it_trap(IT_TRAP_UB_DIV_ZERO, "division by zero");
            return false;
        } else if self.span_is(fm, nm, "sc_has_i128") || self.span_is(fm, nm, "sc_has_f128") || self.span_is(
            fm,
            nm,
            "sc_has_f16",
        ) {
            if self.record_pause != 0 {
                return self.fail();
            }
            self.used_has_probe = true;
            out = iv_int(b.module, rt, 0);
            // Phase 3: dispatch exact/portable `libm` 1/2/3-arg float functions, or mark `self.ffi = true` and fail.
        } else {
            let mut f32suf = false;
            let name = self.libm_name(fm, self.c_sym(fm, fnode), &mut f32suf);
            if name.len() == 0 || nargs < 1 || nargs > 3 {
                self.ffi = true;
                return self.fail();
            }
            if self.pa_on && !libm_exact(name) || self.fm_refused() {
                return self.fail();
            }
            let mut inv: [f64; 3] = [0.0f64, 0.0f64, 0.0f64];
            for i in 0..nargs {
                if args.at(i).kind != IV_FLOAT {
                    return self.fail();
                }
                inv[i] = args.at(i).f;
            }
            let mut v: f64 = 0.0;
            let mut okm = false;
            if nargs == 1 {
                let r = if f32suf {
                    libm1f(name, inv[0] as f32)
                } else {
                    libm1(name, inv[0])
                };
                okm = r.ok;
                v = r.v;
            } else if nargs == 2 {
                if self.pa_on && name == "copysign" && inv[1] != inv[1] {
                    return self.fail();
                }
                let r = if f32suf {
                    libm2f(name, inv[0] as f32, inv[1] as f32)
                } else {
                    libm2(name, inv[0], inv[1])
                };
                okm = r.ok;
                v = r.v;
            } else if name == "fma" {
                v = if f32suf {
                    math::fmaf(inv[0] as f32, inv[1] as f32, inv[2] as f32)
                } else {
                    math::fma(inv[0], inv[1], inv[2])
                };
                okm = true;
            }
            if !okm {
                return self.fail();
            }
            out = iv_float(b.module, rt, v);
        }
        if t.dests_len >= 1 && out.kind != IV_UNIT {
            let dp = b.dest_arg(t.dests_start as usize);
            self.write_place(b, env, dp, out);
        }
        return !self.failed;
    }

    fn mem_set(self: &mut Self, args: &Vector<IVal>, out: &mut IVal) bool {
        if args.len() != 3 || args.at(0).kind != IV_PTR || args.at(1).kind != IV_INT || args.at(2).kind != IV_INT || args.at(
            2,
        ).i < 0 {
            return self.fail();
        }
        let n = args.at(2).i as u64;
        let pid = pv_obj(*args.at(0));
        if pid == 0 {
            if n != 0 {
                return self.fail();
            }
            *out = *args.at(0);
            return true;
        }
        if !self.obj_valid(pid) || self.obj_ref(pid).heap == 0 {
            return self.fail();
        }
        if self.obj_ref(pid).dead != 0 {
            let d = self.obj_ref(pid).dead;
            return self.dead_trap(d);
        }
        if self.obj_ref(pid).et == TYPE_NONE && pv_off(*args.at(0)) == 0 {
            let bytes = self.obj_ref(pid).bytes;
            if !self.obj_resize(pid, bytes) {
                return false;
            }
            let b2 = self.obj_mut(pid);
            b2.em = 0;
            b2.et = Ast::builtin(BuiltinType::BT_U8);
            b2.esz = 1;
        }
        let esz = self.obj_ref(pid).esz;
        if esz == 0 || n % esz != 0 {
            return self.fail();
        }
        let count = n / esz;
        let off = pv_off(*args.at(0)) as u64;
        if off + count > self.obj_ref(pid).slots.len() as u64 {
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
            return false;
        }
        let mut fill = none();
        if esz == 1 {
            fill = iv_int(0, Ast::builtin(BuiltinType::BT_U8), args.at(1).i & 0xff);
        } else {
            if args.at(1).i != 0 {
                return self.fail();
            }
            let bem = self.obj_ref(pid).em;
            let bet = self.obj_ref(pid).et;
            fill = self.zero_of(bem, bet, 0);
            if fill.kind == IV_NONE {
                return self.fail();
            }
        }
        let _ = self.obj_fill(pid, off, count, fill, 0);
        *out = *args.at(0);
        return true;
    }

    const fn ptr_elem_is_byte(self: &Self, v: IVal) bool {
        if v.ty == TYPE_NONE {
            return false;
        }
        let a = self.p().module_ast_const(v.tm);
        let y = *a.type_at(v.ty);
        if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
            return false;
        }
        let e = *a.type_at(y.as_data.elem);
        return e.kind == TypeKind::TYPE_BUILTIN && (e.builtin() == BuiltinType::BT_U8 || e.builtin() == BuiltinType::BT_I8 || e.builtin() == BuiltinType::BT_CHAR);
    }

    fn mem_cpy(self: &mut Self, args: &Vector<IVal>, mv: bool, out: &mut IVal) bool {
        if args.len() != 3 || args.at(0).kind != IV_PTR || args.at(1).kind != IV_PTR || args.at(2).kind != IV_INT || args.at(
            2,
        ).i < 0 {
            return self.fail();
        }
        let n = args.at(2).i as u64;
        if n == 0 {
            *out = *args.at(0);
            return true;
        }
        let did = pv_obj(*args.at(0));
        let sid = pv_obj(*args.at(1));
        if did == 0 || sid == 0 {
            return self.fail();
        }
        if !self.obj_valid(did) || !self.obj_valid(sid) {
            return self.fail();
        }
        let ddead = self.obj_ref(did).dead;
        let sdead = self.obj_ref(sid).dead;
        if ddead != 0 || sdead != 0 {
            return self.dead_trap(pick(ddead != 0, ddead, sdead));
        }
        if self.obj_ref(did).heap != 0 && self.obj_ref(did).et == TYPE_NONE && pv_off(*args.at(0)) == 0 && self.obj_ref(
            sid,
        ).esz != 0 {
            let bytes = self.obj_ref(did).bytes;
            let esz0 = self.obj_ref(sid).esz;
            let sem = self.obj_ref(sid).em;
            let set = self.obj_ref(sid).et;
            if bytes % esz0 == 0 && self.obj_resize(did, bytes / esz0) {
                let d2 = self.obj_mut(did);
                d2.em = sem;
                d2.et = set;
                d2.esz = esz0;
            }
        }
        let mut esz = self.obj_ref(did).esz;
        if self.obj_ref(did).heap == 0 {
            esz = 0;
            if self.ptr_elem_is_byte(*args.at(0)) {
                esz = 1;
            }
        }
        let mut ssz = self.obj_ref(sid).esz;
        if self.obj_ref(sid).heap == 0 {
            ssz = 0;
            if self.ptr_elem_is_byte(*args.at(1)) {
                ssz = 1;
            }
        }
        if esz == 0 || esz != ssz || n % esz != 0 {
            return self.fail();
        }
        let count = n / esz;
        let doff = pv_off(*args.at(0)) as u64;
        let soff = pv_off(*args.at(1)) as u64;
        if doff + count > self.obj_ref(did).slots.len() as u64 || soff + count > self.obj_ref(sid).slots.len() as u64 {
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
            return false;
        }
        let down = mv && did == sid && doff > soff;
        for k in 0..count {
            let i = if down {
                count - 1 - k
            } else {
                k
            };
            let sv = self.obj_ref(sid).slots[(soff + i) as usize];
            if sv.kind == IV_NONE {
                return self.fail();
            }
            let cloned = self.obj_clone(sv, 0);
            if cloned.kind == IV_NONE {
                return self.fail();
            }
            self.store(did, (doff + i) as usize, cloned);
        }
        *out = *args.at(0);
        return true;
    }

    const fn byte_block(self: &Self, o: &IObj, p: IVal) bool {
        if o.heap != 0 {
            return o.esz == 1;
        }
        return self.ptr_elem_is_byte(p);
    }

    fn mem_cmp(self: &mut Self, b: &ir::CoreBody, args: &Vector<IVal>, rt: TypeId, out: &mut IVal) bool {
        if args.len() != 3 || args.at(0).kind != IV_PTR || args.at(1).kind != IV_PTR || args.at(2).kind != IV_INT || args.at(
            2,
        ).i < 0 {
            return self.fail();
        }
        let n = args.at(2).i as u64;
        if n == 0 {
            *out = iv_int(b.module, rt, 0);
            return true;
        }
        let id1 = pv_obj(*args.at(0));
        let id2 = pv_obj(*args.at(1));
        if !self.obj_valid(id1) || !self.obj_valid(id2) || !self.byte_block(self.obj_ref(id1), *args.at(0)) || !self.byte_block(
            self.obj_ref(id2),
            *args.at(1),
        ) {
            return self.fail();
        }
        let d1 = self.obj_ref(id1).dead;
        let d2 = self.obj_ref(id2).dead;
        if d1 != 0 || d2 != 0 {
            return self.dead_trap(pick(d1 != 0, d1, d2));
        }
        let o1 = pv_off(*args.at(0)) as u64;
        let o2 = pv_off(*args.at(1)) as u64;
        if o1 + n > self.obj_ref(id1).slots.len() as u64 || o2 + n > self.obj_ref(id2).slots.len() as u64 {
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
            return false;
        }
        let mut r: i64 = 0;
        for i in 0..n {
            let s1 = self.obj_ref(id1).slots[(o1 + i) as usize];
            let s2 = self.obj_ref(id2).slots[(o2 + i) as usize];
            if s1.kind != IV_INT || s2.kind != IV_INT {
                let _ = self.bail();
                return false;
            }
            let va = s1.i & 0xff;
            let vb = s2.i & 0xff;
            if va != vb {
                r = 1;
                if va < vb {
                    r = 0 - 1;
                }
                break;
            }
        }
        *out = iv_int(b.module, rt, r);
        return true;
    }

    fn conf_by_args(
        self: &mut Self,
        b: &ir::CoreBody,
        iface: TypeId,
        rdm: ModuleId,
        rdn: NodeId,
        rn: u8,
        ram: *const ModuleId,
        rat: *const TypeId,
        out: &mut DefId,
        obinds: &mut Vector<ISub>,
    ) bool {
        let mut wm: [ModuleId; 8] = [[0] = 0];
        let mut wt: [TypeId; 8] = [[0] = TYPE_NONE];
        let (rok, ifd, dn) = self.resolve_iface_args(b.module, iface, wm[0..8], wt[0..8]);
        if !rok {
            return false;
        }
        let mut cands = Vector::<DefId>::new();
        self.iface_exts(ifd, &mut cands);
        for ci0 in 0..cands.len() {
            let xm = cands.at(ci0).module;
            let iid = cands.at(ci0).node;
            let xa = self.p().module_syntax(xm);
            let ed = xa.ext_extend(iid);
            let tg = xa.resolution_def(ed.target_type);
            if tg.module != rdm || tg.node != rdn {
                continue;
            }
            if !self.ext_readable(xm, iid) {
                return false;
            }
            let mut list = Vector::<ISub>::new();
            if !self.bind_extend(&mut list, xm, iid, rn, ram, rat) {
                continue;
            }
            let dt = xa.type_of(ed.interface_type);
            if dt == TYPE_NONE {
                return false;
            }
            if self.match_conf_args(xm, iid, ed.generics, dt, dn, wm[0..8], wt[0..8], b.module, &mut list, obinds) {
                *out = DefId { module: xm, node: iid };
                return true;
            }
        }
        return false;
    }

    fn iface_method(
        self: &mut Self,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
        rn: u8,
        ram: *const ModuleId,
        rat: *const TypeId,
        iface: DefId,
        scope: ModuleId,
        callee: NodeId,
        name: tok::Span,
    ) DefId {
        let ce = self.conf_ext_of(rdm, rdn, rb, rn, ram, rat, iface);
        if ce.node != NODE_NONE {
            return self.ext_own_method(ce, iface.module, name);
        }
        return self.find_method(rdm, rdn, rb, scope, iface.module, callee, name);
    }

    const fn rt_iface_is(self: &Self, iface: DefId, name: str) bool {
        return self.p().is_prelude_item(iface, name);
    }

    fn rt_members(self: &Self, m: ModuleId, t: TypeId, out: &mut Vector<TypeId>) bool {
        out.clear();
        let y = *self.p().module_ast_const(m).type_at(t);
        let mut it = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            it.decl = y.as_data.decl;
        } else if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        } else {
            it = *self.p().module_ast_const(m).instance(y.as_data.inst);
        }
        let da = self.p().module_ast_const(it.module);
        let dn = da.at_const(it.decl);
        if dn.kind != NodeKind::NODE_STRUCT && dn.kind != NodeKind::NODE_ENUM {
            return false;
        }
        let gens = da.ext(it.decl).aggregate.generics;
        let mut gp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
        let mut gn: u32 = 0;
        while gn < gens.len && gn < it.n as u32 && gn < 8 {
            gp[gn as usize] = DefId { module: it.module, node: da.list(gens)[gn as usize] };
            gn += 1;
        }
        let is_tuple = da.ext_agg(it.decl).is_tuple;
        let ms = da.ext(it.decl).aggregate.members;
        let mut tns = Vector::<NodeId>::new();
        for i in 0..ms.len {
            let mid = da.list(ms)[i as usize];
            let mn = da.at_const(mid);
            if dn.kind == NodeKind::NODE_STRUCT && (mn.kind == NodeKind::NODE_FIELD || is_tuple) {
                tns.push(da.member_type_node(mid, is_tuple));
            } else if mn.kind == NodeKind::NODE_VARIANT {
                for k in 0..mn.as_data.variant.payload.len {
                    let pid = da.list(mn.as_data.variant.payload)[k as usize];
                    tns.push(
                        pick(da.at_const(pid).kind == NodeKind::NODE_FIELD, da.at_const(pid).as_data.field.ty, pid),
                    );
                }
            }
        }
        for i in 0..tns.len() {
            let ft = self.tof(it.module, da, *tns.at(i));
            let mut g = TYPE_NONE;
            if ft == TYPE_NONE || !self.p().ground_local(it.module, ft, m, &gp, &it.args, gn, &mut g, 0) {
                return false;
            }
            out.push(g);
        }
        return true;
    }

    fn rt_satisfies(self: &mut Self, own: &mut bcf::Owner, m: ModuleId, t: TypeId, iface: DefId, depth: u32) bool {
        if depth > 8 || t == TYPE_NONE {
            return false;
        }
        let ma = self.p().module_ast_const(m);
        let y = *ma.type_at(t);
        if self.rt_iface_is(iface, "Free") {
            return own.owns(DefId { module: 0, node: NODE_NONE }, m, t);
        }
        let copy = self.rt_iface_is(iface, "Copy");
        let send = self.rt_iface_is(iface, "Send");
        let sync = self.rt_iface_is(iface, "Sync");
        if copy || send || sync {
            if y.kind == TypeKind::TYPE_BUILTIN || y.is_vec() {
                return true;
            }
            if y.kind == TypeKind::TYPE_POINTER {
                return copy;
            }
            if y.kind == TypeKind::TYPE_REFERENCE {
                if copy {
                    return y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
                }
                let si = pick(sync, iface, self.rt_marker(iface, "Sync"));
                return si.node != NODE_NONE && self.rt_satisfies(own, m, y.as_data.elem, si, depth + 1);
            }
            if y.kind == TypeKind::TYPE_DYN {
                return copy && y.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8;
            }
            if y.kind == TypeKind::TYPE_SLICE {
                return self.rt_satisfies(own, m, y.as_data.elem, iface, depth + 1);
            }
            if y.kind == TypeKind::TYPE_ARRAY {
                return self.rt_satisfies(own, m, y.as_data.arr.elem, iface, depth + 1);
            }
            if y.kind == TypeKind::TYPE_FUNCTION {
                return self.p().module_ast_const(y.module).at_const(y.as_data.decl).kind != NodeKind::NODE_CLOSURE;
            }
            if copy && own.owns(DefId { module: 0, node: NODE_NONE }, m, t) {
                return false;
            }
            if !copy {
                let mut rdm: ModuleId = 0;
                let mut rdn = NODE_NONE;
                if !self.rt_decl_of(m, t, &mut rdm, &mut rdn) {
                    return false;
                }
                if sync && self.span_is(
                    rdm,
                    self.p().module_ast_const(rdm).at_const(self.p().module_ast_const(rdm).ext_name(rdn)).as_data.name.text,
                    "UnsafeCell",
                ) && self.p().modules.at(rdm as usize).prelude {
                    return false;
                }
                if self.conf_ext_of(rdm, rdn, BuiltinType::BT_COUNT, 0, null, null, iface).node != NODE_NONE {
                    return true;
                }
            }
            let mut mt = Vector::<TypeId>::new();
            if !self.rt_members(m, t, &mut mt) {
                return false;
            }
            for i in 0..mt.len() {
                if !self.rt_satisfies(own, m, *mt.at(i), iface, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        let mut rdm: ModuleId = 0;
        let mut rdn = NODE_NONE;
        let mut rb = BuiltinType::BT_COUNT;
        let mut rn: u8 = 0;
        let mut ram: [ModuleId; OBJ_ARGS] = [[0] = 0];
        let mut rat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
        if y.kind == TypeKind::TYPE_BUILTIN {
            rb = y.builtin();
        } else if !self.recv_of(m, t, &mut rdm, &mut rdn, &mut rn, &mut ram[0], &mut rat[0]) {
            rdn = NODE_NONE;
        }
        if rb != BuiltinType::BT_COUNT || rdn != NODE_NONE {
            let ext = self.conf_ext_of(rdm, rdn, rb, rn, &ram[0], &rat[0], iface);
            if ext.node != NODE_NONE {
                let mut list = Vector::<ISub>::new();
                return self.bind_extend(&mut list, ext.module, ext.node, rn, &ram[0], &rat[0]) && self.rt_bounds_hold(
                    own,
                    ext,
                    &list,
                    depth,
                );
            }
        }
        return self.rt_blanket_conf(own, m, t, iface, depth).node != NODE_NONE;
    }

    fn rt_marker(self: &Self, peer: DefId, name: str) DefId {
        let ia = self.p().module_ast_const(peer.module);
        let items = ia.at_const(ia.root).as_data.program.items;
        for i in 0..items.len {
            let iid = ia.list(items)[i as usize];
            if ia.at_const(iid).kind == NodeKind::NODE_INTERFACE && self.span_is(
                peer.module,
                ia.at_const(ia.ext_name(iid)).as_data.name.text,
                name,
            ) {
                return DefId { module: peer.module, node: iid };
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    const fn rt_decl_of(self: &Self, m: ModuleId, t: TypeId, dm: &mut ModuleId, dn: &mut NodeId) bool {
        let y = *self.p().module_ast_const(m).type_at(t);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            *dm = y.module;
            *dn = y.as_data.decl;
            return true;
        }
        let mut it = TyInstance {};
        if self.p().module_ast_const(m).targs_of(t, &mut it) {
            *dm = it.module;
            *dn = it.decl;
            return true;
        }
        return false;
    }

    fn rt_bounds_hold(self: &mut Self, own: &mut bcf::Owner, ext: DefId, list: &Vector<ISub>, depth: u32) bool {
        let xa = self.p().module_ast_const(ext.module);
        let gens = xa.ext(ext.node).extend_def.generics;
        for g in 0..gens.len {
            let gid = xa.list(gens)[g as usize];
            let mut bm: ModuleId = 0;
            let mut bt = TYPE_NONE;
            for q in 0..list.len() {
                if list.at(q).pmod == ext.module && list.at(q).pnode == gid {
                    bm = list.at(q).am;
                    bt = list.at(q).at;
                }
            }
            if bt == TYPE_NONE {
                continue;
            }
            let bs = xa.ext(gid).generic_param.bounds;
            for b in 0..bs.len {
                let bi = xa.resolution_def(xa.list(bs)[b as usize]);
                if bi.node != NODE_NONE && self.p().module_ast_const(bi.module).at_const(bi.node).kind == NodeKind::NODE_INTERFACE && !self.rt_satisfies(
                    own,
                    bm,
                    bt,
                    bi,
                    depth + 1,
                ) {
                    return false;
                }
            }
        }
        return true;
    }

    fn rt_blanket_conf(self: &mut Self, own: &mut bcf::Owner, m: ModuleId, t: TypeId, iface: DefId, depth: u32) DefId {
        let mut out = Vector::<DefId>::new();
        self.rt_blanket_confs(own, m, t, iface, depth, &mut out);
        if out.len() == 0 {
            return DefId { module: 0, node: NODE_NONE };
        }
        return *out.at(0);
    }

    pub(module) fn rt_blanket_confs(
        self: &mut Self,
        own: &mut bcf::Owner,
        m: ModuleId,
        t: TypeId,
        iface: DefId,
        depth: u32,
        out: &mut Vector<DefId>,
    ) {
        self.ensure_ext_index();
        let nb = self.blanket_exts.len();
        for bi in 0..nb {
            let b = *self.blanket_exts.at(bi);
            if iface.node != NODE_NONE && (b.iface.module != iface.module || b.iface.node != iface.node) {
                continue;
            }
            if !self.ext_readable(b.ext.module, b.ext.node) {
                out.clear();
                return;
            }
            let xa = self.p().module_syntax(b.ext.module);
            let ed = xa.ext_extend(b.ext.node);
            let mut list = Vector::<ISub>::new();
            list.push(ISub { pmod: b.ext.module, pnode: xa.list(ed.generics)[b.bp as usize], am: m, at: t });
            if self.rt_bounds_hold(own, b.ext, &list, depth) {
                out.push(b.ext);
            }
        }
    }

    fn conf_ext_of(
        self: &mut Self,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
        rn: u8,
        ram: *const ModuleId,
        rat: *const TypeId,
        iface: DefId,
    ) DefId {
        let mid = if rdn == NODE_NONE {
            rb as u64
        } else {
            rdm as u64
        };
        let key = MKey { callee: iface.module as u64 << 32 | iface.node as u64, recv: mid << 32 | rdn as u64 };
        let mut start = self.conf_pool.len();
        let mut n: usize = 0;
        let memo = switch self.conf_memo.get(&key) {
            Some(v) => {
                start = (*v >> 32) as usize;
                n = (*v & 0xFFFFFFFFu64) as usize;
                true
            },
            None => false,
        };
        if !memo {
            let mut found = Vector::<DefId>::new();
            self.conf_ext_scan(rdm, rdn, rb, iface, &mut found);
            n = found.len();
            for i in 0..n {
                self.conf_pool.push(*found.at(i));
            }
        }
        let mut hit = DefId { module: 0, node: NODE_NONE };
        for i in start..start + n {
            let c = *self.conf_pool.at(i);
            if !self.ext_readable(c.module, c.node) {
                hit = DefId { module: 0, node: NODE_NONE };
                break;
            }
            let mut list = Vector::<ISub>::new();
            if self.bind_extend(&mut list, c.module, c.node, rn, ram, rat) {
                if hit.node == NODE_NONE {
                    hit = c;
                }
                if self.isub_bounds_hold(c.module, c.node, &list, c.module) {
                    hit = c;
                    break;
                }
            }
        }
        if !memo {
            if self.all_typed {
                self.conf_memo.insert(key, start as u64 << 32 | n as u64);
            } else {
                self.conf_pool.truncate(start);
            }
        }
        return hit;
    }

    fn conf_ext_scan(
        self: &mut Self,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
        iface: DefId,
        out: &mut Vector<DefId>,
    ) {
        let mut cands = Vector::<DefId>::new();
        self.iface_exts(iface, &mut cands);
        for i in 0..cands.len() {
            let c = *cands.at(i);
            let a = self.p().module_syntax(c.module);
            let ed = a.ext_extend(c.node);
            let mut hit = false;
            if rdn != NODE_NONE {
                let tg = a.resolution_def(ed.target_type);
                hit = tg.module == rdm && tg.node == rdn;
            } else {
                let tt = self.tof(c.module, a, ed.target_type);
                hit = tt != TYPE_NONE && a.type_at(tt).kind == TypeKind::TYPE_BUILTIN && a.type_at(tt).builtin() == rb;
            }
            if hit {
                out.push(c);
            }
        }
    }

    fn ensure_ext_index(self: &mut Self) {
        let p = self.p();
        let ver = p.modules.len() as u64 << 32 | p.gen_synth_items.len() as u64;
        if self.ext_ver == ver {
            return;
        }
        self.ext_ver = ver;
        self.ext_ix.clear();
        self.ext_pool.clear();
        self.blanket_exts.clear();
        let mut all = Vector::<DefId>::new();
        let mut keyed = Vector::<u128>::new();
        for mi in 0..p.modules.len() {
            let mm = mi as ModuleId;
            let a = p.module_syntax(mm);
            if a.nodes.len() == 0 {
                continue;
            }
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let iid = a.list(items)[i as usize];
                if a.at_const(iid).kind != NodeKind::NODE_EXTEND {
                    continue;
                }
                let ed = a.ext_extend(iid);
                if ed.interface_type == NODE_NONE || ed.target_type == NODE_NONE {
                    continue;
                }
                let ir = a.resolution_def(ed.interface_type);
                let def = DefId { module: mm, node: iid };
                let bp = ext_blanket_syn(a, mm, iid);
                if bp >= 0 {
                    self.blanket_exts.push(BlanketExt { ext: def, iface: ir, bp: bp });
                }
                if !p.is_gen_tmpl_ext(mm, iid) {
                    let idx = all.len() as u64;
                    all.push(def);
                    keyed.push((ir.module as u64 << 32 | ir.node as u64) as u128 << 32 | idx);
                }
            }
        }
        keyed.sort();
        self.ext_pool.reserve(keyed.len());
        for k in 0..keyed.len() {
            let ik = (keyed[k] >> 32) as u64;
            let c = *all.at((keyed[k] & 0xFFFFFFFF) as usize);
            let at = self.ext_pool.len() as u64;
            let v = switch self.ext_ix.get(&ik) {
                Some(x) => *x + 1,
                None => at << 32 | 1,
            };
            self.ext_ix.insert(ik, v);
            self.ext_pool.push(c);
        }
    }

    fn iface_exts(self: &mut Self, iface: DefId, out: &mut Vector<DefId>) {
        self.ensure_ext_index();
        let key = iface.module as u64 << 32 | iface.node as u64;
        if let Some(v) = self.ext_ix.get(&key) {
            let start = (*v >> 32) as usize;
            for i in start..start + (*v & 0xFFFFFFFFu64) as usize {
                out.push(*self.ext_pool.at(i));
            }
        }
    }

    pub(module) fn extend_matches_recv(
        self: &Self,
        mm: ModuleId,
        a: &Ast,
        target: NodeId,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
    ) bool {
        if target == NODE_NONE {
            return false;
        }
        if rdn != NODE_NONE {
            let tg = a.resolution_def(target);
            return tg.module == rdm && tg.node == rdn;
        }
        let tt = self.tof(mm, a, target);
        if tt == TYPE_NONE {
            return false;
        }
        let ty = a.type_at(tt);
        return ty.kind == TypeKind::TYPE_BUILTIN && ty.builtin() == rb;
    }

    fn ext_own_method(self: &Self, ext: DefId, nm: ModuleId, name: tok::Span) DefId {
        let xa = self.p().module_ast_const(ext.module);
        let ms = xa.ext(ext.node).extend_def.items;
        for j in 0..ms.len {
            let mid = xa.list(ms)[j as usize];
            if xa.at_const(mid).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let ms2 = xa.at_const(xa.ext_name(mid)).as_data.name.text;
            if self.src_of(ext.module).slice(ms2.start as usize, ms2.end as usize) == self.src_of(nm).slice(
                name.start as usize,
                name.end as usize,
            ) {
                return DefId { module: ext.module, node: mid };
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    fn find_method(
        self: &mut Self,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
        scope: ModuleId,
        nm: ModuleId,
        callee: NodeId,
        name: tok::Span,
    ) DefId {
        let mid = if rdn == NODE_NONE {
            rb as u64
        } else {
            rdm as u64
        };
        let key = MKey { callee: nm as u64 << 32 | callee as u64, recv: scope as u64 << 48 | mid << 32 | rdn as u64 };
        if self.all_typed {
            switch self.method_memo.get(&key) {
                Some(v) => {
                    return DefId { module: (*v >> 32) as ModuleId, node: (*v & 0xFFFFFFFFu64) as NodeId };
                },
                None => {},
            }
        }
        let found = self.find_method_scan(rdm, rdn, rb, scope, nm, name);
        if self.all_typed {
            self.method_memo.insert(key, found.module as u64 << 32 | found.node as u64);
        }
        return found;
    }

    fn find_method_scan(
        self: &Self,
        rdm: ModuleId,
        rdn: NodeId,
        rb: BuiltinType,
        scope: ModuleId,
        nm: ModuleId,
        name: tok::Span,
    ) DefId {
        let none2 = DefId { module: 0, node: NODE_NONE };
        let nmods = self.p().modules.len();
        let first = pick(rdn != NODE_NONE, rdm, scope);
        for s2 in 0..nmods + 2 {
            let mut mm: ModuleId = 0;
            if s2 == 0 {
                mm = first;
            } else if s2 == 1 {
                mm = scope;
            } else if rdn == NODE_NONE {
                mm = (s2 - 2) as ModuleId;
            } else {
                break;
            }
            if s2 == 1 && mm == first {
                continue;
            }
            let a = self.p().module_ast_const(mm);
            if a.nodes.len() == 0 {
                continue;
            }
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let iid = a.list(items)[i as usize];
                if a.at_const(iid).kind != NodeKind::NODE_EXTEND || self.p().is_gen_tmpl_ext(mm, iid) {
                    continue;
                }
                if !self.extend_matches_recv(mm, a, a.ext(iid).extend_def.target_type, rdm, rdn, rb) {
                    continue;
                }
                let ms = a.ext(iid).extend_def.items;
                for k in 0..ms.len {
                    let mid = a.list(ms)[k as usize];
                    if a.at_const(mid).kind != NodeKind::NODE_FUNCTION {
                        continue;
                    }
                    let mname = a.at_const(a.ext_name(mid)).as_data.name.text;
                    let asrc = self.src_of(mm);
                    let bsrc = self.src_of(nm);
                    let atxt = asrc.slice(mname.start as usize, mname.end as usize);
                    let btxt = bsrc.slice(name.start as usize, name.end as usize);
                    if atxt == btxt {
                        return DefId { module: mm, node: mid };
                    }
                }
            }
        }
        return none2;
    }
}
