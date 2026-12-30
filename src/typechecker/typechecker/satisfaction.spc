// Interface satisfaction (`type_satisfies*`, `bound_holds`), auto-marker checking
// (`Copy`, `Send`, `Sync`, `Free`, `Zeroable`), and `dyn`/conversion conformance.
import typechecker::typechecker::core as *;
import typechecker::typechecker::lifetimes as *;
import typechecker::typechecker::types as *;
import typechecker::typechecker::methods as *;
import typechecker::typechecker::gen_reflect as *;
import typechecker::typechecker::obligations as *;
import typechecker::typechecker::calls as *;
import typechecker::typechecker::ops_fmt as *;
import typechecker::typechecker::exprs as *;
import std::spec::seq as *;
import lexer::token as tok;
import lexer::token_type as *;
import ast::ast as *;
import utils::errors as diag;
import typechecker::render as *;
import utils::diag_codes as dc;

extend<'a> TypeChecker<'a> {
    pub(module) fn type_satisfies(self: &mut Self, ty: TypeId, iface: DefId, depth: i32) bool {
        return self.type_satisfies_in(ty, iface, EMPTY_TYS.as_slice()[0..0], depth);
    }

    pub(module) fn type_satisfies_in(self: &mut Self, ty: TypeId, iface: DefId, wa: []TypeId, depth: i32) bool {
        if self.type_at(ty).kind == TypeKind::TYPE_FIELD_PROJECTION {
            let powner = self.type_at(ty).as_data.proj.owner;
            let g = self.tc_cur_guard(ty);
            let mode = self.tc_proj_mode(ty);
            if self.ast_ref().type_concrete(powner) {
                return self.proj_fields_satisfy(powner, iface, depth, false, g, mode);
            }
            self.tc_add_proj_ob(ProjOb { fnd: self.icx.current_fn, owner: powner, iface: iface, guard: g, mode: mode });
            return true;
        }
        if ty == TYPE_NONE || ty == TYPE_ERROR || depth > BOUND_MAX_DEPTH {
            return true;
        }
        if self.is_copy_iface(iface) {
            return self.tc_copy_marker(ty, depth);
        }
        if (is_ph(iface, self.ph_hash) || is_ph(iface, self.ph_bhash) || is_ph(iface, self.ph_ord)) && !self.tc_cell_free(
            ty,
            depth,
        ) {
            return false;
        }
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_GENERIC {
            let gk = self.mod_ast_ref(y.module).at_const(y.as_data.decl);
            if gk.kind == NodeKind::NODE_GENERIC_PARAM && self.mod_ast_ref(y.module).ext_gparam(y.as_data.decl).is_const {
                return true;
            }
            return self.tc_param_entails(y.module, y.as_data.decl, iface, wa) || self.tc_blanket_satisfies(
                ty,
                iface,
                wa,
            );
        }
        if y.kind == TypeKind::TYPE_DYN {
            let di = *self.ast_ref().instance(y.as_data.inst);
            if di.decl == NODE_NONE {
                return false;
            }
            let mut ga = Tys8 {};
            let gn = self.tc_super_args(
                DefId { module: di.module, node: di.decl },
                di.args[0..di.n as usize],
                ty,
                iface,
                &mut ga,
                0,
            );
            return gn >= 0 && self.tc_args_match(ga.as_slice()[0..gn as usize], wa);
        }
        if self.is_send_iface(iface) {
            return self.tc_thread_marker(ty, false, depth);
        }
        if is_ph(iface, self.ph_fnptr) {
            return self.pkg().fn_value_type(self.ast_ref(), ty);
        }
        if self.is_sync_iface(iface) {
            return self.tc_thread_marker(ty, true, depth);
        }
        let mut tmod: ModuleId = 0;
        let mut tdecl = NODE_NONE;
        let mut iargs = Tys8 {};
        let in2 = self.tc_conf_subject(ty, &mut tmod, &mut tdecl, &mut iargs);
        if in2 < 0 {
            return false;
        }
        let mut imod: ModuleId = 0;
        let mut ea = Tys8 {};
        let mut en: i32 = 0;
        let extnode = self.tc_conform_ext_args(tmod, tdecl, iface, &iargs, in2, ty, wa, 0, &mut imod, &mut ea, &mut en);
        if extnode == NODE_NONE {
            return false;
        }
        let mut memo = in2 != 0;
        let mut wid = TYPE_NONE;
        if memo && wa.len() != 0 {
            for k in 0..wa.len() {
                let w = wa[k];
                memo = memo && w != TYPE_NONE && w != TYPE_ERROR;
            }
            if memo {
                wid = self.ast_mut().intern_dyn(iface.module, iface.node, wa, 0);
            }
        }
        let key = SatKey { ty: ty, depth: depth, kind: 0, iface: iface, args: wid };
        let mut f = SatFrame { fx: 0, mark_n: 0, on: false };
        if memo {
            let hit = self.sat_open(&key, &mut f);
            if hit >= 0 {
                return hit != 0;
            }
        }
        let mut r = self.ext_bounds_hold(imod, extnode, &ea, en, depth + 1);
        let mut k: i32 = 1;
        while !r && k < TC_MAX_CANDIDATES as i32 {
            let nx = self.tc_conform_ext_args(tmod, tdecl, iface, &iargs, in2, ty, wa, k, &mut imod, &mut ea, &mut en);
            if nx == NODE_NONE {
                break;
            }
            r = self.ext_bounds_hold(imod, nx, &ea, en, depth + 1);
            k += 1;
        }
        self.sat_close(key, &f, r);
        return r;
    }

    pub(module) fn tc_conf_subject(
        self: &mut Self,
        ty: TypeId,
        tmod: &mut ModuleId,
        tdecl: &mut NodeId,
        iargs: &mut Tys8,
    ) i32 {
        let y = *self.type_at(ty);
        let mut in2: i32 = 0;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            *tmod = y.module;
            *tdecl = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE || y.is_vec() {
            let mut inst = TyInstance {};
            let _ = self.ast_ref().targs_of(ty, &mut inst);
            *tmod = inst.module;
            *tdecl = inst.decl;
            let mut k: u8 = 0;
            while k < inst.n && in2 < 8 {
                iargs[in2 as usize] = inst.args[k as usize];
                in2 = in2 + 1;
                k = k + 1;
            }
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            let bd = self.pkg().builtin_decl(y.builtin());
            if bd == NODE_NONE {
                return -1;
            }
            *tmod = self.pkg().core_module;
            *tdecl = bd;
        } else {
            return -1;
        }
        return in2;
    }

    const fn sat_fx(self: &Self) usize {
        let e = &self.errors;
        return e.errors.len() + e.warns.len() + e.note_pool.len() + e.fixes.len() + self.ast_ref().proj_obs.len();
    }

    pub(module) fn sat_open(self: &mut Self, key: &SatKey, f: &mut SatFrame) i32 {
        f.on = self.derive_busy.len() == 0;
        if !f.on {
            return -1;
        }
        if self.sat_nest != 0 {
            switch self.sat_memo.get(key) {
                Some(v) => {
                    let w = *v;
                    if (w & 2u64) != 0 {
                        self.mark((w >> 32) as TypeId);
                    }
                    return (w & 1u64) as i32;
                },
                None => {},
            }
        }
        f.fx = self.sat_fx();
        f.mark_n = self.mark_n.get();
        self.sat_nest += 1;
        return -1;
    }

    pub(module) fn sat_close(self: &mut Self, key: SatKey, f: &SatFrame, r: bool) {
        if !f.on {
            return;
        }
        self.sat_nest -= 1;
        if self.sat_nest == 0 {
            if self.sat_memo.len() > 64 {
                self.sat_memo = Map::<SatKey, u64>::new();
            } else if self.sat_memo.len() != 0 {
                self.sat_memo.clear();
            }
            return;
        }
        // Memoize only pure frames (no diagnostics or deferred obligations emitted during the query).
        if self.sat_fx() == f.fx {
            let w = self.mark_recv.get() as u64 << 32 | pick(self.mark_n.get() != f.mark_n, 2u64, 0u64) | pick(
                r,
                1u64,
                0u64,
            );
            self.sat_memo.insert(key, w);
        }
    }

    pub(module) fn ext_bounds_hold(self: &mut Self, m: ModuleId, ext: NodeId, args: &Tys8, n: i32, depth: i32) bool {
        let gens = self.mod_ast_ref(m).ext(ext).extend_def.generics;
        let mut ps = Defs8 {};
        let np = pick(n < 8, n, 8);
        for g in 0..np {
            if g as u32 < gens.len {
                ps[g as usize] = DefId { module: m, node: self.mod_ast_ref(m).list(gens)[g as usize] };
            }
        }
        let mut g: u32 = 0;
        while g < gens.len && g as i32 < n {
            if args[g as usize] == TYPE_NONE {
                g = g + 1;
                continue;
            }
            let gb = self.mod_ast_ref(m).ext(self.mod_ast_ref(m).list(gens)[g as usize]).generic_param.bounds;
            for b in 0..gb.len {
                let bid = self.mod_ast_ref(m).list(gb)[b as usize];
                let bi = self.mod_ast_ref(m).resolution_def(bid);
                if bi.node == NODE_NONE {
                    continue;
                }
                let mut wa = Tys8 {};
                let wn = self.tc_bound_want(m, bid, bi, args[g as usize], &ps[0], &args[0], np, null, null, 0, &mut wa);
                if !self.type_satisfies_in(args[g as usize], bi, wa.as_slice()[0..wn as usize], depth) {
                    return false;
                }
            }
            g = g + 1;
        }
        return true;
    }

    pub(package) const fn is_free_iface(self: &Self, tr: DefId) bool {
        return is_ph(tr, self.ph_free);
    }
    pub(module) const fn iface_named(self: &Self, tr: DefId, name: str) bool {
        return self.pkg().is_prelude_item(tr, name);
    }
    pub(module) const fn is_send_iface(self: &Self, tr: DefId) bool {
        return is_ph(tr, self.ph_send);
    }
    pub(module) const fn is_copy_iface(self: &Self, tr: DefId) bool {
        return is_ph(tr, self.ph_copy);
    }
    pub(module) fn tc_fn_ptr(self: &mut Self, t: TypeId) bool {
        let y = *self.type_at(t);
        if y.kind == TypeKind::TYPE_FUNCTION {
            return self.pkg().fn_value_type(self.ast_ref(), t);
        }
        let h = self.pkg().prelude_lookup("FnPtr", true);
        return y.kind == TypeKind::TYPE_GENERIC && h.node != NODE_NONE && self.type_satisfies(
            t,
            DefId { module: h.mid, node: h.node },
            0,
        );
    }
    pub(module) fn tc_copy_marker(self: &mut Self, ty: TypeId, depth: i32) bool {
        if ty == TYPE_NONE || ty == TYPE_ERROR {
            return true;
        }
        if depth > BOUND_MAX_DEPTH {
            return false;
        }
        let y = *self.type_at(ty);
        let k = y.kind;
        if k == TypeKind::TYPE_GENERIC {
            return !self.tc_param_owns(y.module, y.as_data.decl);
        }
        if k == TypeKind::TYPE_ASSOC {
            return false;
        }
        if k == TypeKind::TYPE_BUILTIN || k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_NEVER || y.is_vec() {
            return true;
        }
        if k == TypeKind::TYPE_OPAQUE && self.tc_reg_type(ty) {
            return true;
        }
        if k == TypeKind::TYPE_REFERENCE {
            return y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
        }
        if k == TypeKind::TYPE_DYN {
            return y.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8;
        }
        if k == TypeKind::TYPE_SLICE || k == TypeKind::TYPE_ARRAY {
            return self.tc_copy_marker(y.as_data.elem, depth + 1);
        }
        if k == TypeKind::TYPE_FUNCTION {
            return !self.fn_owns(ty);
        }
        let key = SatKey { ty: ty, depth: depth, kind: 1, iface: DefId { module: 0, node: NODE_NONE }, args: TYPE_NONE };
        let mut f = SatFrame { fx: 0, mark_n: 0, on: false };
        let hit = self.sat_open(&key, &mut f);
        if hit >= 0 {
            return hit != 0;
        }
        let r = self.tc_copy_aggregate(ty, depth);
        self.sat_close(key, &f, r);
        return r;
    }
    fn tc_marker_elem(
        self: &mut Self,
        om: ModuleId,
        tn: NodeId,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        is_copy: bool,
        sync: bool,
        depth: i32,
    ) bool {
        if is_copy {
            return self.tc_copy_marker(self.tc_member_type(self.lower_type_in(om, tn), gp, ga, gn), depth + 1);
        }
        return self.tc_member_marker(om, tn, gp, ga, gn, sync, depth);
    }

    fn tc_agg_members_marker(
        self: &mut Self,
        om: ModuleId,
        od: NodeId,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        is_copy: bool,
        sync: bool,
        depth: i32,
    ) bool {
        let dn = *self.mod_ast_ref(om).at_const(od);
        let is_enum = dn.kind == NodeKind::NODE_ENUM;
        if dn.kind != NodeKind::NODE_STRUCT && !is_enum {
            return false;
        }
        let is_tuple = self.mod_ast_ref(om).ext_agg(od).is_tuple;
        let ms = self.mod_ast_ref(om).ext(od).aggregate.members;
        for i in 0..ms.len {
            let mid = self.mod_ast_ref(om).list(ms)[i as usize];
            let mn = *self.mod_ast_ref(om).at_const(mid);
            if !is_enum && (mn.kind == NodeKind::NODE_FIELD || is_tuple) {
                let tn = pick(mn.kind == NodeKind::NODE_FIELD, mn.as_data.field.ty, mid);
                if !self.tc_marker_elem(om, tn, gp, ga, gn, is_copy, sync, depth) {
                    return false;
                }
            } else if is_enum && mn.kind == NodeKind::NODE_VARIANT {
                for p in 0..mn.as_data.variant.payload.len {
                    let pid = self.mod_ast_ref(om).list(mn.as_data.variant.payload)[p as usize];
                    let pe = *self.mod_ast_ref(om).at_const(pid);
                    let tn = pick(pe.kind == NodeKind::NODE_FIELD, pe.as_data.field.ty, pid);
                    if !self.tc_marker_elem(om, tn, gp, ga, gn, is_copy, sync, depth) {
                        return false;
                    }
                }
            }
        }
        return true;
    }

    fn tc_copy_aggregate(self: &mut Self, ty: TypeId, depth: i32) bool {
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(ty, &mut om, &mut od, &mut gp, &mut ga, &mut gn) || self.tc_type_is_free(ty) {
            return false;
        }
        if om == self.ph_slicemut.mid && od == self.ph_slicemut.node {
            return false;
        }
        if self.tc_is_gen_struct(om, od) {
            let gi = self.tc_gen_expand(ty, tok::Span::empty(), false);
            if gi < 0 {
                return self.tc_gen_tmpl_always_copy(om, od);
            }
            let nf = self.gen_infos[gi as usize].fields.len();
            for i in 0..nf {
                let ft = self.gen_infos[gi as usize].fields.at(i).ty;
                if !self.tc_copy_marker(ft, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        return self.tc_agg_members_marker(om, od, &gp[0], &ga[0], gn, true, false, depth);
    }

    fn tc_gen_tmpl_always_copy(self: &Self, om: ModuleId, od: NodeId) bool {
        let a = self.mod_ast_ref(om);
        return self.tc_gen_list_always_copy(om, a.ext(od).aggregate.members, 0);
    }

    fn tc_gen_list_always_copy(self: &Self, om: ModuleId, list: NodeList, depth: u32) bool {
        if depth > 16 {
            return false;
        }
        let a = self.mod_ast_ref(om);
        for i in 0..list.len {
            let mid = a.list(list)[i as usize];
            let mn = *a.at_const(mid);
            if mn.kind == NodeKind::NODE_FIELD {
                if self.tc_attr(om, mid, AttrKind::ATTR_OWNED) != null {
                    return false;
                }
                let ftn = mn.as_data.field.ty;
                if ftn == NODE_NONE || a.at_const(ftn).kind != NodeKind::NODE_POINTER_TYPE {
                    return false;
                }
            } else if mn.kind == NodeKind::NODE_FIELD_FOR {
                let b = a.ext(mid).for_stmt.body;
                if b != NODE_NONE && !self.tc_gen_list_always_copy(
                    om,
                    a.at_const(b).as_data.block.statements,
                    depth + 1,
                ) {
                    return false;
                }
            } else if mn.kind == NodeKind::NODE_FIELD_IF {
                let mut cur = mid;
                while cur != NODE_NONE && a.at_const(cur).kind == NodeKind::NODE_FIELD_IF {
                    let ifs = a.at_const(cur).as_data.if_stmt;
                    if ifs.then_branch != NODE_NONE && !self.tc_gen_list_always_copy(
                        om,
                        a.at_const(ifs.then_branch).as_data.block.statements,
                        depth + 1,
                    ) {
                        return false;
                    }
                    cur = ifs.else_branch;
                }
                if cur != NODE_NONE && a.at_const(cur).kind == NodeKind::NODE_BLOCK && !self.tc_gen_list_always_copy(
                    om,
                    a.at_const(cur).as_data.block.statements,
                    depth + 1,
                ) {
                    return false;
                }
            }
        }
        return true;
    }
    pub(module) const fn in_unsafe_cell(self: &Self) bool {
        if self.current_self == NODE_NONE {
            return false;
        }
        let hit = self.ph_unsafecell;
        return hit.node != NODE_NONE && self.ast_ref().module == hit.mid && self.current_self == hit.node;
    }
    pub(module) const fn is_sync_iface(self: &Self, tr: DefId) bool {
        return is_ph(tr, self.ph_sync);
    }
    pub(module) const fn is_unsafe_cell_decl(self: &Self, om: ModuleId, od: NodeId) bool {
        let hit = self.ph_unsafecell;
        return hit.node != NODE_NONE && hit.mid == om && hit.node == od;
    }
    fn tc_thread_marker(self: &mut Self, ty: TypeId, sync: bool, depth: i32) bool {
        if ty == TYPE_NONE || depth > BOUND_MAX_DEPTH {
            return true;
        }
        let y = *self.type_at(ty);
        let k = y.kind;
        if k == TypeKind::TYPE_GENERIC || k == TypeKind::TYPE_ASSOC {
            return true;
        }
        if k == TypeKind::TYPE_POINTER {
            return false;
        }
        if k == TypeKind::TYPE_REFERENCE {
            return self.tc_thread_marker(y.as_data.elem, true, depth + 1);
        }
        if k == TypeKind::TYPE_SLICE || k == TypeKind::TYPE_ARRAY {
            return self.tc_thread_marker(y.as_data.elem, sync, depth + 1);
        }
        if k == TypeKind::TYPE_BUILTIN || y.is_vec() {
            return true;
        }
        if k == TypeKind::TYPE_DYN {
            return false;
        }
        if k == TypeKind::TYPE_FUNCTION {
            if y.fn_sig() {
                return true;
            }
            let fnn = self.mod_ast_ref(y.module).at_const(y.as_data.decl);
            if fnn.kind != NodeKind::NODE_CLOSURE {
                return true;
            }
            let caps = self.mod_ast_ref(y.module).ext(y.as_data.decl).closure.captures;
            let cl = self.mod_ast_ref(y.module).ext_closure(y.as_data.decl);
            if sync && cl.mut_caps != 0 {
                return false;
            }
            for i in 0..caps.len {
                let cid = self.mod_ast_ref(y.module).list(caps)[i as usize];
                let ct1 = self.tc_foreign_type_of(y.module, cid);
                let cty = self.reintern_from(y.module, ct1);
                let ci = self.marker_iface(sync || (cl.ref_caps >> i & 1u32) != 0);
                if ci.node != NODE_NONE && !self.type_satisfies(cty, ci, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        let key = SatKey {
            ty: ty,
            depth: depth,
            kind: pick(sync, 3u32, 2u32),
            iface: DefId { module: 0, node: NODE_NONE },
            args: TYPE_NONE,
        };
        let mut f = SatFrame { fx: 0, mark_n: 0, on: false };
        let hit = self.sat_open(&key, &mut f);
        if hit >= 0 {
            return hit != 0;
        }
        let r = self.tc_thread_aggregate(ty, sync, depth);
        self.sat_close(key, &f, r);
        return r;
    }
    fn tc_thread_aggregate(self: &mut Self, ty: TypeId, sync: bool, depth: i32) bool {
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(self.strip(ty), &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            return false;
        }
        if sync && self.is_unsafe_cell_decl(om, od) {
            return false;
        }
        let ci = self.marker_iface(sync);
        if ci.node != NODE_NONE {
            let mut imod: ModuleId = 0;
            let mut ea = Tys8 {};
            let mut en: i32 = 0;
            let extnode = self.tc_conform_ext(om, od, ci, TYPE_NONE, &ga, gn, &mut imod, &mut ea, &mut en);
            if extnode != NODE_NONE {
                return self.ext_bounds_hold(imod, extnode, &ea, en, depth + 1);
            }
        }
        if self.tc_is_gen_struct(om, od) {
            let gi = self.tc_gen_expand(self.strip(ty), tok::Span::empty(), false);
            if gi < 0 {
                return false;
            }
            let nf = self.gen_infos[gi as usize].fields.len();
            for i in 0..nf {
                let ft = self.gen_infos[gi as usize].fields.at(i).ty;
                if !self.tc_thread_marker(ft, sync, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        return self.tc_agg_members_marker(om, od, &gp[0], &ga[0], gn, false, sync, depth);
    }
    fn tc_has_storage(self: &mut Self, ty: TypeId, depth: i32, interior: bool) bool {
        if ty == TYPE_NONE || depth > 8 {
            return false;
        }
        let y = *self.type_at(ty);
        if !interior {
            if y.kind == TypeKind::TYPE_BUILTIN {
                return y.builtin() == BuiltinType::BT_BOOL;
            }
            if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_GENERIC {
                return true;
            }
            if y.kind == TypeKind::TYPE_ENUM {
                return !self.mod_ast_ref(y.module).ext_agg(y.as_data.decl).is_extern;
            }
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.tc_has_storage(y.as_data.arr.elem, depth + 1, interior);
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_INSTANCE || !self.aggregate_of(
            ty,
            &mut om,
            &mut od,
            &mut gp,
            &mut ga,
            &mut gn,
        ) {
            return false;
        }
        if interior && om == self.ph_unsafecell.mid && od == self.ph_unsafecell.node {
            return true;
        }
        let dn = self.mod_ast_ref(om).at_const(od);
        if !interior && dn.kind == NodeKind::NODE_ENUM {
            return true;
        }
        if dn.kind != NodeKind::NODE_STRUCT || !interior && self.mod_ast_ref(om).ext_agg(od).is_union {
            return false;
        }
        if !interior {
            let (cs, ce) = self.mod_ast_ref(om).contracts_of(od);
            if cs != ce || self.tc_is_view_decl(om, od) {
                return true;
            }
        }
        let ms = self.mod_ast_ref(om).ext(od).aggregate.members;
        for j in 0..ms.len {
            let fid = self.mod_ast_ref(om).list(ms)[j as usize];
            if self.mod_ast_ref(om).at_const(fid).kind == NodeKind::NODE_FIELD && self.tc_has_storage(
                self.subst_type(self.decl_type_in(om, fid), &gp[0], &ga[0], gn),
                depth + 1,
                interior,
            ) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn tc_has_invalid(self: &mut Self, ty: TypeId, depth: i32) bool {
        return self.tc_has_storage(ty, depth, false);
    }

    pub(module) fn tc_has_interior(self: &mut Self, ty: TypeId, depth: i32) bool {
        return self.tc_has_storage(ty, depth, true);
    }

    pub(module) const fn marker_iface(self: &mut Self, sync: bool) DefId {
        let h = pick(sync, self.ph_sync, self.ph_send);
        return DefId { module: h.mid, node: h.node };
    }
    fn tc_member_marker(
        self: &mut Self,
        om: ModuleId,
        tnode: NodeId,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        sync: bool,
        depth: i32,
    ) bool {
        let mut ft = self.lower_type_in(om, tnode);
        let mut conc = true;
        for k in 0..gn {
            if !self.ast_ref().type_concrete(unsafe ga[k as usize]) {
                conc = false;
            }
        }
        if gn > 0 && conc {
            ft = self.subst_type(ft, gp, ga, gn);
        }
        let ci = self.marker_iface(sync);
        if ci.node == NODE_NONE {
            return true;
        }
        return self.type_satisfies(ft, ci, depth + 1);
    }
    pub(module) fn tc_lint_missing_free(self: &mut Self, id: NodeId) {
        let cm9 = self.cur_module();
        let sty = self.ast_mut().intern_type(Ty { kind: TYPE_STRUCT, module: cm9, as_data: TyAs { decl: id } });
        if self.tc_type_is_free(sty) {
            return;
        }
        let agg = self.ast_ref().ext_agg(id);
        let sname = self.ast_ref().at_const(agg.name).as_data.name.text;
        let nm = diag::span_str(self.source, sname.start, sname.end);
        let ms = agg.members;
        let mut fields = String::new();
        for i in 0..ms.len {
            let fid = self.ast_ref().list(ms)[i as usize];
            let fnd = *self.ast_ref().at_const(fid);
            if fnd.kind != NodeKind::NODE_FIELD {
                continue;
            }
            let ft = self.resolve_type(fnd.as_data.field.ty);
            if ft == TYPE_NONE {
                continue;
            }
            let fk = self.type_at(ft).kind;
            if fk == TypeKind::TYPE_POINTER || fk == TypeKind::TYPE_REFERENCE || fk == TypeKind::TYPE_GENERIC {
                continue;
            }
            if !self.tc_type_is_free(ft) {
                continue;
            }
            let fsp = self.ast_ref().at_const(fnd.as_data.field.name).as_data.name.text;
            if fields.len() != 0 {
                fields.push_str("', '");
            }
            fields.push_str(diag::span_str(self.source, fsp.start, fsp.end));
        }
        if fields.len() == 0 {
            return;
        }
        self.errors.emit_span(
            dc::UNION_HAS_OWNING_FIELDS_BUT_NO,
            sname,
            format(
                "union '{}' has owning fields ('{}') but no 'free': unions never free implicitly",
                nm,
                fields.as_str(),
            ),
        );
        self.errors.note(format("implement Free for '{}' and free the ACTIVE member there", nm));
    }
    fn tc_member_owns(self: &mut Self, om: ModuleId, member: NodeId, gp: *const DefId, ga: *const TypeId, gn: i32) bool {
        let ft = self.tc_member_type(self.node_type_in(om, member), gp, ga, gn);
        if ft == TYPE_NONE {
            return false;
        }
        let fk = self.type_at(ft).kind;
        if fk == TypeKind::TYPE_POINTER || fk == TypeKind::TYPE_REFERENCE {
            return false;
        }
        return self.tc_type_is_free(ft);
    }
    pub(module) fn tc_member_type(self: &mut Self, ft: TypeId, gp: *const DefId, ga: *const TypeId, gn: i32) TypeId {
        if ft == TYPE_NONE || gn <= 0 {
            return ft;
        }
        return self.subst_type(ft, gp, ga, gn);
    }
    pub(package) fn tc_holds_box(self: &mut Self, ty: TypeId, param: bool, depth: u32) bool {
        if ty == TYPE_NONE || depth > 64 {
            return false;
        }
        let t = self.strip(ty);
        let y = *self.type_at(t);
        if y.kind == TypeKind::TYPE_GENERIC || y.kind == TypeKind::TYPE_ASSOC {
            return param;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.tc_holds_box(y.as_data.arr.elem, param, depth + 1);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_ref().instance(y.as_data.inst);
            if it.module == self.ph_box.mid && it.decl == self.ph_box.node {
                return true;
            }
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(t, &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            return false;
        }
        let k = self.mod_ast_ref(om).at_const(od).kind;
        if k != NodeKind::NODE_STRUCT && k != NodeKind::NODE_ENUM || k == NodeKind::NODE_STRUCT && self.mod_ast_ref(om).ext_agg(
            od,
        ).is_union {
            return false;
        }
        let is_tuple = self.mod_ast_ref(om).ext_agg(od).is_tuple;
        let ms = self.mod_ast_ref(om).ext(od).aggregate.members;
        for i in 0..ms.len {
            let mid = self.mod_ast_ref(om).list(ms)[i as usize];
            let mk = self.mod_ast_ref(om).at_const(mid).kind;
            if k == NodeKind::NODE_STRUCT && (mk == NodeKind::NODE_FIELD || is_tuple) {
                if self.tc_member_holds_box(om, mid, &gp[0], &ga[0], gn, param, depth) {
                    return true;
                }
            } else if k == NodeKind::NODE_ENUM && mk == NodeKind::NODE_VARIANT {
                let pl = self.mod_ast_ref(om).at_const(mid).as_data.variant.payload;
                for j in 0..pl.len {
                    if self.tc_member_holds_box(
                        om,
                        self.mod_ast_ref(om).list(pl)[j as usize],
                        &gp[0],
                        &ga[0],
                        gn,
                        param,
                        depth,
                    ) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    fn tc_member_holds_box(
        self: &mut Self,
        om: ModuleId,
        member: NodeId,
        gp: *const DefId,
        ga: *const TypeId,
        gn: i32,
        param: bool,
        depth: u32,
    ) bool {
        let ft = self.tc_member_type(self.node_type_in(om, member), gp, ga, gn);
        if ft == TYPE_NONE {
            return false;
        }
        let fk = self.type_at(ft).kind;
        return fk != TypeKind::TYPE_POINTER && fk != TypeKind::TYPE_REFERENCE && self.tc_holds_box(ft, param, depth + 1);
    }

    fn tc_type_derives_free(self: &mut Self, om: ModuleId, od: NodeId, gp: *const DefId, ga: *const TypeId, gn: i32) bool {
        let dn = *self.mod_ast_ref(om).at_const(od);
        let is_enum = dn.kind == NodeKind::NODE_ENUM;
        if dn.kind != NodeKind::NODE_STRUCT && !is_enum {
            return false;
        }
        if !is_enum && self.mod_ast_ref(om).ext_agg(od).is_union {
            return false;
        }
        let key = om as u64 << 32 | od as u64;
        if gn == 0 {
            switch self.free_derive_memo.get(&key) {
                Some(v) => {
                    return *v == 2u64;
                },
                _ => {},
            }
        }
        let mut owns = false;
        let is_tuple = self.mod_ast_ref(om).ext_agg(od).is_tuple;
        let ms = self.mod_ast_ref(om).ext(od).aggregate.members;
        for i in 0..ms.len {
            let mid = self.mod_ast_ref(om).list(ms)[i as usize];
            let mn = *self.mod_ast_ref(om).at_const(mid);
            if !is_enum && (mn.kind == NodeKind::NODE_FIELD || is_tuple) {
                if self.tc_member_owns(om, mid, gp, ga, gn) {
                    owns = true;
                }
            } else if is_enum && mn.kind == NodeKind::NODE_VARIANT {
                let pl = mn.as_data.variant.payload;
                for k in 0..pl.len {
                    let pid = self.mod_ast_ref(om).list(pl)[k as usize];
                    if self.tc_member_owns(om, pid, gp, ga, gn) {
                        owns = true;
                    }
                }
            }
        }
        if gn == 0 && self.derive_low >= self.derive_busy.len() as i64 - 1 {
            self.free_derive_memo.insert(
                key,
                if owns {
                    2u64
                } else {
                    1u64
                },
            );
        }
        return owns;
    }
    fn tc_struct_scan(self: &mut Self, ty: TypeId, depth: u32, zst: bool) TypeId {
        if ty == TYPE_NONE || depth > 8 {
            return pick(zst, 1u32, TYPE_NONE);
        }
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_ARRAY {
            if zst && !y.arr_sym() && y.as_data.arr.len == 0 {
                return TYPE_NONE;
            }
            return self.tc_struct_scan(y.as_data.arr.elem, depth + 1, zst);
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(ty, &mut om, &mut od, &mut gp, &mut ga, &mut gn) || self.mod_ast_ref(om).at_const(od).kind != NodeKind::NODE_STRUCT {
            return pick(zst, 1u32, TYPE_NONE);
        }
        if self.tc_is_gen_struct(om, od) {
            let gi = self.tc_gen_expand(ty, tok::Span::empty(), false);
            if gi < 0 {
                return pick(zst, 1u32, TYPE_NONE);
            }
            let nf = self.gen_infos[gi as usize].fields.len();
            for i in 0..nf {
                let ft = self.gen_infos[gi as usize].fields.at(i).ty;
                if !zst {
                    if ft == TYPE_NONE {
                        continue;
                    }
                    let fk = self.type_at(ft).kind;
                    if fk == TypeKind::TYPE_POINTER || fk == TypeKind::TYPE_REFERENCE {
                        continue;
                    }
                    if self.tc_is_stateful_allocator(ft) {
                        return ft;
                    }
                }
                let inner = self.tc_struct_scan(ft, depth + 1, zst);
                if inner != TYPE_NONE {
                    return inner;
                }
            }
            return TYPE_NONE;
        }
        let is_tuple = self.mod_ast_ref(om).ext_agg(od).is_tuple;
        let ms = self.mod_ast_ref(om).ext(od).aggregate.members;
        for i in 0..ms.len {
            let fid = self.mod_ast_ref(om).list(ms)[i as usize];
            if !is_tuple && self.mod_ast_ref(om).at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let ft0 = if is_tuple {
                self.lower_type_in(om, fid)
            } else {
                self.decl_type_in(om, fid)
            };
            let ft = self.subst_type(ft0, &gp[0], &ga[0], gn);
            if !zst {
                if ft == TYPE_NONE {
                    continue;
                }
                let fk = self.type_at(ft).kind;
                if fk == TypeKind::TYPE_POINTER || fk == TypeKind::TYPE_REFERENCE {
                    continue;
                }
                if self.tc_is_stateful_allocator(ft) {
                    return ft;
                }
            }
            let inner = self.tc_struct_scan(ft, depth + 1, zst);
            if inner != TYPE_NONE {
                return inner;
            }
        }
        return TYPE_NONE;
    }

    fn tc_type_is_zero_sized(self: &mut Self, ty: TypeId, depth: u32) bool {
        return self.tc_struct_scan(ty, depth, true) == TYPE_NONE;
    }

    pub(module) fn tc_const_alloc_state(self: &mut Self, ty: TypeId, depth: u32) TypeId {
        return self.tc_struct_scan(ty, depth, false);
    }

    fn tc_is_stateful_allocator(self: &mut Self, ty: TypeId) bool {
        if self.tc_type_is_zero_sized(ty, 0) {
            return false;
        }
        let h = self.ph_allocator;
        if h.node == NODE_NONE {
            return false;
        }
        return self.type_satisfies(ty, DefId { module: h.mid, node: h.node }, 0);
    }

    fn tc_param_has_free_bound(self: &Self, m: ModuleId, gp: NodeId) bool {
        let a = self.mod_ast_ref(m);
        let bs = a.ext(gp).generic_param.bounds;
        for i in 0..bs.len {
            let bd = a.resolution_def(a.list(bs)[i as usize]);
            if self.is_free_iface(bd) {
                return true;
            }
        }
        return false;
    }
    fn tc_iface_requires_copy(self: &mut Self, d: DefId) bool {
        if d.node == NODE_NONE || self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_INTERFACE {
            return false;
        }
        let mut clo = Array::<DefId, 16> {};
        let n = self.dyn_super_closure(d, &mut clo);
        for i in 0..n {
            if self.is_copy_iface(clo[i as usize]) {
                return true;
            }
        }
        return false;
    }

    fn tc_bounds_own(self: &mut Self, m: ModuleId, bs: NodeList, is_fn: &mut bool) bool {
        for i in 0..bs.len {
            let bid = self.mod_ast_ref(m).list(bs)[i as usize];
            if self.mod_ast_ref(m).at_const(bid).kind == NodeKind::NODE_FUNCTION_TYPE {
                *is_fn = true;
                return self.mod_ast_ref(m).at_const(bid).as_fn_type().is_move;
            }
            if self.tc_iface_requires_copy(self.mod_ast_ref(m).resolution_def(bid)) {
                return false;
            }
        }
        return true;
    }

    pub(package) fn tc_param_owns(self: &mut Self, m: ModuleId, gp: NodeId) bool {
        let k = self.mod_ast_ref(m).at_const(gp).kind;
        if k == NodeKind::NODE_INTERFACE {
            return !self.tc_iface_requires_copy(DefId { module: m, node: gp });
        }
        if k != NodeKind::NODE_GENERIC_PARAM {
            return true;
        }
        let mut is_fn = false;
        let r = self.tc_bounds_own(m, self.mod_ast_ref(m).ext(gp).generic_param.bounds, &mut is_fn);
        if is_fn || !r {
            return r;
        }
        let at = if m == self.cur_module() {
            self.icx.current_fn
        } else {
            NODE_NONE
        };
        for w in 0..self.mod_ast_ref(m).where_bounds.len() {
            let sc = self.mod_ast_ref(m).where_scope(w, gp, at);
            if sc >= WHERE_IN {
                self.derive_low = -1;
            }
            if sc == WHERE_OWN || sc == WHERE_IN {
                let pred = self.mod_ast_ref(m).at_const(self.mod_ast_ref(m).where_bounds.at(w).pred).as_data.where_predicate;
                let rw = self.tc_bounds_own(m, pred.bounds, &mut is_fn);
                if is_fn || !rw {
                    return rw;
                }
            }
        }
        return true;
    }

    /// Report whether values of `ty` own resources requiring `Free` drop glue.
    /// Uses a coinductive cycle stack (`derive_busy`/`derive_low`) and memoizes only verdicts that
    /// depended on no cycle assumption from a shallower stack frame.
    pub(package) fn tc_type_is_free(self: &mut Self, ty: TypeId) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let d = ty_dense(ty);
        let c = memo2_get(&self.type_free_memo, d);
        if c >= 0 {
            return c != 0;
        }
        let key = ty as u64;
        for b in 0..self.derive_busy.len() {
            if self.derive_busy[b] == key {
                if b as i64 < self.derive_low {
                    self.derive_low = b as i64;
                }
                return false;
            }
        }
        if self.derive_busy.len() >= FREE_WALK_MAX {
            self.derive_low = -1;
            return false;
        }
        let outer = self.derive_low;
        self.derive_busy.push(key);
        let at = self.derive_busy.len() as i64 - 1;
        self.derive_low = FREE_BUSY_NONE;
        let r = self.tc_type_is_free_impl(ty);
        let _ = self.derive_busy.pop();
        let exact = self.derive_low >= at;
        if exact || outer < self.derive_low {
            self.derive_low = outer;
        }
        if exact {
            memo2_set(&mut self.type_free_memo, d, r);
        }
        return r;
    }

    fn tc_type_is_free_impl(self: &mut Self, ty: TypeId) bool {
        let y0 = *self.type_at(ty);
        if y0.kind == TypeKind::TYPE_FUNCTION {
            return self.fn_owns(ty);
        }
        if y0.kind == TypeKind::TYPE_DYN {
            return y0.dyn_owns();
        }
        if y0.kind == TypeKind::TYPE_GENERIC {
            return self.tc_param_owns(y0.module, y0.as_data.decl);
        }
        if y0.kind == TypeKind::TYPE_ASSOC {
            return true;
        }
        if y0.kind == TypeKind::TYPE_ARRAY {
            return self.tc_type_is_free(y0.as_data.arr.elem);
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(self.strip(ty), &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            return false;
        }
        let fe = self.tc_free_extend(om, od);
        if fe.node == NODE_NONE {
            if self.tc_is_gen_struct(om, od) {
                let gi = self.tc_gen_expand(self.strip(ty), tok::Span::empty(), false);
                if gi < 0 {
                    return !self.tc_gen_tmpl_always_copy(om, od);
                }
                let nf = self.gen_infos[gi as usize].fields.len();
                for i in 0..nf {
                    let ft = self.gen_infos[gi as usize].fields.at(i).ty;
                    let tn = self.gen_infos[gi as usize].fields.at(i).tmpl_node;
                    let tm = self.gen_infos[gi as usize].fields.at(i).tmpl_mod;
                    if self.tc_attr(tm, tn, AttrKind::ATTR_OWNED) != null || self.tc_type_is_free(ft) {
                        return true;
                    }
                }
                return false;
            }
            return self.tc_type_derives_free(om, od, &gp[0], &ga[0], gn);
        }
        let fm = fe.module;
        let fx = fe.node;
        let gens = self.mod_ast_ref(fm).ext(fx).extend_def.generics;
        let mut k: u32 = 0;
        while k < gens.len && k as i32 < gn {
            let gid = self.mod_ast_ref(fm).list(gens)[k as usize];
            if self.tc_param_has_free_bound(fm, gid) && !self.tc_value_owns(ga[k as usize]) {
                return self.tc_type_derives_free(om, od, &gp[0], &ga[0], gn);
            }
            k = k + 1;
        }
        return true;
    }

    pub(module) fn tc_free_extend(self: &mut Self, om: ModuleId, od: NodeId) DefId {
        let key = om as u64 << 32 | od as u64;
        switch self.free_ext_memo.get(&key) {
            Some(v) => {
                if *v == 0u64 {
                    return DefId { module: 0, node: NODE_NONE };
                }
                return DefId { module: (*v >> 32) as ModuleId, node: (*v & 0xFFFFFFFFu64) as NodeId };
            },
            _ => {},
        }
        let mut c = self.ext_begin(om, od);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            if self.mod_ast_ref(e.module).ext(e.node).extend_def.interface_type != NODE_NONE && self.is_free_iface(
                self.mod_ast_ref(e.module).resolution_def(
                    self.mod_ast_ref(e.module).ext(e.node).extend_def.interface_type,
                ),
            ) {
                self.free_ext_memo.insert(key, e.module as u64 << 32 | e.node as u64);
                return e;
            }
        }
        self.free_ext_memo.insert(key, 0u64);
        return DefId { module: 0, node: NODE_NONE };
    }

    pub(module) fn tc_free_covers(self: &mut Self, target: TypeId, md: DefId) bool {
        let extnode = self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND);
        let mut tm: ModuleId = 0;
        let mut td = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if extnode == NODE_NONE || !self.aggregate_of(target, &mut tm, &mut td, &mut gp, &mut ga, &mut gn) {
            return true;
        }
        let gens = self.mod_ast_ref(md.module).ext(extnode).extend_def.generics;
        let mut k: u32 = 0;
        while k < gens.len && k as i32 < gn {
            let gid = self.mod_ast_ref(md.module).list(gens)[k as usize];
            if self.tc_param_has_free_bound(md.module, gid) && !self.tc_value_owns(ga[k as usize]) {
                return false;
            }
            k = k + 1;
        }
        return true;
    }

    pub(module) fn method_extend_bounds_hold(self: &mut Self, target: TypeId, md: DefId) bool {
        if target == TYPE_NONE || md.node == NODE_NONE {
            return true;
        }
        let extnode = self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND);
        if extnode == NODE_NONE {
            return true;
        }
        return self.ext_bounds_hold_for(target, DefId { module: md.module, node: extnode });
    }

    pub(package) fn ext_bounds_hold_for(self: &mut Self, target: TypeId, e: DefId) bool {
        let extnode = e.node;
        let gens = self.mod_ast_ref(e.module).ext(extnode).extend_def.generics;
        if gens.len == 0 {
            return true;
        }
        let mut ea = Tys8 {};
        if self.tc_ext_is_blanket(e.module, extnode) {
            return self.tc_ext_bind(e.module, extnode, self.strip(target), &mut ea) >= 0;
        }
        let mut tm: ModuleId = 0;
        let mut td = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(self.strip(target), &mut tm, &mut td, &mut gp, &mut ga, &mut gn) {
            return true;
        }
        let en = self.tc_ext_args(e.module, extnode, &ga, gn, &mut ea);
        return en < 0 || en == gens.len as i32 && self.ext_bounds_hold(e.module, extnode, &ea, en, 0);
    }
    pub(module) fn err_method_extend_bounds(self: &mut Self, at: tok::Span, target: TypeId, md: DefId) {
        let ty = self.type_str(self.strip(target));
        let mn = self.mod_ast_ref(md.module).at_const(self.mod_ast_ref(md.module).ext_name(md.node)).as_data.name.text;
        self.errors.emit_span(
            dc::CANNOT_CALL_UNSATISFIED_INTERFACE_BOUNDS,
            at,
            format(
                "cannot call '{}::{}': unsatisfied interface bounds",
                ty.as_str(),
                diag::span_str(self.mod_src(md.module), mn.start, mn.end),
            ),
        );
        self.errors.note(format("these bounds come from the extend block that defines the method"));
    }

    pub(module) fn mark_format_helpers(self: &mut Self) {
        if self.fmt_marked {
            return;
        }
        let sh = self.ph_string;
        if sh.node == NODE_NONE {
            return;
        }
        self.fmt_marked = true;
        self.mark(TYPE_NONE);
        let fh: []str = FORMAT_HELPERS;
        for k in 0..fh.len() {
            self.find_method_cstr(sh.mid, sh.node, fh[k]);
        }
    }

    pub(module) fn resolve_conversion(self: &mut Self, name: tok::Span, want: TypeId) DefId {
        let is_into = span_is(self.source, name, "into");
        let is_try = span_is(self.source, name, "try_into");
        if !is_into && !is_try || want == TYPE_NONE {
            return DefId { module: 0, node: NODE_NONE };
        }
        let mut m: ModuleId = 0;
        let mut decl = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(self.strip(want), &mut m, &mut decl, &mut gp, &mut ga, &mut gn) {
            return DefId { module: 0, node: NODE_NONE };
        }
        if is_try {
            if gn < 1 {
                return DefId { module: 0, node: NODE_NONE };
            }
            if !self.aggregate_of(self.strip(ga[0]), &mut m, &mut decl, &mut gp, &mut ga, &mut gn) {
                return DefId { module: 0, node: NODE_NONE };
            }
        }
        let lit = pick(is_try, "try_from", "from");
        return self.find_method_cstr(m, decl, lit);
    }

    pub(module) fn tc_conversion_target(self: &mut Self, mname: NodeId, md: DefId, want: TypeId) TypeId {
        if md.node == NODE_NONE || want == TYPE_NONE {
            return TYPE_NONE;
        }
        let nsp = self.name_span(mname);
        let is_into = span_is(self.source, nsp, "into");
        let is_try = span_is(self.source, nsp, "try_into");
        if !is_into && !is_try {
            return TYPE_NONE;
        }
        let mn = self.mod_ast_ref(md.module).at_const(md.node);
        if mn.kind != NodeKind::NODE_FUNCTION {
            return TYPE_NONE;
        }
        let fnm = self.mod_ast_ref(md.module).at_const(self.mod_ast_ref(md.module).ext_name(md.node)).as_data.name.text;
        let msrc = self.mod_src(md.module);
        let mut ok = span_is(msrc, fnm, "from");
        if is_try {
            ok = span_is(msrc, fnm, "try_from");
        }
        if !ok {
            return TYPE_NONE;
        }
        if !is_try {
            return self.strip(want);
        }
        let mut m: ModuleId = 0;
        let mut decl = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        let ok2 = self.aggregate_of(self.strip(want), &mut m, &mut decl, &mut gp, &mut ga, &mut gn);
        if !ok2 || gn < 1 {
            return TYPE_NONE;
        }
        return self.strip(ga[0]);
    }

    pub(module) fn tc_find_from_for(self: &mut Self, target: TypeId, src: TypeId) DefId {
        let ty = *self.type_at(self.strip(target));
        if ty.kind != TypeKind::TYPE_STRUCT && ty.kind != TypeKind::TYPE_ENUM {
            return DefId { module: 0, node: NODE_NONE };
        }
        let m = ty.module;
        let decl = ty.as_data.decl;
        let mut c = self.ext_begin(m, decl);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            let mm = e.module;
            if self.mod_ast_ref(mm).ext(e.node).extend_def.generics.len != 0 {
                continue;
            }
            let ms = self.mod_ast_ref(mm).ext(e.node).extend_def.items;
            for j in 0..ms.len {
                let mid = self.mod_ast_ref(mm).list(ms)[j as usize];
                let mn = self.mod_ast_ref(mm).at_const(mid);
                if mn.kind == NodeKind::NODE_FUNCTION && span_is(
                    self.mod_src(mm),
                    self.mod_ast_ref(mm).at_const(self.mod_ast_ref(mm).ext_name(mid)).as_data.name.text,
                    "from",
                ) {
                    let ps = self.mod_ast_ref(mm).ext(mid).function.params;
                    if ps.len == 1 && self.decl_type_in(mm, self.mod_ast_ref(mm).list(ps)[0]) == src {
                        self.tc_mark_method_used(DefId { module: mm, node: mid });
                        return DefId { module: mm, node: mid };
                    }
                }
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    pub(module) fn tc_dyn_conf(
        self: &mut Self,
        src: TypeId,
        tmod: ModuleId,
        tdecl: NodeId,
        iface: DefId,
        di: &TyInstance,
        dyn_ty: TypeId,
        sp: tok::Span,
        probe: bool,
        conf: &mut DefId,
    ) u8 {
        let mut ta = Tys8 {};
        let mut tn: i32 = 0;
        let sy = *self.type_at(src);
        if sy.kind == TypeKind::TYPE_INSTANCE {
            let inst = *self.ast_ref().instance(sy.as_data.inst);
            while tn < inst.n as i32 {
                ta[tn as usize] = inst.args[tn as usize];
                tn += 1;
            }
        }
        let mut other = DefId { module: 0, node: NODE_NONE };
        let mut c = self.ext_begin(tmod, tdecl);
        for _ in 0..self.ext_bound() {
            let e = self.ext_next(&mut c);
            if e.node == NODE_NONE {
                break;
            }
            let itn = self.mod_ast_ref(e.module).ext(e.node).extend_def.interface_type;
            if itn == NODE_NONE {
                continue;
            }
            let tr = self.mod_ast_ref(e.module).resolution_def(itn);
            if tr.module != iface.module || tr.node != iface.node {
                continue;
            }
            let mut ea = Tys8 {};
            let g = self.tc_ext_args_for(e.module, e.node, src, &ta, tn, &mut ea);
            if g < 0 {
                continue;
            }
            if !self.tc_conf_args_eq(e.module, e.node, iface, &mut ea, g, di) {
                if other.node == NODE_NONE {
                    other = e;
                }
                continue;
            }
            if !self.ext_bounds_hold(e.module, e.node, &ea, g, 1) {
                return DYN_CONF_NONE;
            }
            *conf = e;
            return DYN_CONF_OK;
        }
        if other.node == NODE_NONE || probe {
            return DYN_CONF_NONE;
        }
        let sn = self.type_str(src);
        let dn = self.type_str(dyn_ty);
        self.errors.emit_span(
            dc::CANNOT_ERASE_CONFORMS_INTERFACE_ONLY_OTHER,
            sp,
            format(
                "cannot erase '{}' to '{}': '{}' conforms to this interface only with other arguments",
                sn.as_str(),
                dn.as_str(),
                sn.as_str(),
            ),
        );
        let osp = self.mod_ast_ref(other.module).at_const(
            self.mod_ast_ref(other.module).ext(other.node).extend_def.interface_type,
        ).span;
        let site = diag::render_site(
            self.mod_src(other.module),
            &self.pkg().modules[other.module as usize].file,
            osp.start,
            osp.end - osp.start,
        );
        self.errors.note(format("a conformance with other arguments is declared here\n{}", site.as_str()));
        return DYN_CONF_REPORTED;
    }

    fn tc_conf_args_eq(self: &mut Self, m: ModuleId, ext: NodeId, iface: DefId, ea: &mut Tys8, g: i32, di: &TyInstance) bool {
        return self.tc_conf_args_match(m, ext, iface, ea, g, TYPE_NONE, di.args[0..di.n as usize]);
    }

    pub(module) fn tc_conf_args_match(
        self: &mut Self,
        m: ModuleId,
        ext: NodeId,
        iface: DefId,
        ea: &mut Tys8,
        g: i32,
        self_ty: TypeId,
        wa: []TypeId,
    ) bool {
        let itn = self.mod_ast_ref(m).ext(ext).extend_def.interface_type;
        if self.mod_ast_ref(m).at_const(itn).kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let mut ca = Tys8 {};
        let cn = self.tc_path_args(m, itn, iface, &mut ca) as i32;
        if cn != wa.len() as i32 {
            return false;
        }
        let gens = self.mod_ast_ref(m).ext(ext).extend_def.generics;
        let mut ps = Defs8 {};
        let mut pa = Tys8 {};
        let mut np: i32 = 0;
        let mut open = false;
        for pass in 0..2 {
            np = 0;
            for i in 0..g {
                if ea[i as usize] != TYPE_NONE {
                    ps[np as usize] = DefId { module: m, node: self.mod_ast_ref(m).list(gens)[i as usize] };
                    pa[np as usize] = ea[i as usize];
                    np += 1;
                } else {
                    open = true;
                }
            }
            if self_ty != TYPE_NONE && np < 8 {
                ps[np as usize] = iface;
                pa[np as usize] = self_ty;
                np += 1;
            }
            if pass == 1 || !open {
                break;
            }
            let mut pats = Tys8 {};
            for k in 0..cn {
                pats[k as usize] = self.subst_type(ca[k as usize], &ps[0], &pa[0], np);
            }
            self.tc_solve_open(m, ext, ea, g, pats.as_slice()[0..cn as usize], wa);
        }
        for k in 0..cn {
            let w = wa[k as usize];
            if w != TYPE_NONE && w != TYPE_ERROR && self.subst_type(ca[k as usize], &ps[0], &pa[0], np) != w {
                return false;
            }
        }
        return true;
    }

    pub(module) fn tc_ext_method(self: &Self, ext: DefId, name: str) DefId {
        if ext.node == NODE_NONE {
            return ext;
        }
        let a = self.mod_ast_ref(ext.module);
        let ms = a.ext(ext.node).extend_def.items;
        for j in 0..ms.len {
            let mid = a.list(ms)[j as usize];
            let mn = a.at_const(mid);
            if mn.kind == NodeKind::NODE_FUNCTION && span_is(
                self.mod_src(ext.module),
                a.at_const(a.ext_name(mid)).as_data.name.text,
                name,
            ) {
                return DefId { module: ext.module, node: mid };
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }
}

extend TypeChecker {
    fn bound_holds(
        self: &mut Self,
        fmod: ModuleId,
        bid: NodeId,
        ty: TypeId,
        gparams: *const DefId,
        gargs: *const TypeId,
        gn: i32,
        rsubp: *const DefId,
        rsuba: *const TypeId,
        nrsub: i32,
        site: tok::Span,
        item: NodeId,
    ) bool {
        if self.mod_ast_ref(fmod).at_const(bid).kind == NodeKind::NODE_FUNCTION_TYPE {
            let bt = self.lower_type_in(fmod, bid);
            if ty == TYPE_NONE || ty == TYPE_ERROR {
                return true;
            }
            let y = *self.type_at(ty);
            if y.kind != TypeKind::TYPE_FUNCTION {
                return y.kind == TypeKind::TYPE_GENERIC;
            }
            let lc = self.lt_call;
            if site.end > site.start {
                self.lt_call = LtCall {
                    span: site,
                    m: fmod,
                    item: item,
                    ptn: bid,
                    sig: TYPE_NONE,
                    slot: TYPE_NONE,
                    off: 0,
                };
            }
            let ok = self.fn_compatible_subst(bt, ty, gparams, gargs, gn, rsubp, rsuba, nrsub);
            self.lt_call = lc;
            return ok;
        }
        let bi = self.mod_ast_ref(fmod).resolution_def(bid);
        if bi.node == NODE_NONE {
            return true;
        }
        self.bind_miss.clear();
        let mut wa = Tys8 {};
        let wn = self.tc_bound_want(fmod, bid, bi, ty, gparams, gargs, gn, rsubp, rsuba, nrsub, &mut wa);
        if !self.type_satisfies_in(ty, bi, wa.as_slice()[0..wn as usize], 0) {
            return false;
        }
        let bn = *self.mod_ast_ref(fmod).at_const(bid);
        if bn.kind != NodeKind::NODE_TYPE_PATH || ty == TYPE_NONE || ty == TYPE_ERROR {
            return true;
        }
        let bs = self.mod_ast_ref(fmod).type_bindings(bid);
        for j in 0..bs.len {
            let al = self.mod_ast_ref(fmod).at_const(self.mod_ast_ref(fmod).list(bs)[j as usize]).as_data.type_alias;
            let nt = self.mod_ast_ref(fmod).at_const(al.name).as_data.name.text;
            let ad = self.tc_find_assoc_decl(bi, self.mod_src(fmod).slice(nt.start as usize, nt.end as usize), 0);
            if ad.node == NODE_NONE {
                continue;
            }
            let di = DefId { module: ad.module, node: self.enclosing(ad.module, ad.node, NodeKind::NODE_INTERFACE) };
            let mut ga = Tys8 {};
            let gnum = self.tc_super_args(bi, wa.as_slice()[0..wn as usize], ty, di, &mut ga, 0);
            if gnum < 0 || gnum > 7 {
                continue;
            }
            let mut args = Tys8 {};
            args[0] = ty;
            for k in 0..gnum {
                args[(k + 1) as usize] = ga[k as usize];
            }
            let have = self.tc_assoc_make(ad.module, ad.node, args.as_slice()[0..(gnum + 1) as usize]);
            let want = self.subst_type(
                self.subst_type(self.lower_type_in(fmod, al.ty), gparams, gargs, gn),
                rsubp,
                rsuba,
                nrsub,
            );
            if have != want && have != TYPE_ERROR && want != TYPE_ERROR {
                let hb = self.type_str(have);
                self.bind_miss = format(
                    "its '{}' is '{}'",
                    self.mod_src(fmod).slice(nt.start as usize, nt.end as usize),
                    hb.as_str(),
                );
                return false;
            }
        }
        return true;
    }

    pub(module) fn tc_bound_want(
        self: &mut Self,
        fmod: ModuleId,
        bid: NodeId,
        bi: DefId,
        ty: TypeId,
        gparams: *const DefId,
        gargs: *const TypeId,
        gn: i32,
        rsubp: *const DefId,
        rsuba: *const TypeId,
        nrsub: i32,
        wa: &mut Tys8,
    ) i32 {
        let wn = self.tc_bound_args(fmod, bid, bi, ty, wa);
        for k in 0..wn {
            wa[k as usize] = self.subst_type(self.subst_type(wa[k as usize], gparams, gargs, gn), rsubp, rsuba, nrsub);
        }
        return wn;
    }

    pub(module) fn check_generic_bounds(
        self: &mut Self,
        id: NodeId,
        fmod: ModuleId,
        fdecl: NodeId,
        gens: NodeList,
        gparams: *const DefId,
        gargs: *const TypeId,
        gn: i32,
        rsubp: *const DefId,
        rsuba: *const TypeId,
        nrsub: i32,
    ) {
        let sp = self.ast_ref().at_const(id).span;
        for i in 0..gn {
            if self.has_reg {
                let g = unsafe gargs[i as usize];
                self.tc_no_reg(id, pick(self.tc_reg_type(g), g, self.tc_held_reg(g, 0)));
            }
            let gid = self.mod_ast_ref(fmod).list(gens)[i as usize];
            let pb = self.mod_ast_ref(fmod).ext(gid).generic_param.bounds;
            self.tc_plain_fn_borrows(fmod, pb, unsafe gargs[i as usize]);
            for b in 0..pb.len {
                let bid = self.mod_ast_ref(fmod).list(pb)[b as usize];
                let garg = unsafe gargs[i as usize];
                if !self.bound_holds(fmod, bid, garg, gparams, gargs, gn, rsubp, rsuba, nrsub, sp, fdecl) {
                    let tn = self.type_str(garg);
                    let bsp = self.mod_ast_ref(fmod).at_const(bid).span;
                    if self.bind_miss.len() != 0 {
                        self.err_bind_miss(
                            sp,
                            garg,
                            format("bound '{}'", diag::span_str(self.mod_src(fmod), bsp.start, bsp.end)),
                        );
                        continue;
                    }
                    let mut om: ModuleId = 0;
                    let mut osp = tok::Span::empty();
                    if self.tc_other_args_at(garg, self.mod_ast_ref(fmod).resolution_def(bid), &mut om, &mut osp) {
                        self.err_bound_other_args(
                            sp,
                            garg,
                            format("bound '{}'", diag::span_str(self.mod_src(fmod), bsp.start, bsp.end)),
                            om,
                            osp,
                        );
                        continue;
                    }
                    let bs = if self.mod_ast_ref(fmod).at_const(bid).kind == NodeKind::NODE_FUNCTION_TYPE {
                        let bt = self.lower_type_in(fmod, bid);
                        let st = self.subst_type(self.subst_type(bt, rsubp, rsuba, nrsub), gparams, gargs, gn);
                        self.type_str(self.tc_erase_lts(st, 0))
                    } else {
                        String::from_str(diag::span_str(self.mod_src(fmod), bsp.start, bsp.end))
                    };
                    if bs.as_str() == "Sync" {
                        self.emit_parfor_disjoint_fails(sp);
                    }
                    self.errors.emit_span(
                        dc::TYPE_DOES_NOT_SATISFY_BOUND,
                        sp,
                        format("type '{}' does not satisfy bound '{}'", tn.as_str(), bs.as_str()),
                    );
                    let bi = self.mod_ast_ref(fmod).resolution_def(bid);
                    self.tc_note_blanket_conf(bi);
                    let gy2 = *self.type_at(garg);
                    if bi.node != NODE_NONE && gy2.kind == TypeKind::TYPE_FIELD_PROJECTION && self.ast_ref().type_concrete(
                        gy2.as_data.proj.owner,
                    ) {
                        let _ = self.proj_fields_satisfy(
                            gy2.as_data.proj.owner,
                            bi,
                            0,
                            true,
                            self.tc_cur_guard(garg),
                            self.tc_proj_mode(garg),
                        );
                    }
                }
            }
        }
        let mut fpar = Defs8 {};
        if fmod == self.cur_module() && self.frame_params(fmod, fdecl, &mut fpar) == 0 {
            let nobs = self.ast_ref().proj_obs.len();
            self.ast_mut().ob_seen.insert(id, nobs as u32);
            let mut oi: usize = 0;
            while oi < nobs {
                let ob = *self.ast_ref().proj_obs.at(oi);
                oi = oi + 1;
                if ob.fnd != fdecl {
                    continue;
                }
                let mut up = ProjOb {};
                if self.tc_ob_bind(ob, self.ast, gparams, gargs, gn, id, &mut up) {
                    up.fnd = self.icx.current_fn;
                    self.tc_add_proj_ob(up);
                }
            }
        }
        let wc = self.mod_ast_ref(fmod).ext(fdecl).function.where_clause;
        for w in 0..wc.len {
            let wp = self.mod_ast_ref(fmod).at_const(self.mod_ast_ref(fmod).list(wc)[w as usize]).as_data.where_predicate;
            let wt = self.subst_type(self.lower_type_in(fmod, wp.ty), gparams, gargs, gn);
            self.tc_plain_fn_borrows(fmod, wp.bounds, wt);
            for b in 0..wp.bounds.len {
                let wbid = self.mod_ast_ref(fmod).list(wp.bounds)[b as usize];
                if !self.bound_holds(fmod, wbid, wt, gparams, gargs, gn, rsubp, rsuba, nrsub, sp, fdecl) {
                    if self.bind_miss.len() != 0 {
                        let wsp = self.mod_ast_ref(fmod).at_const(wbid).span;
                        self.err_bind_miss(
                            sp,
                            wt,
                            format("where-clause bound '{}'", diag::span_str(self.mod_src(fmod), wsp.start, wsp.end)),
                        );
                        continue;
                    }
                    let mut om: ModuleId = 0;
                    let mut osp = tok::Span::empty();
                    if self.tc_other_args_at(wt, self.mod_ast_ref(fmod).resolution_def(wbid), &mut om, &mut osp) {
                        let wsp = self.mod_ast_ref(fmod).at_const(wbid).span;
                        self.err_bound_other_args(
                            sp,
                            wt,
                            format("where-clause bound '{}'", diag::span_str(self.mod_src(fmod), wsp.start, wsp.end)),
                            om,
                            osp,
                        );
                        continue;
                    }
                    let tn = self.type_str(wt);
                    self.errors.emit_span(
                        dc::TYPE_DOES_NOT_SATISFY_WHERE_CLAUSE,
                        sp,
                        format("type '{}' does not satisfy a where-clause bound", tn.as_str()),
                    );
                }
            }
        }
    }
}

extend TypeChecker {
    pub(package) fn tc_carries_borrow(self: &mut Self, ty: TypeId) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let key = self.cur_module() as u64 << 32 | ty as u64;
        switch self.carries_memo.get(&key) {
            Some(v) => {
                return *v != 0;
            },
            None => {},
        }
        let mut pure = true;
        let r = self.tc_carries_borrow_rec(ty, 0, &mut pure);
        if pure {
            self.carries_memo.insert(key, r as u8);
        }
        return r;
    }

    fn tc_carries_borrow_rec(self: &mut Self, ty: TypeId, depth: i32, pure: &mut bool) bool {
        if ty == TYPE_NONE || depth > 4 {
            return false;
        }
        let slot = ty_dense(ty) * 5 + depth as usize;
        let c = memo2_get(&self.carries_borrow_memo, slot);
        if c >= 0 {
            return c != 0;
        }
        let mut p2 = true;
        let r = self.tc_carries_borrow_impl(ty, depth, &mut p2);
        if p2 {
            memo2_set(&mut self.carries_borrow_memo, slot, r);
        } else {
            *pure = false;
        }
        return r;
    }

    fn tc_carries_borrow_impl(self: &mut Self, ty: TypeId, depth: i32, pure: &mut bool) bool {
        if self.type_at(ty).kind == TypeKind::TYPE_REFERENCE {
            return true;
        }
        if self.type_at(ty).kind == TypeKind::TYPE_FUNCTION {
            *pure = false;
            let fmod = self.type_at(ty).module;
            if fmod != self.cur_module() {
                return false;
            }
            let fdecl = self.type_at(ty).as_data.decl;
            if fdecl == NODE_NONE || self.ast_ref().at_const(fdecl).kind != NodeKind::NODE_CLOSURE {
                return false;
            }
            let cl = self.ast_ref().ext_closure(fdecl);
            if (cl.mut_caps | cl.ref_caps) != 0 {
                return true;
            }
            for ci in 0..cl.captures.len {
                let cid = self.ast_ref().list(cl.captures)[ci as usize];
                let cty = self.ast_ref().type_of(cid);
                if self.tc_carries_borrow_rec(cty, depth + 1, pure) {
                    return true;
                }
            }
            let cls = &self.ast_ref().closure_lts;
            for k in 0..cls.len() {
                if (cls[k] >> 32) as NodeId == fdecl {
                    return true;
                }
            }
            return false;
        }
        if self.type_at(ty).kind == TypeKind::TYPE_POINTER {
            return false;
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(self.strip(ty), &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            return false;
        }
        for gi in 0..gn {
            if self.tc_carries_borrow_rec(ga[gi as usize], depth + 1, pure) {
                return true;
            }
        }
        if self.mod_ast_ref(om).lifetimes_of(od).len != 0 {
            return true;
        }
        let is_tuple = self.mod_ast_ref(om).ext_agg(od).is_tuple;
        let members = self.mod_ast_ref(om).ext(od).aggregate.members;
        for i in 0..members.len {
            let mid = self.mod_ast_ref(om).list(members)[i as usize];
            let fnode = self.mod_ast_ref(om).member_type_node(mid, is_tuple);
            if fnode == NODE_NONE {
                continue;
            }
            if self.mod_ast_ref(om).at_const(fnode).kind == NodeKind::NODE_REFERENCE_TYPE {
                return true;
            }
            if self.tc_carries_borrow_rec(self.node_type_in(om, fnode), depth + 1, pure) {
                return true;
            }
        }
        return false;
    }

    pub(package) fn tc_bounds_have_static(self: &Self, fmod: ModuleId, bnds: NodeList) bool {
        let fa = self.mod_ast_ref(fmod);
        for b in 0..bnds.len {
            let bn = fa.at_const(fa.list(bnds)[b as usize]);
            if bn.kind == NodeKind::NODE_LIFETIME && span_is(self.mod_src(fmod), bn.as_data.name.text, "'static") {
                return true;
            }
        }
        return false;
    }

    pub(package) fn tc_may_borrow(self: &mut Self, ty: TypeId, depth: i32) bool {
        if ty == TYPE_NONE || depth > 8 {
            return false;
        }
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_GENERIC {
            return !self.tc_param_static(y.module, y.as_data.decl);
        }
        if y.kind == TypeKind::TYPE_ASSOC {
            let it = *self.ast_ref().instance(y.as_data.inst);
            for i in 0..it.n {
                if self.tc_may_borrow(it.args[i as usize], depth + 1) {
                    return true;
                }
            }
            return false;
        }
        if self.tc_carries_borrow(ty) {
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.tc_may_borrow(y.as_data.arr.elem, depth + 1);
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if y.kind == TypeKind::TYPE_INSTANCE && self.aggregate_of(ty, &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            for i in 0..gn {
                if self.tc_may_borrow(ga[i as usize], depth + 1) {
                    return true;
                }
            }
        }
        return false;
    }

    fn tc_param_static(self: &Self, m: ModuleId, gp: NodeId) bool {
        let pa = self.mod_ast_ref(m);
        if pa.at_const(gp).kind != NodeKind::NODE_GENERIC_PARAM {
            return false;
        }
        if self.tc_bounds_have_static(m, pa.ext(gp).generic_param.bounds) {
            return true;
        }
        let f = self.icx.current_fn;
        if f == NODE_NONE || m != self.cur_module() || pa.at_const(f).kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let wc = pa.ext(f).function.where_clause;
        for w in 0..wc.len {
            let wp = pa.at_const(pa.list(wc)[w as usize]).as_data.where_predicate;
            if pa.resolution(wp.ty) == gp && self.tc_bounds_have_static(m, wp.bounds) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn tc_inst_bounds(self: &mut Self, node: NodeId, ty: TypeId) {
        let y = *self.type_at(ty);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return;
        }
        let it = *self.ast_ref().instance(y.as_data.inst);
        let dn = self.mod_ast_ref(it.module).at_const(it.decl);
        if dn.kind != NodeKind::NODE_STRUCT && dn.kind != NodeKind::NODE_ENUM {
            return;
        }
        let gens = self.mod_ast_ref(it.module).ext(it.decl).aggregate.generics;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        for i in 0..gens.len {
            if gn >= 8 || gn >= it.n as i32 {
                break;
            }
            gp[gn as usize] = DefId { module: it.module, node: self.mod_ast_ref(it.module).list(gens)[i as usize] };
            ga[gn as usize] = it.args[gn as usize];
            gn += 1;
        }
        let sp = self.ast_ref().at_const(node).span;
        for g in 0..gn {
            let pb = self.mod_ast_ref(it.module).ext(gp[g as usize].node).generic_param.bounds;
            if self.tc_bounds_have_static(it.module, pb) && self.tc_may_borrow(ga[g as usize], 0) {
                let tn = self.type_str(ga[g as usize]);
                self.errors.emit_span(
                    dc::TYPE_DOES_NOT_SATISFY_BOUND_STATIC,
                    sp,
                    format("type '{}' does not satisfy bound ''static'", tn.as_str()),
                );
                self.errors.note(format("the parameter is declared `: 'static`, so its argument cannot hold a borrow"));
                if !self.tc_carries_borrow(ga[g as usize]) {
                    self.errors.note(
                        format(
                            "its type names a type parameter that may hold a borrow: bound that parameter by `'static`",
                        ),
                    );
                }
            }
            for b in 0..pb.len {
                let bid = self.mod_ast_ref(it.module).list(pb)[b as usize];
                let bi = self.mod_ast_ref(it.module).resolution_def(bid);
                let arg = ga[g as usize];
                if bi.node == NODE_NONE || self.mod_ast_ref(it.module).at_const(bid).kind == NodeKind::NODE_FUNCTION_TYPE || self.bound_holds(
                    it.module,
                    bid,
                    arg,
                    &gp[0],
                    &ga[0],
                    gn,
                    null,
                    null,
                    0,
                    tok::Span::empty(),
                    NODE_NONE,
                ) {
                    continue;
                }
                let bsp = self.mod_ast_ref(it.module).at_const(bid).span;
                let bs = diag::span_str(self.mod_src(it.module), bsp.start, bsp.end);
                if self.bind_miss.len() != 0 {
                    self.err_bind_miss(sp, arg, format("bound '{}'", bs));
                    continue;
                }
                let mut om: ModuleId = 0;
                let mut osp = tok::Span::empty();
                if self.tc_other_args_at(arg, bi, &mut om, &mut osp) {
                    self.err_bound_other_args(sp, arg, format("bound '{}'", bs), om, osp);
                    continue;
                }
                let tn = self.type_str(arg);
                self.errors.emit_span(
                    dc::TYPE_DOES_NOT_SATISFY_BOUND,
                    sp,
                    format("type '{}' does not satisfy bound '{}'", tn.as_str(), bs),
                );
                self.tc_note_blanket_conf(bi);
            }
        }
    }

    fn emit_parfor_disjoint_fails(self: &mut Self, sp: tok::Span) {
        let n = self.ast_ref().parfor_disjoint_fails.len();
        if n == 0 {
            return;
        }
        for i in 0..n {
            let f = *self.ast_ref().parfor_disjoint_fails.at(i);
            if f.kw_start != sp.start || f.kw_end != sp.end {
                continue;
            }
            let site = tok::Span::new(f.site_start, f.site_end);
            let msg = if f.name_end > f.name_start {
                let name = diag::span_str(self.mod_src(self.cur_module()), f.name_start, f.name_end);
                format("cannot prove writes to '{}' in 'parallel for' are disjoint across iterations", name)
            } else {
                String::from_str("cannot prove writes in 'parallel for' are disjoint across iterations")
            };
            self.errors.emit_span(dc::PARFOR_WRITE_NOT_DISJOINT, site, msg);
            let why = if f.reason == PF_FAIL_CONST {
                "index does not depend on the parallel loop variable, so multiple iterations write the same element"
            } else if f.reason == PF_FAIL_OVERLAP {
                "access offsets overlap across adjacent iterations of the parallel loop"
            } else if f.reason == PF_FAIL_TILE {
                "inner tile span exceeds the outer iteration stride"
            } else if f.reason == PF_FAIL_NONLINEAR {
                "index is not a provably injective expression of the parallel loop variable"
            } else {
                "buffer is accessed outside a single provably disjoint index pattern"
            };
            self.errors.note(String::from_str(why));
            self.errors.note(
                String::from_str(
                    "index by the parallel loop variable (e.g. 'buf[i]', affine/tiled, 'Distinct<usize>', or 'DisjointRanges<usize>'), or synchronize shared writes with an Atomic or Mutex",
                ),
            );
        }
    }

    fn tc_other_args_at(self: &mut Self, ty: TypeId, iface: DefId, m: &mut ModuleId, sp: &mut tok::Span) bool {
        if iface.node == NODE_NONE || ty == TYPE_NONE || !self.type_satisfies(ty, iface, 0) {
            return false;
        }
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_GENERIC {
            if self.mod_ast_ref(y.module).at_const(y.as_data.decl).kind != NodeKind::NODE_GENERIC_PARAM {
                return false;
            }
            let at = if y.module == self.cur_module() {
                self.icx.current_fn
            } else {
                NODE_NONE
            };
            let mut lists = Vector::<NodeList>::new();
            lists.push(self.mod_ast_ref(y.module).ext(y.as_data.decl).generic_param.bounds);
            for w in 0..self.mod_ast_ref(y.module).where_bounds.len() {
                let sc = self.mod_ast_ref(y.module).where_scope(w, y.as_data.decl, at);
                if sc == WHERE_OWN || sc == WHERE_IN {
                    lists.push(
                        self.mod_ast_ref(y.module).at_const(self.mod_ast_ref(y.module).where_bounds.at(w).pred).as_data.where_predicate.bounds,
                    );
                }
            }
            for l in 0..lists.len() {
                for i in 0..lists[l].len {
                    let bid = self.mod_ast_ref(y.module).list(lists[l])[i as usize];
                    let bd = self.mod_ast_ref(y.module).resolution_def(bid);
                    let mut ga = Tys8 {};
                    if bd.node != NODE_NONE && self.tc_super_args(bd, EMPTY_TYS.as_slice()[0..0], ty, iface, &mut ga, 0) >= 0 {
                        *m = y.module;
                        *sp = self.mod_ast_ref(y.module).at_const(bid).span;
                        return true;
                    }
                }
            }
            return false;
        }
        let mut tmod: ModuleId = 0;
        let mut tdecl = NODE_NONE;
        if !self.aggregate_decl(ty, &mut tmod, &mut tdecl) {
            if y.kind != TypeKind::TYPE_BUILTIN || self.pkg().builtin_decl(y.builtin()) == NODE_NONE {
                return false;
            }
            tmod = self.pkg().core_module;
            tdecl = self.pkg().builtin_decl(y.builtin());
        }
        let mut em: ModuleId = 0;
        let ext = self.find_extend_as(tmod, tdecl, iface, &mut em);
        if ext == NODE_NONE {
            return false;
        }
        *m = em;
        *sp = self.mod_ast_ref(em).at_const(self.mod_ast_ref(em).ext(ext).extend_def.interface_type).span;
        return true;
    }

    @cold
    fn err_bind_miss(self: &mut Self, at: tok::Span, ty: TypeId, what: String) {
        let tn = self.type_str(ty);
        self.errors.emit_span(
            dc::TYPE_DOES_NOT_SATISFY,
            at,
            format("type '{}' does not satisfy {}: {}", tn.as_str(), what.as_str(), self.bind_miss.as_str()),
        );
        self.bind_miss.clear();
    }

    fn err_bound_other_args(self: &mut Self, at: tok::Span, ty: TypeId, what: String, m: ModuleId, sp: tok::Span) {
        let tn = self.type_str(ty);
        self.errors.emit_span(
            dc::TYPE_DOES_NOT_SATISFY_CONFORMS_INTERFACE,
            at,
            format(
                "type '{}' does not satisfy {}: '{}' conforms to this interface only with other arguments",
                tn.as_str(),
                what.as_str(),
                tn.as_str(),
            ),
        );
        let site = diag::render_site(self.mod_src(m), &self.pkg().modules[m as usize].file, sp.start, sp.end - sp.start);
        let kind = pick(self.type_at(ty).kind == TypeKind::TYPE_GENERIC, "a bound", "a conformance");
        self.errors.note(format("{} with other arguments is declared here\n{}", kind, site.as_str()));
    }

    pub(module) fn tc_zero_ok(self: &mut Self, ty: TypeId, depth: u32) bool {
        if ty == TYPE_NONE || depth > 8 {
            return false;
        }
        let y = *self.type_at(ty);
        let k = y.kind;
        if k == TypeKind::TYPE_BUILTIN || k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_SIMD || k == TypeKind::TYPE_MASK || k == TypeKind::TYPE_ERROR {
            return true;
        }
        if k == TypeKind::TYPE_ARRAY {
            return self.tc_zero_ok(y.as_data.arr.elem, depth + 1);
        }
        if k == TypeKind::TYPE_OPAQUE {
            return self.tc_attr(y.module, y.as_data.decl, AttrKind::ATTR_C_VALUE) != null || self.tc_attr(
                y.module,
                y.as_data.decl,
                AttrKind::ATTR_LAYOUT,
            ) != null;
        }
        if k != TypeKind::TYPE_STRUCT && k != TypeKind::TYPE_INSTANCE && k != TypeKind::TYPE_ENUM {
            return false;
        }
        let mut m: ModuleId = 0;
        let mut decl = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(ty, &mut m, &mut decl, &mut gp, &mut ga, &mut gn) {
            return false;
        }
        if m == self.ph_box.mid && decl == self.ph_box.node {
            return false;
        }
        let dn = self.mod_ast_ref(m).at_const(decl);
        if dn.kind == NodeKind::NODE_ENUM {
            return self.tc_zero_enum(m, self.mod_ast_ref(m).ext(decl).aggregate.members);
        }
        if dn.kind != NodeKind::NODE_STRUCT {
            return false;
        }
        if self.mod_ast_ref(m).ext_agg(decl).is_union || m == self.ph_int.mid && decl == self.ph_int.node || m == self.ph_uint.mid && decl == self.ph_uint.node {
            return true;
        }
        let zeroable = self.tc_zeroable(m, decl, &ga, gn);
        if self.tc_is_gen_struct(m, decl) {
            let gi = self.tc_gen_expand(ty, tok::Span::empty(), false);
            if gi < 0 {
                return false;
            }
            let nf = self.gen_infos[gi as usize].fields.len();
            for j in 0..nf {
                let tm = self.gen_infos[gi as usize].fields.at(j).tmpl_mod;
                let tv = self.gen_infos[gi as usize].fields.at(j).tmpl_vis;
                let sm = self.gen_infos[gi as usize].fields.at(j).src_mod;
                let sv = self.gen_infos[gi as usize].fields.at(j).src_vis;
                let ft = self.gen_infos[gi as usize].fields.at(j).ty;
                if !zeroable && (!self.vis_seen(tm, tv) || !self.vis_seen(sm, sv)) {
                    return false;
                }
                if !self.tc_zero_ok(ft, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        let members = self.mod_ast_ref(m).ext(decl).aggregate.members;
        for j in 0..members.len {
            let mid = self.mod_ast_ref(m).list(members)[j as usize];
            let mn = *self.mod_ast_ref(m).at_const(mid);
            if mn.kind != NodeKind::NODE_FIELD {
                continue;
            }
            let fw = m == self.cur_module() || mn.as_data.field.vis != VIS_PUB_READ && self.vis_seen(
                m,
                mn.as_data.field.vis,
            );
            if !zeroable && !fw {
                return false;
            }
            if !self.tc_zero_ok(self.subst_type(self.decl_type_in(m, mid), &gp[0], &ga[0], gn), depth + 1) {
                return false;
            }
        }
        return true;
    }

    const fn tc_zero_enum(self: &Self, m: ModuleId, variants: NodeList) bool {
        let da = self.mod_ast_ref(m);
        for i in 0..variants.len {
            let v = da.at_const(da.list(variants)[i as usize]);
            if v.kind != NodeKind::NODE_VARIANT || v.as_data.variant.payload.len != 0 || v.as_data.variant.value != NODE_NONE {
                return false;
            }
        }
        return variants.len != 0;
    }

    pub(module) fn tc_zeroable(self: &mut Self, m: ModuleId, d: NodeId, ga: &Tys8, gn: i32) bool {
        let h = self.ph_zeroable;
        if d == NODE_NONE || h.node == NODE_NONE {
            return false;
        }
        let mut imod: ModuleId = 0;
        let mut ea = Tys8 {};
        let mut en: i32 = 0;
        return self.tc_conform_ext(
            m,
            d,
            DefId { module: h.mid, node: h.node },
            TYPE_NONE,
            ga,
            gn,
            &mut imod,
            &mut ea,
            &mut en,
        ) != NODE_NONE;
    }
}
