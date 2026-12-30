// Borrow-check lifetime ownership, observation, and variance memos.
import borrowck::facts::core as *;
import borrowck::facts::gen as *;
import ast::ast as *;
import lexer::token as tok;
import module::loader as loader;
import ir::core as ir;
import ir::contracts as ir_ct;
import borrowck::move_paths as mp;
import utils::bits as bits;

extend Owner {
    /// Ownership: `pkg` must remain valid and immutable for the lifetime of `Owner`.
    pub(package) fn new(pkg: *const loader::Package) Owner {
        // Safety: caller guarantees `pkg` is a valid `Package` pointer outliving `Owner`.
        let p = unsafe &*pkg;
        let sm = p.prelude_lookup("SliceMut", true);
        let sl = p.prelude_lookup("Slice", true);
        let ss = p.prelude_lookup("str", true);
        let uc = p.prelude_lookup("UnsafeCell", true);
        return Owner {
            pkg: pkg,
            slice_mut: DefId { module: sm.mid, node: sm.node },
            slice: DefId { module: sl.mid, node: sl.node },
            str_def: DefId { module: ss.mid, node: ss.node },
            unsafe_cell: DefId { module: uc.mid, node: uc.node },
            low: BUSY_NONE,
            at: DefId { module: 0, node: NODE_NONE },
        };
    }

    pub(package) const fn p(self: &Self) &'static loader::Package {
        // Safety: `Owner::new` requires `self.pkg` to outlive `self` as a valid immutable `Package`.
        return unsafe &*self.pkg;
    }

    pub(package) const fn ast_of(self: &Self, m: ModuleId) &'static Ast {
        return self.p().module_syntax(m);
    }

    pub(module) fn src_of(self: &Self, m: ModuleId) str<'static> {
        let s = self.p().source_of(m as usize);
        // Safety: `s` is backed by the immutable `Package`-owned module source buffer.
        return unsafe str::from_raw(s.ptr(), s.len());
    }

    pub(package) fn span_text_is(self: &Self, m: ModuleId, sp: tok::Span, what: str) bool {
        let s = self.src_of(m);
        if sp.end <= sp.start || sp.end as usize > s.len() {
            return false;
        }
        return s.slice(sp.start as usize, sp.end as usize) == what;
    }

    fn lt_name(self: &Self, a: &Ast, lt: NodeId) tok::Span {
        if lt == NODE_NONE {
            return tok::Span::empty();
        }
        let n = a.at_const(lt);
        if n.kind == NodeKind::NODE_GENERIC_PARAM {
            return self.lt_name(a, a.ext_name(lt));
        }
        return n.as_data.name.text;
    }

    pub(package) fn takes_static_ref(self: &mut Self, callee: DefId) bool {
        let rel = self.callee_rel(callee);
        let mut stat = replace(&mut self.sc_stat, Vector::<u64>::new());
        self.rel_static(rel, &mut stat);
        let a = self.ast_of(callee.module);
        let nd = a.at_const(callee.node);
        let mut r = false;
        if nd.kind == NodeKind::NODE_FUNCTION {
            let ps = a.ext(callee.node).function.params;
            for i in 0..ps.len {
                let ptn = a.at_const(a.list(ps)[i as usize]).as_data.parameter.ty;
                if ptn != NODE_NONE && a.at_const(ptn).is_ref_type() && stat.contains(
                    &self.lt_tok(callee.module, a.at_const(ptn).as_data.indirect_type.lifetime),
                ) {
                    r = true;
                    break;
                }
            }
        }
        self.sc_stat = stat;
        return r;
    }

    /// Return a module-independent token for lifetime `lt` (bit 63 set | 63-bit name hash), or `0` if elided.
    pub(package) fn lt_tok(self: &Self, m: ModuleId, lt: NodeId) u64 {
        let sp = self.lt_name(self.ast_of(m), lt);
        if sp.end <= sp.start || self.span_text_is(m, sp, "'_") {
            return 0;
        }
        return 1u64 << 63 | fnv(self.src_of(m).slice(sp.start as usize, sp.end as usize)) & 0x7FFFFFFFFFFFFFFF;
    }

    /// Return packed range `start << 16 | count` into `rel_pool` of `(sup, sub)` lifetime outlives
    /// bounds declared or implied by `callee`'s signature and enclosing `extend`.
    pub(package) fn callee_rel(self: &mut Self, callee: DefId) u64 {
        if callee.node == NODE_NONE {
            return 0;
        }
        let key = skey_mix(skey_mix(0, callee.module as u64 << 32 | callee.node as u64), 1);
        switch self.rel_memo.get(&key) {
            Some(v) => {
                return *v;
            },
            _ => {},
        }
        let mut pool = replace(&mut self.rel_pool, Vector::<u64>::new());
        let start = pool.len();
        self.rel_fn(callee, &mut pool);
        self.rel_pool = pool;
        return self.rel_keep(key, start);
    }

    pub(package) fn decl_rel(self: &mut Self, d: DefId) u64 {
        let key = skey_mix(skey_mix(0, d.module as u64 << 32 | d.node as u64), 2);
        switch self.rel_memo.get(&key) {
            Some(v) => {
                return *v;
            },
            _ => {},
        }
        let mut pool = replace(&mut self.rel_pool, Vector::<u64>::new());
        let start = pool.len();
        self.rel_lts(d.module, self.ast_of(d.module).lifetimes_of(d.node), &mut pool);
        self.rel_pool = pool;
        return self.rel_keep(key, start);
    }

    fn rel_keep(self: &mut Self, key: u64, start: usize) u64 {
        let r = start as u64 << 16 | ((self.rel_pool.len() - start) / 2) as u64;
        self.rel_memo.insert(key, r);
        return r;
    }

    fn rel_fn(self: &Self, callee: DefId, out: &mut Vector<u64>) {
        let m = callee.module;
        let a = self.ast_of(m);
        let nd = *a.at_const(callee.node);
        if nd.kind != NodeKind::NODE_FUNCTION {
            return;
        }
        self.rel_lts(m, a.lifetimes_of(callee.node), out);
        let wc = a.ext(callee.node).function.where_clause;
        for w in 0..wc.len {
            let wp = a.at_const(a.list(wc)[w as usize]).as_data.where_predicate;
            if a.at_const(wp.ty).kind != NodeKind::NODE_LIFETIME {
                continue;
            }
            for b in 0..wp.bounds.len {
                let bid = a.list(wp.bounds)[b as usize];
                if a.at_const(bid).kind == NodeKind::NODE_LIFETIME {
                    rel_push(out, self.lt_tok(m, wp.ty), self.lt_tok(m, bid));
                }
            }
        }
        let c = a.container_of(callee.node);
        if c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_EXTEND {
            self.rel_lts(m, a.lifetimes_of(c), out);
            self.rel_implied(m, a.ext(c).extend_def.target_type, out, 0);
        }
        let ps = a.ext(callee.node).function.params;
        for i in 0..ps.len {
            self.rel_implied(m, a.at_const(a.list(ps)[i as usize]).as_data.parameter.ty, out, 0);
        }
    }

    fn rel_lts(self: &Self, m: ModuleId, lts: NodeList, out: &mut Vector<u64>) {
        let a = self.ast_of(m);
        for i in 0..lts.len {
            let lp = a.list(lts)[i as usize];
            let bs = a.ext(lp).generic_param.bounds;
            for b in 0..bs.len {
                rel_push(out, self.lt_tok(m, lp), self.lt_tok(m, a.list(bs)[b as usize]));
            }
        }
    }

    fn rel_implied(self: &Self, m: ModuleId, tyn: NodeId, out: &mut Vector<u64>, depth: i32) {
        if tyn == NODE_NONE || depth > 6 {
            return;
        }
        let a = self.ast_of(m);
        let n = *a.at_const(tyn);
        if n.has_lt_slot() {
            self.rel_implied(m, n.as_data.indirect_type.ty, out, depth + 1);
            return;
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            self.rel_implied(m, n.as_data.array_type.element, out, depth + 1);
            return;
        }
        let mut es = NodeList { start: 0, len: 0 };
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            es = n.as_data.array_literal.elements;
        } else if n.kind == NodeKind::NODE_TYPE_PATH {
            es = a.at_const(tyn).as_data.type_path.args;
        }
        for i in 0..es.len {
            let e = a.list(es)[i as usize];
            if a.at_const(e).kind != NodeKind::NODE_LIFETIME {
                self.rel_implied(m, e, out, depth + 1);
            }
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return;
        }
        let d = a.path_def(tyn);
        if d.node == NODE_NONE {
            return;
        }
        let da = self.ast_of(d.module);
        let dk = da.at_const(d.node).kind;
        let lts = da.lifetimes_of(d.node);
        if dk != NodeKind::NODE_STRUCT && dk != NodeKind::NODE_ENUM || lts.len == 0 {
            return;
        }
        let mut toks = Vector::<u64>::new();
        toks.resize_default(lts.len as usize);
        let mut k: usize = 0;
        for i in 0..es.len {
            let e = a.list(es)[i as usize];
            if a.at_const(e).kind == NodeKind::NODE_LIFETIME && k < toks.len() {
                toks.set(k, self.lt_tok(m, e));
                k += 1;
            }
        }
        let st = static_tok();
        for i in 0..lts.len {
            let bs = da.ext(da.list(lts)[i as usize]).generic_param.bounds;
            for b in 0..bs.len {
                let bt = self.lt_tok(d.module, da.list(bs)[b as usize]);
                if bt == st {
                    rel_push(out, toks[i as usize], st);
                    continue;
                }
                for j in 0..lts.len {
                    if self.lt_tok(d.module, da.list(lts)[j as usize]) == bt {
                        rel_push(out, toks[i as usize], toks[j as usize]);
                    }
                }
            }
        }
    }

    pub(package) fn rel_extend(self: &mut Self, rel: u64, extra: &Vector<u64>) u64 {
        let st = (rel >> 16) as usize;
        let n = (rel & 0xFFFF) as usize;
        let start = self.rel_pool.len();
        for i in 0..2 * n {
            let v = self.rel_pool[st + i];
            self.rel_pool.push(v);
        }
        for i in 0..extra.len() / 2 {
            if extra[2 * i] >> 62 != 1 {
                self.rel_pool.push(extra[2 * i]);
                self.rel_pool.push(extra[2 * i + 1]);
            }
        }
        return start as u64 << 16 | ((self.rel_pool.len() - start) / 2) as u64;
    }

    pub(package) fn rel_widen(self: &Self, rel: u64, up: bool, toks: &mut Vector<u64>) {
        let st = (rel >> 16) as usize;
        let n = (rel & 0xFFFF) as usize;
        if n == 0 || toks.len() == 0 {
            return;
        }
        for _pass in 0..2 * n + 1 {
            let mut grew = false;
            for i in 0..n {
                let sup = self.rel_pool[st + 2 * i];
                let sub = self.rel_pool[st + 2 * i + 1];
                let from = pick(up, sub, sup);
                let to = pick(up, sup, sub);
                if toks.contains(&from) && !toks.contains(&to) {
                    toks.push(to);
                    grew = true;
                }
            }
            if !grew {
                return;
            }
        }
    }

    pub(package) fn rel_static(self: &Self, rel: u64, out: &mut Vector<u64>) {
        out.truncate(0);
        out.push(static_tok());
        self.rel_widen(rel, true, out);
    }

    pub(package) const fn rel_sup_any(self: &Self, rel: u64) bool {
        let st = (rel >> 16) as usize;
        let stt = static_tok();
        for i in 0..(rel & 0xFFFF) as usize {
            if self.rel_pool[st + 2 * i + 1] != stt {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn rel_sup_in(self: &Self, rel: u64, toks: &Vector<u64>) bool {
        let st = (rel >> 16) as usize;
        let stt = static_tok();
        for i in 0..(rel & 0xFFFF) as usize {
            if self.rel_pool[st + 2 * i + 1] != stt && toks.contains(&self.rel_pool[st + 2 * i]) {
                return true;
            }
        }
        return false;
    }

    fn build_ext(self: &mut Self) {
        if self.ext_built {
            return;
        }
        self.ext_built = true;
        let mut keys = Vector::<u64>::new();
        let mut vals = Vector::<u64>::new();
        for m in 0..self.p().modules.len() {
            if !self.p().modules.at(m).has_ast {
                continue;
            }
            let a = self.ast_of(m as ModuleId);
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let iid = a.list(items)[i as usize];
                let it = a.at_const(iid);
                if it.kind != NodeKind::NODE_EXTEND {
                    continue;
                }
                if a.ext(iid).extend_def.interface_type == NODE_NONE || a.ext(iid).extend_def.target_type == NODE_NONE {
                    continue;
                }
                let tr = a.resolution_def(a.ext(iid).extend_def.interface_type);
                if tr.node == NODE_NONE {
                    continue;
                }
                if !self.p().is_prelude_item(tr, "Free") {
                    continue;
                }
                let tg = a.resolution_def(a.ext(iid).extend_def.target_type);
                if tg.node == NODE_NONE {
                    continue;
                }
                keys.push(skey_mix(0, tg.module as u64 << 32 | tg.node as u64));
                vals.push((m as u64 << 32 | iid as u64) + 1u64);
            }
        }
        for i in 0..keys.len() {
            let key = keys[i];
            switch self.free_ext.get(&key) {
                Some(_v) => {},
                None => {
                    self.free_ext.insert(key, vals[i]);
                },
            }
        }
    }

    fn free_extend_of(self: &mut Self, tmod: ModuleId, tdecl: NodeId) DefId {
        self.build_ext();
        let key = skey_mix(0, tmod as u64 << 32 | tdecl as u64);
        return switch self.free_ext.get(&key) {
            Some(v) => {
                let e = *v - 1u64;
                DefId { module: (e >> 32) as ModuleId, node: (e & 0xFFFFFFFFu64) as NodeId }
            },
            None => DefId { module: 0, node: NODE_NONE },
        };
    }

    fn param_has_free_bound(self: &Self, m: ModuleId, gp: NodeId) bool {
        let a = self.ast_of(m);
        let bs = a.ext(gp).generic_param.bounds;
        for i in 0..bs.len {
            let bid = a.list(bs)[i as usize];
            if a.at_const(bid).kind == NodeKind::NODE_FUNCTION_TYPE {
                if a.at_const(bid).as_fn_type().is_move {
                    return true;
                }
                continue;
            }
            let bd = a.resolution_def(bid);
            if bd.node == NODE_NONE {
                continue;
            }
            if self.p().is_prelude_item(bd, "Free") {
                return true;
            }
        }
        return false;
    }

    fn iface_requires_copy(self: &Self, d: DefId) bool {
        let mut seen = Array::<DefId, COPY_CLOSURE_MAX> {};
        let mut n: usize = 0;
        if d.node == NODE_NONE {
            return false;
        }
        seen[0] = d;
        n = 1;
        let mut scan: usize = 0;
        while scan < n {
            let cur = seen[scan];
            scan = scan + 1;
            let a = self.ast_of(cur.module);
            let cn = a.at_const(cur.node);
            if cn.kind != NodeKind::NODE_INTERFACE {
                continue;
            }
            let bs = a.ext(cur.node).interface_def.bounds;
            for b in 0..bs.len {
                let bd = a.resolution_def(a.list(bs)[b as usize]);
                if bd.node == NODE_NONE || self.ast_of(bd.module).at_const(bd.node).kind != NodeKind::NODE_INTERFACE {
                    continue;
                }
                let mut dup = false;
                for k in 0..n {
                    if seen[k].module == bd.module && seen[k].node == bd.node {
                        dup = true;
                    }
                }
                if !dup {
                    if n == COPY_CLOSURE_MAX {
                        return false;
                    }
                    seen[n] = bd;
                    n = n + 1;
                }
            }
        }
        for i in 0..n {
            if self.p().is_prelude_item(seen[i], "Copy") {
                return true;
            }
        }
        return false;
    }

    fn bounds_own(self: &Self, m: ModuleId, bs: NodeList, is_fn: &mut bool) bool {
        let a = self.ast_of(m);
        for i in 0..bs.len {
            let bid = a.list(bs)[i as usize];
            if a.at_const(bid).kind == NodeKind::NODE_FUNCTION_TYPE {
                *is_fn = true;
                return a.at_const(bid).as_fn_type().is_move;
            }
            if self.iface_requires_copy(a.resolution_def(bid)) {
                return false;
            }
        }
        return true;
    }

    fn param_owns(self: &Self, m: ModuleId, gp: NodeId) bool {
        let a = self.ast_of(m);
        let k = a.at_const(gp).kind;
        if k == NodeKind::NODE_INTERFACE {
            return !self.iface_requires_copy(DefId { module: m, node: gp });
        }
        if k != NodeKind::NODE_GENERIC_PARAM {
            return true;
        }
        let mut is_fn = false;
        let r = self.bounds_own(m, a.ext(gp).generic_param.bounds, &mut is_fn);
        if is_fn || !r {
            return r;
        }
        let at = if self.at.module == m {
            self.at.node
        } else {
            NODE_NONE
        };
        for w in 0..a.where_bounds.len() {
            let sc = a.where_scope(w, gp, at);
            if sc == WHERE_OWN || sc == WHERE_IN {
                let pred = a.at_const(a.where_bounds.at(w).pred).as_data.where_predicate;
                let rw = self.bounds_own(m, pred.bounds, &mut is_fn);
                if is_fn || !rw {
                    return rw;
                }
            }
        }
        return true;
    }

    pub(package) fn cap_keep_of(self: &Self, m: ModuleId, node: NodeId) u64 {
        return switch self.cap_keep.get(&(m as u64 << 32 | node as u64)) {
            Some(v) => *v,
            None => 0xFFFFFFFFFFFFFFFFu64,
        };
    }

    pub(package) fn owns(self: &mut Self, at: DefId, mid: ModuleId, ty: TypeId) bool {
        self.low = BUSY_NONE;
        self.at = at;
        return self.owns_f(mid, ty, 0, 0, 0);
    }

    fn owns_f(self: &mut Self, mid: ModuleId, ty: TypeId, f0: u32, f1: u32, depth: u32) bool {
        if ty == TYPE_NONE {
            return false;
        }
        if depth > WALK_DEPTH_MAX {
            self.low = BUSY_CUT;
            return false;
        }
        let a = self.ast_of(mid);
        let y = *a.type_at(ty);
        if y.kind == TypeKind::TYPE_GENERIC {
            for i in f0..f1 {
                let e = self.subst[i as usize];
                if e.pmod == y.module && e.pdecl == y.as_data.decl {
                    return self.owns_f(e.amod, e.aty, e.f0, e.f1, depth + 1);
                }
            }
            return self.param_owns(y.module, y.as_data.decl);
        }
        if y.kind == TypeKind::TYPE_ASSOC {
            return true;
        }
        if y.kind != TypeKind::TYPE_ARRAY && y.kind != TypeKind::TYPE_DYN && y.kind != TypeKind::TYPE_FUNCTION && y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        if !y.concrete {
            return self.owns_raw(mid, &y, f0, f1, depth);
        }
        let global = (ty & TYPE_PROV) == 0 && a.gt.p != null;
        let c = cache_get(&mut self.owns_arr, self.shared, 0, mid, ty, global);
        if c >= 0 {
            return c != 0;
        }
        let outer = self.low;
        let at = self.busy_enter(mid, ty);
        if at == BUSY_HIT {
            return false;
        }
        let r = self.owns_raw(mid, &y, 0, 0, depth);
        if self.busy_leave(at, outer) {
            cache_set(&mut self.owns_arr, self.shared, 0, mid, ty, global, r, memo_words_for(self.ast_of(mid), global));
        }
        return r;
    }

    fn owns_raw(self: &mut Self, mid: ModuleId, y: &Ty, f0: u32, f1: u32, depth: u32) bool {
        if y.kind == TypeKind::TYPE_ARRAY {
            let e = y.as_data.arr.elem;
            return self.owns_f(mid, e, f0, f1, depth + 1);
        }
        if y.kind == TypeKind::TYPE_DYN {
            return y.dyn_owns();
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            let base = self.tys.len();
            {
                let a = self.ast_of(y.module);
                if let Some(cf) = a.closure_fact_ref(y.as_data.decl) {
                    let by_ptr = cf.mut_caps | cf.ref_caps;
                    let caps = a.caps_slice(cf);
                    for i in 0..cf.ncaps as usize {
                        if (by_ptr >> i as u64 & 1u64) == 0 {
                            self.tys.push(caps[i].ty);
                        }
                    }
                } else {
                    return false;
                }
            }
            let mut r = false;
            for i in base..self.tys.len() {
                if self.owns_f(y.module, self.tys[i], 0, 0, depth + 1) {
                    r = true;
                    break;
                }
            }
            self.tys.truncate(base);
            return r;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            if self.free_extend_of(y.module, y.as_data.decl).node != NODE_NONE {
                return true;
            }
            return self.derives(mid, y, f0, f1, depth);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        if !self.ast_of(mid).instance_valid(y.as_data.inst) {
            return false;
        }
        let it = *self.ast_of(mid).instance(y.as_data.inst);
        let ext = self.free_extend_of(it.module, it.decl);
        if ext.node == NODE_NONE {
            return self.derives(mid, y, f0, f1, depth);
        }
        let gens = self.ast_of(ext.module).ext(ext.node).extend_def.generics;
        let mut i: u32 = 0;
        while i < gens.len && i as u8 < it.n {
            let gid = self.ast_of(ext.module).list(gens)[i as usize];
            if self.param_has_free_bound(ext.module, gid) && !self.owns_f(mid, it.args[i as usize], f0, f1, depth + 1) {
                return self.derives(mid, y, f0, f1, depth);
            }
            i = i + 1;
        }
        return true;
    }

    fn derives(self: &mut Self, mid: ModuleId, y: &Ty, f0: u32, f1: u32, depth: u32) bool {
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut s0 = f0;
        let mut s1 = f1;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(mid).instance(y.as_data.inst);
            om = it.module;
            od = it.decl;
            s0 = self.subst.len() as u32;
            let gens = self.ast_of(om).ext(od).aggregate.generics;
            let mut k: u8 = 0;
            for g in 0..gens.len {
                let gid = self.ast_of(om).list(gens)[g as usize];
                if self.ast_of(om).ext_gparam(gid).is_lifetime {
                    continue;
                }
                if k < it.n {
                    self.subst.push(
                        OwnSubst { pmod: om, pdecl: gid, amod: mid, aty: it.args[k as usize], f0: f0, f1: f1 },
                    );
                }
                k = k + 1;
            }
            s1 = self.subst.len() as u32;
        } else {
            om = y.module;
            od = y.as_data.decl;
        }
        let r = self.derives_members(om, od, s0, s1, depth);
        if y.kind == TypeKind::TYPE_INSTANCE {
            self.subst.truncate(s0 as usize);
        }
        return r;
    }

    fn derives_members(self: &mut Self, om: ModuleId, od: NodeId, s0: u32, s1: u32, depth: u32) bool {
        let dn = *self.ast_of(om).at_const(od);
        let is_enum = dn.kind == NodeKind::NODE_ENUM;
        if dn.kind != NodeKind::NODE_STRUCT && !is_enum {
            return false;
        }
        if !is_enum && self.ast_of(om).ext_agg(od).is_union {
            return false;
        }
        if !is_enum && self.ast_of(om).ext_agg(od).is_generative {
            return true;
        }
        let base = self.tys.len();
        self.push_member_types(om, od);
        let mut r = false;
        for i in base..self.tys.len() {
            if self.owns_f(om, self.tys[i], s0, s1, depth + 1) {
                r = true;
                break;
            }
        }
        self.tys.truncate(base);
        return r;
    }

    fn push_member_types(self: &mut Self, om: ModuleId, od: NodeId) {
        let is_enum = self.ast_of(om).at_const(od).kind == NodeKind::NODE_ENUM;
        let ms = self.ast_of(om).ext(od).aggregate.members;
        let is_tuple = self.ast_of(om).ext_agg(od).is_tuple;
        for i in 0..ms.len {
            let mid2 = self.ast_of(om).list(ms)[i as usize];
            let mn = *self.ast_of(om).at_const(mid2);
            if !is_enum && (mn.kind == NodeKind::NODE_FIELD || is_tuple) {
                let tn = self.ast_of(om).member_type_node(mid2, true);
                self.tys.push(self.ast_of(om).type_of(tn));
            } else if is_enum && mn.kind == NodeKind::NODE_VARIANT {
                for k in 0..mn.as_data.variant.payload.len {
                    let pid = self.ast_of(om).list(mn.as_data.variant.payload)[k as usize];
                    let tn = self.ast_of(om).member_type_node(pid, true);
                    self.tys.push(self.ast_of(om).type_of(tn));
                }
            }
        }
    }

    fn busy_enter(self: &mut Self, mid: ModuleId, ty: TypeId) i64 {
        let key = mid as u64 << 32 | ty as u64;
        for b in 0..self.busy.len() {
            if self.busy[b] == key {
                if b as i64 < self.low {
                    self.low = b as i64;
                }
                return BUSY_HIT;
            }
        }
        self.busy.push(key);
        self.low = BUSY_NONE;
        return self.busy.len() as i64 - 1;
    }

    const fn busy_leave(self: &mut Self, at: i64, outer: i64) bool {
        let _ = self.busy.pop();
        let exact = self.low >= at;
        if exact || outer < self.low {
            self.low = outer;
        }
        return exact;
    }

    pub(package) fn agg_fields(
        self: &mut Self,
        mid: ModuleId,
        ty: TypeId,
        decls: &mut Vector<NodeId>,
        tys: &mut Vector<TypeId>,
        om_out: &mut ModuleId,
    ) bool {
        decls.clear();
        tys.clear();
        let y = *self.ast_of(mid).type_at(ty);
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT {
            om = y.module;
            od = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_of(mid).instance(y.as_data.inst);
            om = it.module;
            od = it.decl;
        } else {
            return false;
        }
        let dn = *self.ast_of(om).at_const(od);
        if dn.kind != NodeKind::NODE_STRUCT || self.ast_of(om).ext_agg(od).is_union {
            return false;
        }
        {
            let oa = self.ast_of(om);
            let is_tuple = self.ast_of(om).ext_agg(od).is_tuple;
            let ms = self.ast_of(om).ext(od).aggregate.members;
            for i in 0..ms.len {
                let mid2 = oa.list(ms)[i as usize];
                let mn = *oa.at_const(mid2);
                if is_tuple {
                    decls.push(mid2);
                    tys.push(oa.type_of(mid2));
                } else if mn.kind == NodeKind::NODE_FIELD {
                    decls.push(mid2);
                    tys.push(oa.type_of(mn.as_data.field.ty));
                }
            }
        }
        *om_out = om;
        return true;
    }

    /// Return true when dropping `(mid, ty)` can observe borrows it carries (only an explicit `Free`
    /// impl or a member with one can read through references; derived drops never do).
    pub(package) fn observes(self: &mut Self, mid: ModuleId, ty: TypeId) bool {
        return self.observes_f(mid, ty, 0);
    }

    fn observes_f(self: &mut Self, mid: ModuleId, ty: TypeId, depth: u32) bool {
        if ty == TYPE_NONE {
            return false;
        }
        if depth > WALK_DEPTH_MAX {
            return true;
        }
        let a = self.ast_of(mid);
        let front = a.type_concrete(ty);
        let global = (ty & TYPE_PROV) == 0 && a.gt.p != null;
        if front {
            let c = cache_get(&mut self.obs_arr, self.shared, 2, mid, ty, global);
            if c >= 0 {
                return c != 0;
            }
        }
        let r = self.observes_go(mid, ty, depth);
        if front {
            cache_set(&mut self.obs_arr, self.shared, 2, mid, ty, global, r, memo_words_for(self.ast_of(mid), global));
        }
        return r;
    }

    fn observes_go(self: &mut Self, mid: ModuleId, ty: TypeId, depth: u32) bool {
        if !self.carries(mid, ty) {
            return false;
        }
        let y = *self.ast_of(mid).type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            return false;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.observes_f(mid, y.as_data.arr.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_FUNCTION && !y.fn_sig() && self.ast_of(y.module).at_const(y.as_data.decl).kind == NodeKind::NODE_CLOSURE {
            let by_ptr = switch self.ast_of(y.module).closure_fact_ref(y.as_data.decl) {
                Some(cf) => cf.mut_caps | cf.ref_caps,
                None => 0u64,
            };
            let caps = self.ast_of(y.module).ext(y.as_data.decl).closure.captures;
            for k in 0..caps.len {
                if k < 64 && (by_ptr >> k as u64 & 1u64) != 0 {
                    continue;
                }
                let ct = self.ast_of(y.module).type_of(self.ast_of(y.module).list(caps)[k as usize]);
                if self.observes_f(y.module, ct, depth + 1) {
                    return true;
                }
            }
            return false;
        }
        let mut om = y.module;
        let mut od = y.as_data.decl;
        if y.kind == TypeKind::TYPE_INSTANCE {
            if !self.ast_of(mid).instance_valid(y.as_data.inst) {
                return true;
            }
            let it = *self.ast_of(mid).instance(y.as_data.inst);
            om = it.module;
            od = it.decl;
            for k in 0..it.n {
                if self.observes_f(mid, it.args[k as usize], depth + 1) {
                    return true;
                }
            }
        } else if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM {
            return true;
        }
        if self.free_extend_of(om, od).node != NODE_NONE {
            return true;
        }
        let dn = *self.ast_of(om).at_const(od);
        if dn.kind != NodeKind::NODE_STRUCT && dn.kind != NodeKind::NODE_ENUM || dn.kind == NodeKind::NODE_STRUCT && self.ast_of(
            om,
        ).ext_agg(od).is_union {
            return true;
        }
        let base = self.tys.len();
        self.push_member_types(om, od);
        let mut r = false;
        for i in base..self.tys.len() {
            let t = self.tys[i];
            if self.ast_of(om).type_concrete(t) && self.observes_f(om, t, depth + 1) {
                r = true;
                break;
            }
        }
        self.tys.truncate(base);
        return r;
    }

    /// Mark `forest.covered` for every struct or tuple path whose every member has a tracked child.
    pub(package) fn mark_covered(self: &Self, mid: ModuleId, forest: &mut mp::MoveForest) {
        for p in 0..forest.paths.len() {
            let ty = forest.paths.at(p).ty;
            if forest.is_leaf(p as u32) || ty == TYPE_NONE {
                continue;
            }
            let y = *self.ast_of(mid).type_at(ty);
            let mut om = y.module;
            let mut od = y.as_data.decl;
            if y.kind == TypeKind::TYPE_INSTANCE {
                if !self.ast_of(mid).instance_valid(y.as_data.inst) {
                    continue;
                }
                let it = *self.ast_of(mid).instance(y.as_data.inst);
                om = it.module;
                od = it.decl;
            } else if y.kind != TypeKind::TYPE_STRUCT {
                continue;
            }
            let dn = *self.ast_of(om).at_const(od);
            if dn.kind != NodeKind::NODE_STRUCT || self.ast_of(om).ext_agg(od).is_union {
                continue;
            }
            let ms = self.ast_of(om).ext(od).aggregate.members;
            let mut all = true;
            for i in 0..ms.len {
                let m = self.ast_of(om).list(ms)[i as usize];
                let c = if self.ast_of(om).ext_agg(od).is_tuple {
                    forest.tuple_child(p as u32, i)
                } else if self.ast_of(om).at_const(m).kind == NodeKind::NODE_FIELD {
                    forest.field_child(p as u32, m)
                } else {
                    0u32
                };
                if c == mp::MP_NONE {
                    all = false;
                    break;
                }
            }
            if all {
                bits::bit_set(&mut forest.covered, p as u32);
            }
        }
    }

    /// Return a bitmask of generic parameters of `(m, decl)` that reach an `UnsafeCell` through fields.
    pub(package) fn interior_mask(self: &mut Self, m: ModuleId, decl: NodeId, depth: u32) u64 {
        if decl == NODE_NONE || depth > 6 {
            return 0;
        }
        if m == self.unsafe_cell.module && decl == self.unsafe_cell.node {
            return 1;
        }
        let key = m as u64 << 32 | decl as u64;
        switch self.interior_memo.get(&key) {
            Some(v) => {
                return *v & ~INTERIOR_BUSY;
            },
            None => {},
        }
        let dn = *self.ast_of(m).at_const(decl);
        if dn.kind != NodeKind::NODE_STRUCT && dn.kind != NodeKind::NODE_ENUM {
            return 0;
        }
        self.interior_memo.insert(key, INTERIOR_BUSY);
        let mut mask: u64 = 0;
        let ms = self.ast_of(m).ext(decl).aggregate.members;
        let is_tuple = dn.kind == NodeKind::NODE_STRUCT && self.ast_of(m).ext_agg(decl).is_tuple;
        for j in 0..ms.len {
            let mn = self.ast_of(m).list(ms)[j as usize];
            let mk = self.ast_of(m).at_const(mn).kind;
            if mk == NodeKind::NODE_FIELD {
                mask = mask | self.interior_in(m, decl, self.ast_of(m).at_const(mn).as_data.field.ty, depth);
            } else if is_tuple {
                mask = mask | self.interior_in(m, decl, mn, depth);
            } else if mk == NodeKind::NODE_VARIANT {
                let ps = self.ast_of(m).at_const(mn).as_data.variant.payload;
                for k in 0..ps.len {
                    let pn = self.ast_of(m).list(ps)[k as usize];
                    let tn = if self.ast_of(m).at_const(pn).kind == NodeKind::NODE_FIELD {
                        self.ast_of(m).at_const(pn).as_data.field.ty
                    } else {
                        pn
                    };
                    mask = mask | self.interior_in(m, decl, tn, depth);
                }
            }
        }
        self.interior_memo.insert(key, mask);
        return mask;
    }

    pub(package) fn decl_has_cell(self: &mut Self, m: ModuleId, decl: NodeId, depth: u32) bool {
        if decl == NODE_NONE {
            return false;
        }
        if m == self.unsafe_cell.module && decl == self.unsafe_cell.node || depth > 6 {
            return true;
        }
        let key = m as u64 << 32 | decl as u64;
        switch self.cell_memo.get(&key) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
        let dn = *self.ast_of(m).at_const(decl);
        if dn.kind != NodeKind::NODE_STRUCT && dn.kind != NodeKind::NODE_ENUM {
            return false;
        }
        self.cell_memo.insert(key, false);
        let mut r = false;
        let ms = self.ast_of(m).ext(decl).aggregate.members;
        let is_tuple = dn.kind == NodeKind::NODE_STRUCT && self.ast_of(m).ext_agg(decl).is_tuple;
        for j in 0..ms.len {
            let mn = self.ast_of(m).list(ms)[j as usize];
            let mk = self.ast_of(m).at_const(mn).kind;
            if mk == NodeKind::NODE_FIELD {
                r = r || self.node_has_cell(m, self.ast_of(m).at_const(mn).as_data.field.ty, depth);
            } else if is_tuple {
                r = r || self.node_has_cell(m, mn, depth);
            } else if mk == NodeKind::NODE_VARIANT {
                let ps = self.ast_of(m).at_const(mn).as_data.variant.payload;
                for k in 0..ps.len {
                    let pn = self.ast_of(m).list(ps)[k as usize];
                    let tn = if self.ast_of(m).at_const(pn).kind == NodeKind::NODE_FIELD {
                        self.ast_of(m).at_const(pn).as_data.field.ty
                    } else {
                        pn
                    };
                    r = r || self.node_has_cell(m, tn, depth);
                }
            }
        }
        self.cell_memo.insert(key, r);
        return r;
    }

    fn node_has_cell(self: &mut Self, m: ModuleId, tyn: NodeId, depth: u32) bool {
        if tyn == NODE_NONE {
            return false;
        }
        if depth > 6 {
            return true;
        }
        let n = *self.ast_of(m).at_const(tyn);
        if n.kind == NodeKind::NODE_POINTER_TYPE || n.kind == NodeKind::NODE_REFERENCE_TYPE || n.kind == NodeKind::NODE_SLICE_TYPE {
            return self.node_has_cell(m, n.as_data.indirect_type.ty, depth + 1);
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.node_has_cell(m, n.as_data.array_type.element, depth + 1);
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                if self.node_has_cell(m, self.ast_of(m).list(es)[i as usize], depth + 1) {
                    return true;
                }
            }
            return false;
        }
        if n.kind == NodeKind::NODE_DYN_TYPE {
            return true;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let args = self.ast_of(m).at_const(tyn).as_data.type_path.args;
        for i in 0..args.len {
            if self.node_has_cell(m, self.ast_of(m).list(args)[i as usize], depth + 1) {
                return true;
            }
        }
        let d = self.ast_of(m).path_def(tyn);
        return d.node != NODE_NONE && self.decl_has_cell(d.module, d.node, depth + 1);
    }

    fn interior_in(self: &mut Self, m: ModuleId, decl: NodeId, tyn: NodeId, depth: u32) u64 {
        if tyn == NODE_NONE || depth > 6 {
            return 0;
        }
        let n = *self.ast_of(m).at_const(tyn);
        if n.kind == NodeKind::NODE_POINTER_TYPE || n.kind == NodeKind::NODE_REFERENCE_TYPE || n.kind == NodeKind::NODE_SLICE_TYPE {
            return self.interior_in(m, decl, n.as_data.indirect_type.ty, depth + 1);
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.interior_in(m, decl, n.as_data.array_type.element, depth + 1);
        }
        let mut r: u64 = 0;
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                r = r | self.interior_in(m, decl, self.ast_of(m).list(es)[i as usize], depth + 1);
            }
            return r;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return 0;
        }
        let d2 = self.ast_of(m).path_def(tyn);
        let m2 = if d2.node != NODE_NONE {
            self.interior_mask(d2.module, d2.node, depth + 1)
        } else {
            0u64
        };
        let args = self.ast_of(m).at_const(tyn).as_data.type_path.args;
        let mut k: u64 = 0;
        for i in 0..args.len {
            let aid = self.ast_of(m).list(args)[i as usize];
            if self.ast_of(m).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                continue;
            }
            r = r | self.interior_in(m, decl, aid, depth + 1);
            if k < 64 && (m2 >> k & 1u64) != 0 {
                r = r | self.params_named(m, decl, aid, depth + 1);
            }
            k += 1;
        }
        return r;
    }

    fn params_named(self: &Self, m: ModuleId, decl: NodeId, tyn: NodeId, depth: u32) u64 {
        if tyn == NODE_NONE || depth > 8 {
            return 0;
        }
        let a = self.ast_of(m);
        let n = a.at_const(tyn);
        if n.kind == NodeKind::NODE_POINTER_TYPE || n.kind == NodeKind::NODE_REFERENCE_TYPE || n.kind == NodeKind::NODE_SLICE_TYPE {
            return self.params_named(m, decl, n.as_data.indirect_type.ty, depth + 1);
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.params_named(m, decl, n.as_data.array_type.element, depth + 1);
        }
        let mut es = NodeList { start: 0, len: 0 };
        let mut r: u64 = 0;
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            es = n.as_data.array_literal.elements;
        } else if n.kind == NodeKind::NODE_TYPE_PATH {
            es = a.at_const(tyn).as_data.type_path.args;
            let d = a.path_def(tyn);
            if d.module == m && d.node != NODE_NONE {
                let gs = a.ext(decl).aggregate.generics;
                for i in 0..gs.len.min(64) {
                    if a.list(gs)[i as usize] == d.node {
                        r = r | 1u64 << i as u64;
                    }
                }
            }
        }
        for i in 0..es.len {
            r = r | self.params_named(m, decl, a.list(es)[i as usize], depth + 1);
        }
        return r;
    }

    pub(package) const fn var_combine(outer: u64, inner: u64) u64 {
        if outer == 0 || inner == 0 {
            return 0;
        }
        if outer == 3 || inner == 3 {
            return 3;
        }
        if outer == 1 {
            return inner;
        }
        return inner ^ 3;
    }

    pub(package) const fn var_slot(mask: u64, idx: u32) u64 {
        if idx >= 31 {
            return 3;
        }
        return mask >> (2 * idx) as u64 & 3u64;
    }

    /// Return per-parameter 2-bit variance mask of `(m, decl)` (lifetimes first, then type params;
    /// 0 unused, 1 covariant, 2 contravariant, 3 invariant).
    pub(package) fn var_mask(self: &mut Self, m: ModuleId, decl: NodeId, depth: u32) u64 {
        if decl == NODE_NONE || depth > 6 {
            return 0;
        }
        if m == self.unsafe_cell.module && decl == self.unsafe_cell.node {
            return 3u64;
        }
        if m == self.slice_mut.module && decl == self.slice_mut.node {
            return 1u64 | 3u64 << 2;
        }
        if m == self.slice.module && decl == self.slice.node {
            return 1u64 | 1u64 << 2;
        }
        let key = m as u64 << 32 | decl as u64;
        switch self.var_memo.get(&key) {
            Some(v) => {
                return *v & ~INTERIOR_BUSY;
            },
            None => {},
        }
        let dn = *self.ast_of(m).at_const(decl);
        if dn.kind != NodeKind::NODE_STRUCT && dn.kind != NodeKind::NODE_ENUM {
            return 0;
        }
        self.var_memo.insert(key, INTERIOR_BUSY);
        let mut mask: u64 = 0;
        let ms = self.ast_of(m).ext(decl).aggregate.members;
        let is_tuple = dn.kind == NodeKind::NODE_STRUCT && self.ast_of(m).ext_agg(decl).is_tuple;
        for j in 0..ms.len {
            let mn = self.ast_of(m).list(ms)[j as usize];
            let mk = self.ast_of(m).at_const(mn).kind;
            if mk == NodeKind::NODE_FIELD {
                mask = mask | self.var_in(m, decl, self.ast_of(m).at_const(mn).as_data.field.ty, 1, depth);
            } else if is_tuple {
                mask = mask | self.var_in(m, decl, mn, 1, depth);
            } else if mk == NodeKind::NODE_VARIANT {
                let ps = self.ast_of(m).at_const(mn).as_data.variant.payload;
                for k in 0..ps.len {
                    let pn = self.ast_of(m).list(ps)[k as usize];
                    let tn = if self.ast_of(m).at_const(pn).kind == NodeKind::NODE_FIELD {
                        self.ast_of(m).at_const(pn).as_data.field.ty
                    } else {
                        pn
                    };
                    mask = mask | self.var_in(m, decl, tn, 1, depth);
                }
            }
        }
        self.var_memo.insert(key, mask);
        return mask;
    }

    fn var_lt(self: &Self, m: ModuleId, decl: NodeId, lt: NodeId, v: u64) u64 {
        let tk = self.lt_tok(m, lt);
        if tk == 0 {
            return 0;
        }
        let a = self.ast_of(m);
        let lts = a.lifetimes_of(decl);
        for i in 0..lts.len.min(31) {
            if self.lt_tok(m, a.list(lts)[i as usize]) == tk {
                return v << (2 * i) as u64;
            }
        }
        return 0;
    }

    fn var_in(self: &mut Self, m: ModuleId, decl: NodeId, tyn: NodeId, v: u64, depth: u32) u64 {
        if tyn == NODE_NONE || v == 0 || depth > 8 {
            return 0;
        }
        let a = self.ast_of(m);
        let n = *a.at_const(tyn);
        if n.kind == NodeKind::NODE_LIFETIME {
            return self.var_lt(m, decl, tyn, v);
        }
        if n.kind == NodeKind::NODE_REFERENCE_TYPE || n.kind == NodeKind::NODE_SLICE_TYPE {
            let iv = if n.as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_MUT {
                3u64
            } else {
                v
            };
            return self.var_lt(m, decl, n.as_data.indirect_type.lifetime, v) | self.var_in(
                m,
                decl,
                n.as_data.indirect_type.ty,
                iv,
                depth + 1,
            );
        }
        if n.kind == NodeKind::NODE_POINTER_TYPE {
            return self.var_in(m, decl, n.as_data.indirect_type.ty, v, depth + 1);
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.var_in(m, decl, n.as_data.array_type.element, v, depth + 1);
        }
        let mut r: u64 = 0;
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                r = r | self.var_in(m, decl, a.list(es)[i as usize], v, depth + 1);
            }
            return r;
        }
        if n.kind == NodeKind::NODE_FUNCTION_TYPE {
            let ft = n.as_fn_type();
            let pv = Owner::var_combine(v, 2);
            for i in 0..ft.params.len {
                r = r | self.var_in(m, decl, a.slot_type_node(a.list(ft.params)[i as usize]), pv, depth + 1);
            }
            for i in 0..ft.returns.len {
                r = r | self.var_in(m, decl, a.slot_type_node(a.list(ft.returns)[i as usize]), v, depth + 1);
            }
            return r;
        }
        if n.kind == NodeKind::NODE_DYN_TYPE {
            r = self.var_lt(m, decl, n.as_data.indirect_type.lifetime, v);
            let inner = n.as_data.indirect_type.ty;
            if inner != NODE_NONE && a.at_const(inner).kind == NodeKind::NODE_FUNCTION_TYPE {
                return r | self.var_in(m, decl, inner, v, depth + 1);
            }
            if inner != NODE_NONE && a.at_const(inner).kind == NodeKind::NODE_TYPE_PATH {
                let args = a.at_const(inner).as_data.type_path.args;
                for i in 0..args.len {
                    r = r | self.var_in(m, decl, a.list(args)[i as usize], 3, depth + 1);
                }
            }
            return r;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return 0;
        }
        let d2 = a.path_def(tyn);
        if d2.module == m && d2.node != NODE_NONE {
            let nlt = a.lifetimes_of(decl).len;
            let gs = a.ext(decl).aggregate.generics;
            for i in 0..gs.len {
                if a.list(gs)[i as usize] == d2.node {
                    let slot = nlt + i;
                    if slot < 31 {
                        return v << (2 * slot) as u64;
                    }
                    return 0;
                }
            }
        }
        let mut m2: u64 = 0;
        let mut nlt2: u32 = 0;
        if d2.node != NODE_NONE {
            m2 = self.var_mask(d2.module, d2.node, depth + 1);
            nlt2 = self.ast_of(d2.module).lifetimes_of(d2.node).len;
        }
        let args = a.at_const(tyn).as_data.type_path.args;
        let mut li: u32 = 0;
        let mut ti: u32 = 0;
        for i in 0..args.len {
            let aid = a.list(args)[i as usize];
            if a.at_const(aid).kind == NodeKind::NODE_LIFETIME {
                let pv = Owner::var_slot(m2, li);
                let cv = Owner::var_combine(
                    v,
                    if pv == 0 {
                        1
                    } else {
                        pv
                    },
                );
                r = r | self.var_lt(m, decl, aid, cv);
                li += 1;
            } else {
                let pv = Owner::var_slot(m2, nlt2 + ti);
                let cv = Owner::var_combine(
                    v,
                    if pv == 0 {
                        1
                    } else {
                        pv
                    },
                );
                r = r | self.var_in(m, decl, aid, cv, depth + 1);
                ti += 1;
            }
        }
        return r;
    }

    pub(package) fn carries(self: &mut Self, mid: ModuleId, ty: TypeId) bool {
        self.low = BUSY_NONE;
        return self.carries_f(mid, ty, 0);
    }

    fn carries_f(self: &mut Self, mid: ModuleId, ty: TypeId, depth: u32) bool {
        if ty == TYPE_NONE {
            return false;
        }
        if depth > WALK_DEPTH_MAX {
            self.low = BUSY_CUT;
            return true;
        }
        let a = self.ast_of(mid);
        let y = *a.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_DYN {
            return true;
        }
        if y.kind != TypeKind::TYPE_ARRAY && y.kind != TypeKind::TYPE_FUNCTION && y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let global = (ty & TYPE_PROV) == 0 && a.gt.p != null;
        let c = cache_get(&mut self.carry_arr, self.shared, 1, mid, ty, global);
        if c >= 0 {
            return c != 0;
        }
        let outer = self.low;
        let at = self.busy_enter(mid, ty);
        if at == BUSY_HIT {
            return false;
        }
        let r = self.carries_go(mid, ty, depth);
        if self.busy_leave(at, outer) {
            cache_set(&mut self.carry_arr, self.shared, 1, mid, ty, global, r, memo_words_for(self.ast_of(mid), global));
        }
        return r;
    }

    fn carries_go(self: &mut Self, mid: ModuleId, ty: TypeId, depth: u32) bool {
        let y = *self.ast_of(mid).type_at(ty);
        if y.kind == TypeKind::TYPE_ARRAY {
            let e = y.as_data.arr.elem;
            return self.carries_f(mid, e, depth + 1);
        }
        if y.fn_sig() {
            for k in 0..self.ast_of(mid).sig_lt_len(&y) {
                if self.ast_of(mid).sig_lt_class(&y, k) >= LC_OUTER {
                    return true;
                }
            }
            return false;
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            let base = self.tys.len();
            {
                let a = self.ast_of(y.module);
                if let Some(cf) = a.closure_fact_ref(y.as_data.decl) {
                    if (cf.mut_caps | cf.ref_caps) != 0 {
                        return true;
                    }
                    let cls = &a.closure_lts;
                    for k in 0..cls.len() {
                        if (cls[k] >> 32) as NodeId == y.as_data.decl {
                            return true;
                        }
                    }
                    let caps = a.caps_slice(cf);
                    for i in 0..cf.ncaps as usize {
                        self.tys.push(caps[i].ty);
                    }
                } else {
                    return false;
                }
            }
            let mut r = false;
            for i in base..self.tys.len() {
                if self.carries_f(y.module, self.tys[i], depth + 1) {
                    r = true;
                    break;
                }
            }
            self.tys.truncate(base);
            return r;
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            om = y.module;
            od = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            if !self.ast_of(mid).instance_valid(y.as_data.inst) {
                return false;
            }
            let it = *self.ast_of(mid).instance(y.as_data.inst);
            om = it.module;
            od = it.decl;
            for k in 0..it.n {
                if self.carries_f(mid, it.args[k as usize], depth + 1) {
                    return true;
                }
            }
        } else {
            return false;
        }
        if od != NODE_NONE && self.ast_of(om).lifetimes_of(od).len != 0 {
            return true;
        }
        let dn = *self.ast_of(om).at_const(od);
        if dn.kind != NodeKind::NODE_STRUCT && dn.kind != NodeKind::NODE_ENUM {
            return false;
        }
        let base = self.tys.len();
        self.push_member_types(om, od);
        let mut r = false;
        for i in base..self.tys.len() {
            if self.carries_f(om, self.tys[i], depth + 1) {
                r = true;
                break;
            }
        }
        self.tys.truncate(base);
        return r;
    }

    pub(package) fn generate(self: &mut Self, b: &ir::CoreBody, mf: &mp::MoveForest) BodyFacts {
        let mut f = BodyFacts::empty();
        self.generate_into(b, mf, &mut f, true);
        return f;
    }

    /// Populate `dst` in place for `b` over `mf`, reusing vector capacity across bodies.
    /// When `loans` is false, emit only move/init events and easy-block masks (skipping origins,
    /// loans, accesses, subsets, kills, and liveness summaries).
    pub(package) fn generate_into(
        self: &mut Self,
        b: &ir::CoreBody,
        mf: &mp::MoveForest,
        dst: &mut BodyFacts,
        loans: bool,
    ) {
        dst.reset();
        let mut sites = replace(&mut self.sc_assign_sites, Vector::<KillSite>::new());
        sites.truncate(0);
        let mut seen = replace(&mut self.sc_seen, Vector::<u64>::new());
        seen.truncate(0);
        let mut stores = replace(&mut self.sc_stores, Vector::<StoreVia>::new());
        stores.truncate(0);
        let mut ties = replace(&mut self.sc_ties, Vector::<u64>::new());
        ties.truncate(0);
        let mut istores = replace(&mut self.sc_istores, Vector::<StoreVia>::new());
        istores.truncate(0);
        let mut g = Gen {
            ow: self,
            b: b,
            mf: mf,
            f: replace(dst, BodyFacts::empty()),
            assign_sites: sites,
            ghost: ir_ct::ghost_blocks(b, self.p().contract_checks_run(b.module), self.p().ghost_fn(b.owner)),
            loans: loans,
            seen: seen,
            stores: stores,
            ties: ties,
            istores: istores,
            ext: NODE_NONE,
        };
        g.number_points();
        g.build_origins();
        g.walk();
        g.resolve_stores();
        g.resolve_interior();
        g.finish();
        replace(dst, replace(&mut g.f, BodyFacts::empty()));
        self.sc_assign_sites = replace(&mut g.assign_sites, Vector::<KillSite>::new());
        self.sc_seen = replace(&mut g.seen, Vector::<u64>::new());
        self.sc_stores = replace(&mut g.stores, Vector::<StoreVia>::new());
        self.sc_ties = replace(&mut g.ties, Vector::<u64>::new());
        self.sc_istores = replace(&mut g.istores, Vector::<StoreVia>::new());
    }
}
