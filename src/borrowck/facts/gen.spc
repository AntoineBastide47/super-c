// Borrow-check fact generator over Core IR bodies.
import borrowck::facts::core as *;
import borrowck::facts::owner as *;
import ast::ast as *;
import lexer::token as tok;
import module::loader as loader;
import ir::core as ir;
import borrowck::move_paths as mp;
import utils::bits as bits;

extend Gen {
    const fn body(self: &Self) &ir::CoreBody {
        // Safety: `Owner::generate_into` borrows `b`, `mf`, and `ow` for the lifetime of `Gen`.
        return unsafe &*self.b;
    }

    pub(module) const fn forest(self: &Self) &mp::MoveForest {
        // Safety: `Owner::generate_into` borrows `mf` for the lifetime of `Gen`.
        return unsafe &*self.mf;
    }

    pub(module) const fn owner(self: &Self) &mut Owner {
        // Safety: `Owner::generate_into` holds exclusive `&mut Owner` for the lifetime of `Gen`.
        return unsafe &mut *self.ow;
    }

    pub(module) fn number_points(self: &mut Self) {
        let mut acc: u32 = 0;
        let nb = self.body().blocks_len();
        for bi in 0..nb {
            self.f.block_base.push(acc);
            acc += self.body().block_ref(bi as u32).stmt_len * 2 + 2;
        }
        self.f.npoints = acc;
    }

    const fn stmt_entry(self: &Self, blk: u32, i: u32) u32 {
        return self.f.block_base[blk as usize] + i * 2;
    }

    const fn term_entry(self: &Self, blk: u32) u32 {
        return self.f.block_base[blk as usize] + self.body().block_ref(blk).stmt_len * 2;
    }

    fn lt_name(self: &Self, m: ModuleId, lt: NodeId) tok::Span {
        if lt == NODE_NONE {
            return tok::Span::empty();
        }
        let n = self.owner().ast_of(m).at_const(lt);
        if n.kind == NodeKind::NODE_GENERIC_PARAM {
            return self.lt_name(m, self.owner().ast_of(m).ext_name(lt));
        }
        if self.owner().span_text_is(m, n.as_data.name.text, "'_") {
            return tok::Span::empty();
        }
        return n.as_data.name.text;
    }

    fn slot_lifetime(self: &Self, m: ModuleId, slot: NodeId) tok::Span {
        if slot == NODE_NONE {
            return tok::Span::empty();
        }
        let a = self.owner().ast_of(m);
        let tyn = a.slot_type_node(slot);
        if tyn == NODE_NONE || !a.at_const(tyn).is_ref_type() {
            return tok::Span::empty();
        }
        return self.lt_name(m, a.at_const(tyn).as_data.indirect_type.lifetime);
    }

    const fn name_eq(self: &Self, a: tok::Span, bsp: tok::Span) bool {
        if a.end <= a.start || bsp.end <= bsp.start || a.end - a.start != bsp.end - bsp.start {
            return false;
        }
        let s = self.owner().src_of(self.body().module);
        return s.slice(a.start as usize, a.end as usize) == s.slice(bsp.start as usize, bsp.end as usize);
    }

    fn fn_type_names(
        self: &Self,
        m: ModuleId,
        tyn: NodeId,
        binders: &mut Vector<NodeId>,
        out: &mut Vector<tok::Span>,
        depth: u32,
    ) {
        if tyn == NODE_NONE || depth > 8 {
            return;
        }
        let a = self.owner().ast_of(m);
        let n = *a.at_const(tyn);
        if n.kind == NodeKind::NODE_FUNCTION_TYPE {
            binders.push(tyn);
            for i in 0..n.as_data.function_type.params.len + n.as_data.function_type.returns.len {
                let sl = if i < n.as_data.function_type.params.len {
                    a.list(n.as_data.function_type.params)[i as usize]
                } else {
                    a.list(n.as_data.function_type.returns)[(i - n.as_data.function_type.params.len) as usize]
                };
                self.fn_type_names(m, a.slot_type_node(sl), binders, out, depth + 1);
            }
            let _ = binders.pop();
            return;
        }
        let mut lt = NODE_NONE;
        if n.has_lt_slot() {
            lt = n.as_data.indirect_type.lifetime;
        } else if n.kind == NodeKind::NODE_LIFETIME {
            lt = tyn;
        }
        if lt != NODE_NONE && binders.len() != 0 {
            let nm = self.lt_name(m, lt);
            let mut bound = nm.end <= nm.start || self.owner().span_text_is(m, nm, "'static");
            for b in 0..binders.len() {
                let lts = a.lifetimes_of(binders[b]);
                for i in 0..lts.len {
                    bound = bound || self.name_eq(self.lt_name(m, a.list(lts)[i as usize]), nm);
                }
            }
            if !bound {
                out.push(nm);
            }
        }
        if n.has_lt_slot() || n.kind == NodeKind::NODE_POINTER_TYPE || n.kind == NodeKind::NODE_DYN_TYPE {
            self.fn_type_names(m, n.as_data.indirect_type.ty, binders, out, depth + 1);
        } else if n.kind == NodeKind::NODE_ARRAY_TYPE {
            self.fn_type_names(m, n.as_data.array_type.element, binders, out, depth + 1);
        } else if n.kind == NodeKind::NODE_TUPLE_TYPE || n.kind == NodeKind::NODE_TYPE_PATH {
            let es = if n.kind == NodeKind::NODE_TUPLE_TYPE {
                n.as_data.array_literal.elements
            } else {
                a.at_const(tyn).as_data.type_path.args
            };
            for i in 0..es.len {
                self.fn_type_names(m, a.list(es)[i as usize], binders, out, depth + 1);
            }
        }
    }

    fn universal_for(self: &mut Self, nm: tok::Span) u32 {
        if nm.end > nm.start {
            for i in 1..self.f.nuniversal {
                if self.name_eq(self.f.uni_name[i as usize], nm) {
                    return i;
                }
            }
        }
        let id = self.f.norigins;
        self.f.norigins += 1;
        self.f.nuniversal += 1;
        self.f.origin_local.push(BF_NONE);
        self.f.uni_name.push(nm);
        return id;
    }

    // Allocates dense origin ids: `0` for `'static`, `1..nuniversal` for signature/named universal
    // lifetimes, then one existential origin per borrow-carrying local and dedicated drop-observer
    // origins for closure locals. Seeds entry subset edges from universal placeholders to locals.
    pub(module) fn build_origins(self: &mut Self) {
        if !self.loans {
            return;
        }
        // Reserve origin 0 for `'static` and map parameter/return signature lifetimes to universals.
        self.f.norigins = 1;
        self.f.nuniversal = 1;
        self.f.origin_local.push(BF_NONE);
        self.f.uni_name.push(tok::Span::empty());
        let bmod = self.body().module;
        let fnode = self.body().owner.node;
        let nlocals = self.body().locals_len();
        let nrets = self.body().returns;
        let nargs = self.body().args;
        let mut params = NodeList { start: 0, len: 0 };
        let mut rets = NodeList { start: 0, len: 0 };
        if fnode != NODE_NONE {
            let a = self.owner().ast_of(bmod);
            let _ = a.sig_lists(fnode, &mut params, &mut rets);
        }
        for _l in 0..nlocals {
            self.f.arg_universal.push(BF_NONE);
        }
        for i in 0..nargs {
            let l = (nrets + i) as usize;
            if l >= nlocals {
                break;
            }
            let lty = self.body().local(l as u32).ty;
            if !self.owner().carries(bmod, lty) {
                continue;
            }
            let mut nm = tok::Span::empty();
            if i < params.len {
                let slot = self.owner().ast_of(bmod).list(params)[i as usize];
                nm = self.slot_lifetime(bmod, slot);
            }
            let u = self.universal_for(nm);
            self.f.arg_universal.set(l, u);
        }
        for r in 0..nrets {
            let lty = self.body().local(r).ty;
            if !self.owner().carries(bmod, lty) {
                self.f.ret_origin.push(BF_NONE);
                continue;
            }
            let mut nm = tok::Span::empty();
            if r < rets.len {
                let slot = self.owner().ast_of(bmod).list(rets)[r as usize];
                nm = self.slot_lifetime(bmod, slot);
            }
            let u = self.universal_for(nm);
            self.f.ret_origin.push(u);
        }
        // Collect explicit function-type lifetime names on `let` annotations before allocating local origins.
        let mut fnames = Vector::<u32>::new();
        let mut names = Vector::<tok::Span>::new();
        let mut binders = Vector::<NodeId>::new();
        for l in 0..nlocals {
            let d = self.body().local(l as u32).decl;
            if d == NODE_NONE || self.owner().ast_of(bmod).at_const(d).kind != NodeKind::NODE_LET || !self.owner().carries(
                bmod,
                self.body().local(l as u32).ty,
            ) {
                continue;
            }
            names.truncate(0);
            self.fn_type_names(
                bmod,
                self.owner().ast_of(bmod).at_const(d).as_data.let_stmt.ty,
                &mut binders,
                &mut names,
                0,
            );
            for k in 0..names.len() {
                fnames.push(l as u32);
                fnames.push(self.universal_for(names[k]));
            }
        }
        // Allocate existential origins for borrow-carrying locals and separate drop slots for closures.
        for l in 0..nlocals {
            let ld = self.body().local(l as u32);
            if ld.storage == ir::LS_STATIC_REF {
                self.f.local_origin.push(BF_NONE);
                self.f.observed.push(false);
                continue;
            }
            let mut o = BF_NONE;
            let lcar = self.owner().carries(bmod, ld.ty);
            if lcar || ld.ty == TYPE_NONE && ld.storage == ir::LS_TEMP {
                o = self.f.norigins;
                self.f.norigins += 1;
                self.f.origin_local.push(l as u32);
            }
            self.f.observed.push(
                lcar && self.owner().owns(self.body().owner, bmod, ld.ty) && self.owner().observes(bmod, ld.ty),
            );
            self.f.local_origin.push(o);
        }
        self.f.nlive = nlocals as u32;
        for l in 0..nlocals {
            let mut d = BF_NONE;
            if self.f.local_origin[l] != BF_NONE && self.f.observed[l] && self.closure_ty(
                self.body().local(l as u32).ty,
            ) {
                d = self.f.norigins;
                self.f.norigins += 1;
                self.f.origin_local.push(self.f.nlive);
                self.f.drop_slot.push(self.f.nlive);
                self.f.nlive += 1;
                if self.f.arg_universal[l] != BF_NONE {
                    self.f.subsets.push(SubsetAt { from: self.f.arg_universal[l], to: d, point: 0, delta: SD_KEEP });
                }
            } else {
                self.f.drop_slot.push(BF_NONE);
            }
            self.f.drop_origin.push(d);
        }
        // Connect universal origins into local origins at entry point 0 and record closure capture placeholders.
        for k in 0..fnames.len() / 2 {
            let o = self.f.local_origin[fnames[2 * k] as usize];
            if o != BF_NONE {
                self.f.subsets.push(SubsetAt { from: fnames[2 * k + 1], to: o, point: 0, delta: SD_KEEP });
            }
        }
        for l in 0..nlocals {
            if self.f.arg_universal[l] == BF_NONE || self.f.local_origin[l] == BF_NONE {
                continue;
            }
            self.f.subsets.push(
                SubsetAt { from: self.f.arg_universal[l], to: self.f.local_origin[l], point: 0, delta: SD_KEEP },
            );
        }
        if fnode != NODE_NONE && self.owner().ast_of(bmod).at_const(fnode).kind == NodeKind::NODE_CLOSURE {
            let mut ncaps: u32 = 0;
            let mut ref_caps: u64 = 0;
            if let Some(cf) = self.owner().ast_of(bmod).closure_fact_ref(fnode) {
                ncaps = cf.ncaps;
                ref_caps = cf.ref_caps;
            }
            if ncaps != 0 {
                self.cap_ph.resize_default(self.f.norigins as usize);
                for o in 0..self.f.norigins as usize {
                    self.cap_ph.set(o, BF_NONE);
                }
                for k in 0..ncaps {
                    let l = (nrets + params.len + k) as usize;
                    let shared = k < 64 && (ref_caps >> k as u64 & 1u64) != 0;
                    if !shared && l < nlocals && self.f.arg_universal[l] != BF_NONE && self.f.local_origin[l] != BF_NONE {
                        self.cap_ph.set(self.f.local_origin[l] as usize, self.f.arg_universal[l]);
                    }
                }
            }
        }
    }

    const fn place_of(self: &Self, p: ir::PlaceId) ir::Place {
        return self.body().place(p);
    }

    const fn origin_of_place(self: &Self, p: ir::PlaceId) u32 {
        if !self.loans {
            return BF_NONE;
        }
        return self.f.local_origin[self.place_of(p).base as usize];
    }

    const fn ref_kind(self: &Self, m: ModuleId, ty: TypeId) TypeKind {
        let y = self.owner().ast_of(m).type_at(ty);
        if y.kind == TypeKind::TYPE_DYN && y.qualifier != TypeQualifier::TYPE_QUAL_NONE as u8 {
            return TYPE_REFERENCE;
        }
        return y.kind;
    }

    const fn behind_raw(self: &Self, pid: ir::PlaceId) bool {
        let pl = self.place_of(pid);
        let a = self.owner().ast_of(self.body().module);
        let mut prev = self.body().local(pl.base).ty;
        if prev != TYPE_NONE && a.type_at(prev).kind == TypeKind::TYPE_POINTER {
            return true;
        }
        for i in 0..pl.proj_len {
            let pj = self.body().proj(pl.proj_start + i);
            if prev != TYPE_NONE && a.type_at(prev).kind == TypeKind::TYPE_POINTER {
                return true;
            }
            prev = pj.ty;
        }
        return false;
    }

    const fn view_ty(self: &Self, ty: TypeId) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let a = self.owner().ast_of(self.body().module);
        let y = a.type_at(ty);
        if y.kind == TypeKind::TYPE_STRUCT {
            return y.as_data.decl == self.owner().str_def.node && y.module == self.owner().str_def.module;
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = a.instance(y.as_data.inst);
        return it.module == self.owner().slice.module && it.decl == self.owner().slice.node || it.module == self.owner().slice_mut.module && it.decl == self.owner().slice_mut.node;
    }

    const fn ref_steps(self: &Self, p: ir::PlaceId) u32 {
        let pl = self.place_of(p);
        let mut prev = self.body().local(pl.base).ty;
        let mut n: u32 = 0;
        for i in 0..pl.proj_len {
            let pj = self.body().proj(pl.proj_start + i);
            if pj.kind == ir::PJ_DEREF || (pj.kind == ir::PJ_INDEX_OP || pj.kind == ir::PJ_INDEX_CONST) && self.view_ty(
                prev,
            ) {
                n += 1;
            }
            prev = pj.ty;
        }
        return n;
    }

    const fn behind(self: &Self, p: ir::PlaceId) bool {
        return self.ref_steps(p) != 0;
    }

    const fn mut_view_place(self: &Self, pid: ir::PlaceId) bool {
        return self.mut_view_ty(self.place_of(pid).ty);
    }

    const fn mut_view_ty(self: &Self, ty: TypeId) bool {
        let a = self.owner().ast_of(self.body().module);
        if ty == TYPE_NONE || a.type_at(ty).kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = a.instance(a.type_at(ty).as_data.inst);
        return it.decl == self.owner().slice_mut.node && it.module == self.owner().slice_mut.module;
    }

    const fn mut_ref_place(self: &Self, pid: ir::PlaceId) bool {
        let ty = self.place_of(pid).ty;
        if ty == TYPE_NONE {
            return false;
        }
        let y = self.owner().ast_of(self.body().module).type_at(ty);
        return y.kind == TypeKind::TYPE_REFERENCE && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
    }

    fn shared_deref(self: &Self, p: ir::PlaceId) bool {
        let pl = self.place_of(p);
        let mut prev = self.body().local(pl.base).ty;
        for i in 0..pl.proj_len {
            let pj = self.body().proj(pl.proj_start + i);
            if pj.kind == ir::PJ_DEREF && prev != TYPE_NONE {
                let y = *self.owner().ast_of(self.body().module).type_at(prev);
                if y.kind == TypeKind::TYPE_REFERENCE && y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                    return true;
                }
            }
            prev = pj.ty;
        }
        return false;
    }

    const fn live_use(self: &mut Self, l: ir::LocalId) {
        if !self.loans {
            return;
        }
        let w = (l / 64) as usize;
        let bit = 1u64 << (l & 63);
        let base = self.cur_block as usize * self.f.lwords as usize;
        if (self.seen[w] & bit) == 0 {
            self.f.luse.set(base + w, self.f.luse[base + w] | bit);
        }
    }

    fn live_def(self: &mut Self, l: ir::LocalId) {
        if !self.loans {
            return;
        }
        let w = (l / 64) as usize;
        let bit = 1u64 << (l & 63);
        let base = self.cur_block as usize * self.f.lwords as usize;
        self.f.ldef.set(base + w, self.f.ldef[base + w] | bit);
        self.seen.set(w, self.seen[w] | bit);
        if l as usize < self.f.drop_slot.len() && self.f.drop_slot[l as usize] != BF_NONE {
            self.live_def(self.f.drop_slot[l as usize]);
        }
    }

    fn push_loan(
        self: &mut Self,
        pin: bool,
        deref: bool,
        level: u8,
        place: ir::PlaceId,
        kind: u8,
        origin: u32,
        issued_at: u32,
        span: tok::Span,
    ) {
        let o = origin as usize;
        while self.f.origin_loans.len() <= o {
            self.f.origin_loans.push(BF_NONE);
        }
        self.f.loan_next.push(self.f.origin_loans[o]);
        self.f.origin_loans.set(o, self.f.loans.len() as u32);
        if o < self.cap_ph.len() && self.cap_ph[o] != BF_NONE {
            self.f.subsets.push(SubsetAt { from: origin, to: self.cap_ph[o], point: issued_at, delta: SD_KEEP });
        }
        let d = self.drop_of(origin);
        if d != BF_NONE && !self.no_drop {
            self.push_loan(pin, deref, level, place, kind, d, issued_at, span);
        }
        self.f.loans.push(
            Loan {
                through: deref || self.behind(place),
                pin: pin,
                deref: deref,
                level: level,
                place: place,
                kind: kind,
                origin: origin,
                issued_at: issued_at,
                activated_at: BF_NONE,
                span: span,
            },
        );
    }

    fn pin_view(self: &mut Self, pl: ir::PlaceId, vty: TypeId, dor: u32, level: u8, exit: u32, sp: tok::Span) {
        let bty = self.body().local(self.place_of(pl).base).ty;
        let m = self.body().module;
        if bty != TYPE_NONE && !self.behind_raw(pl) && !self.behind(pl) && self.owner().carries(m, vty) && !self.owner().carries(
            m,
            bty,
        ) {
            self.push_loan(true, false, level, pl, LK_SHARED, dor, exit, sp);
        }
    }

    const fn store_level(self: &Self, p: ir::PlaceId) u8 {
        return sd_level(self.store_edge(p), 0) as u8;
    }

    const fn origin_first_loan(self: &Self, o: u32) u32 {
        if o as usize >= self.f.origin_loans.len() {
            return BF_NONE;
        }
        return self.f.origin_loans[o as usize];
    }

    @always_inline
    pub(module) fn access(self: &mut Self, place: ir::PlaceId, local: u32, kind: u8, point: u32, sp: tok::Span) {
        if self.loans {
            self.f.accesses.push(
                Access {
                    place: place,
                    local: local,
                    kind: kind,
                    copy_out: self.copy_out,
                    def: false,
                    point: point,
                    span: sp,
                },
            );
        }
    }

    fn flow_into(self: &mut Self, from: u32, to: u32, point: u32, v: u8, dst: ir::PlaceId) {
        let k = self.f.subsets.len();
        self.subset_d(from, to, point, sd_then(v, self.store_edge(dst)));
        if self.f.subsets.len() > k && self.behind(dst) {
            self.pre_v.push(k as u64 << 8 | v as u64);
        }
    }

    fn subset(self: &mut Self, from: u32, to: u32, point: u32) {
        self.subset_d(from, to, point, SD_KEEP);
    }

    fn subset_d(self: &mut Self, from: u32, to: u32, point: u32, delta: u8) {
        if from == BF_NONE || to == BF_NONE || from == to {
            return;
        }
        self.f.subsets.push(SubsetAt { from: from, to: to, point: point, delta: delta });
        let dt = self.drop_of(to);
        if dt != BF_NONE && !self.no_drop {
            let df = self.drop_of(from);
            self.f.subsets.push(
                SubsetAt {
                    from: if df != BF_NONE {
                        df
                    } else {
                        from
                    },
                    to: dt,
                    point: point,
                    delta: delta,
                },
            );
        }
        if to as usize < self.cap_ph.len() && self.cap_ph[to as usize] != BF_NONE && self.cap_ph[to as usize] != from {
            self.f.subsets.push(SubsetAt { from: from, to: self.cap_ph[to as usize], point: point, delta: delta });
        }
    }

    const fn closure_ty(self: &Self, t: TypeId) bool {
        let y = *self.owner().ast_of(self.body().module).type_at(t);
        return y.kind == TypeKind::TYPE_FUNCTION && !y.fn_sig() && self.owner().ast_of(y.module).at_const(
            y.as_data.decl,
        ).kind == NodeKind::NODE_CLOSURE;
    }

    const fn drop_of(self: &Self, o: u32) u32 {
        let l = self.f.origin_local[o as usize];
        if l == BF_NONE || l as usize >= self.f.drop_origin.len() {
            return BF_NONE;
        }
        return self.f.drop_origin[l as usize];
    }

    fn store(self: &mut Self, from: u32, via: u32, owned: bool, point: u32, e: u8, te: u8, through: bool, more: u8) {
        if owned {
            self.subset_d(from, via, point, sd_then(e, te));
            self.interior_store(from, via, point, e, te);
            if through {
                self.stores.push(StoreVia::plain(from, via, point, e, te, false, 0));
            }
            if more != 0 {
                let te2 = sd_lift(more - 1);
                self.stores.push(StoreVia::plain(from, via, point, e, te2, false, more - 1));
            }
        } else {
            self.stores.push(StoreVia::plain(from, via, point, e, te, through, more));
        }
    }

    fn interior_tokens(self: &mut Self, cm: ModuleId, tn0: NodeId, out: &mut Vector<u64>) {
        if tn0 == NODE_NONE {
            return;
        }
        let tn = self.unself(cm, tn0);
        let n = *self.owner().ast_of(cm).at_const(tn);
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return;
        }
        let d = self.owner().ast_of(cm).path_def(tn);
        if d.node == NODE_NONE {
            return;
        }
        let mask = self.owner().interior_mask(d.module, d.node, 0);
        if mask == 0 {
            return;
        }
        let args = self.owner().ast_of(cm).at_const(tn).as_data.type_path.args;
        let mut k: u64 = 0;
        for i in 0..args.len {
            let aid = self.owner().ast_of(cm).list(args)[i as usize];
            if self.owner().ast_of(cm).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                continue;
            }
            if k < 64 && (mask >> k & 1u64) != 0 {
                self.lt_tokens(cm, aid, out, 0);
            }
            k += 1;
        }
    }

    const fn pointee_node(self: &Self, cm: ModuleId, tn: NodeId) NodeId {
        let pn = self.owner().ast_of(cm).at_const(tn);
        if pn.is_ref_type() {
            return pn.as_data.indirect_type.ty;
        }
        return tn;
    }

    fn store_more(self: &mut Self, cm: ModuleId, tn: NodeId, itok: &Vector<u64>) u8 {
        let mut n: u8 = 0;
        let mut cur = tn;
        let mut tk = replace(&mut self.owner().sc_tok_c, Vector::<u64>::new());
        while n < 255 && cur != NODE_NONE {
            let pn = *self.owner().ast_of(cm).at_const(cur);
            if pn.kind != NodeKind::NODE_REFERENCE_TYPE || pn.as_indirect_type().qualifier != TypeQualifier::TYPE_QUAL_MUT {
                break;
            }
            tk.truncate(0);
            self.lt_tokens(cm, pn.as_data.indirect_type.ty, &mut tk, 0);
            if !tokens_meet(&tk, itok) {
                break;
            }
            n += 1;
            cur = pn.as_data.indirect_type.ty;
        }
        self.owner().sc_tok_c = tk;
        return n;
    }

    fn store_through(self: &mut Self, s: &ir::Statement, mark: usize, entry: u32) {
        let place = s.place;
        if !self.loans || !self.behind(place) || self.behind_raw(place) || !self.owner().carries(
            self.body().module,
            self.place_of(place).ty,
        ) {
            return;
        }
        let dor = self.origin_of_place(place);
        if dor == BF_NONE {
            return;
        }
        let pl = self.place_of(place);
        let derefs = self.ref_steps(place);
        let te = sd_lift(derefs - 1);
        let more = (derefs - 1).min(255) as u8;
        let inner = (self.place_bounds(place) & MB_THROUGH) != 0;
        for k in mark..self.f.subsets.len() {
            let sb = *self.f.subsets.at(k);
            if sb.to == dor && sb.from != dor {
                let mut e = sd_unlift(sb.delta, derefs);
                for j in 0..self.pre_v.len() {
                    if (self.pre_v[j] >> 8) as usize == k {
                        e = (self.pre_v[j] & 0xFFu64) as u8;
                    }
                }
                self.stores.push(StoreVia::plain(sb.from, dor, entry, e, te, inner, more));
            }
        }
        let rv = self.body().rvalue(s.rvalue);
        let start = rv.a;
        let mut len: u32 = 0;
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_DYN || rv.kind == ir::RV_REPEAT {
            len = 1;
        } else if rv.kind == ir::RV_AGGREGATE || rv.kind == ir::RV_CLOSURE {
            len = rv.b;
        }
        for i in 0..len {
            let oi = if rv.kind == ir::RV_AGGREGATE || rv.kind == ir::RV_CLOSURE {
                self.body().oper_arg((start + i) as usize)
            } else {
                start
            };
            if oi == ir::IR_NONE {
                continue;
            }
            let op = self.body().operand(oi);
            if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && self.place_of(op.data).base == pl.base && self.owner().carries(
                self.body().module,
                self.place_of(op.data).ty,
            ) {
                self.stores.push(StoreVia::plain(dor, dor, entry, self.place_edge(op.data), te, inner, more));
            }
        }
    }

    fn agg_decl(self: &Self, ty: TypeId) DefId {
        if ty == TYPE_NONE {
            return DefId { module: 0, node: NODE_NONE };
        }
        let a = self.owner().ast_of(self.body().module);
        let y = a.type_at(ty);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return DefId { module: y.module, node: y.as_data.decl };
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = a.instance(y.as_data.inst);
            return DefId { module: it.module, node: it.decl };
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    fn member_bounds(self: &mut Self, d: DefId, ftn: NodeId) u8 {
        let rel = self.owner().decl_rel(d);
        let mut stat = replace(&mut self.owner().sc_stat, Vector::<u64>::new());
        self.owner().rel_static(rel, &mut stat);
        let mut r: u8 = 0;
        if self.names_static(d.module, ftn, &stat, 0) {
            r = MB_STATIC;
        }
        if (rel & 0xFFFF) != 0 {
            stat.truncate(0);
            self.lt_tokens(d.module, ftn, &mut stat, 0);
            if self.owner().rel_sup_in(rel, &stat) {
                r = r | MB_THROUGH;
            }
        }
        self.owner().sc_stat = stat;
        return r;
    }

    fn place_bounds(self: &mut Self, pid: ir::PlaceId) u8 {
        let pl = self.place_of(pid);
        let mut prev = self.body().local(pl.base).ty;
        let mut enm = DefId { module: 0, node: NODE_NONE };
        let mut var = NODE_NONE;
        let mut r: u8 = 0;
        for i in 0..pl.proj_len {
            let pj = self.body().proj(pl.proj_start + i);
            if pj.kind == ir::PJ_DOWNCAST {
                enm = self.agg_decl(prev);
                var = pj.sub;
            } else if pj.kind == ir::PJ_FIELD {
                let d = if var != NODE_NONE {
                    enm
                } else {
                    self.agg_decl(prev)
                };
                let ftn = self.member_type_node(d, var, pj.data, pj.sub);
                if ftn != NODE_NONE {
                    r = r | self.member_bounds(d, ftn);
                }
                var = NODE_NONE;
            } else {
                var = NODE_NONE;
            }
            prev = pj.ty;
        }
        return r;
    }

    pub(module) fn member_type_node(self: &Self, d: DefId, var: NodeId, idx: u32, field: NodeId) NodeId {
        if d.node == NODE_NONE {
            return NODE_NONE;
        }
        let a = self.owner().ast_of(d.module);
        let mut ms = NodeList { start: 0, len: 0 };
        if var != NODE_NONE {
            if a.at_const(var).kind != NodeKind::NODE_VARIANT {
                return NODE_NONE;
            }
            ms = a.at_const(var).as_data.variant.payload;
        } else if a.at_const(d.node).kind == NodeKind::NODE_STRUCT {
            if field != NODE_NONE && a.at_const(field).kind == NodeKind::NODE_FIELD {
                return a.at_const(field).as_data.field.ty;
            }
            ms = a.ext(d.node).aggregate.members;
        }
        if idx >= ms.len {
            return NODE_NONE;
        }
        let e = a.list(ms)[idx as usize];
        if a.at_const(e).kind == NodeKind::NODE_FIELD {
            return a.at_const(e).as_data.field.ty;
        }
        return e;
    }

    fn type_through(self: &mut Self, ty: TypeId) bool {
        let d = self.agg_decl(ty);
        return d.node != NODE_NONE && self.owner().rel_sup_any(self.owner().decl_rel(d));
    }

    fn member_value(
        self: &mut Self,
        rv: &ir::Rvalue,
        i: u32,
        aor: u32,
        vp: ir::PlaceId,
        dor: u32,
        dst: ir::PlaceId,
        entry: u32,
    ) {
        let d = self.agg_decl(rv.target);
        if d.node == NODE_NONE {
            return;
        }
        let mut var = NODE_NONE;
        let mut field = NODE_NONE;
        if rv.c == ir::AGG_VARIANT {
            var = rv.item.node;
        } else {
            let a = self.owner().ast_of(d.module);
            if a.at_const(d.node).kind != NodeKind::NODE_STRUCT || i >= a.ext(d.node).aggregate.members.len {
                return;
            }
            field = a.list(a.ext(d.node).aggregate.members)[i as usize];
        }
        let ftn = self.member_type_node(d, var, i, field);
        if ftn == NODE_NONE {
            return;
        }
        let mb = self.member_bounds(d, ftn);
        let e = self.place_edge(vp);
        if (mb & MB_STATIC) != 0 {
            self.subset_d(aor, 0, entry, e);
        }
        if (mb & MB_THROUGH) != 0 {
            self.stores.push(StoreVia::plain(aor, dor, entry, e, SD_KEEP, self.behind(dst), 0));
        }
    }

    fn member_store(self: &mut Self, s: &ir::Statement, mark: usize) {
        if !self.loans || mark == self.f.subsets.len() {
            return;
        }
        let dor = self.origin_of_place(s.place);
        if dor == BF_NONE || self.place_of(s.place).proj_len == 0 || self.behind_raw(s.place) {
            return;
        }
        let pb = self.place_bounds(s.place);
        if pb == 0 {
            return;
        }
        let owned = !self.behind(s.place);
        for k in mark..self.f.subsets.len() {
            let sb = *self.f.subsets.at(k);
            if sb.to != dor || sb.from == dor || sb.from == 0 {
                continue;
            }
            if (pb & MB_STATIC) != 0 {
                self.subset_d(sb.from, 0, sb.point, sb.delta);
            }
            if (pb & MB_THROUGH) != 0 && owned {
                self.stores.push(StoreVia::plain(sb.from, dor, sb.point, sb.delta, SD_KEEP, false, 0));
            }
        }
    }

    pub(module) fn resolve_interior(self: &mut Self) {
        if self.istores.len() == 0 || self.ties.len() == 0 {
            return;
        }
        let no = self.f.norigins as usize;
        let nt = self.ties.len();
        for k in 0..self.f.subsets.len() {
            let e = *self.f.subsets.at(k);
            if sd_keeps(e.delta) && self.interior_origin(e.from) && self.interior_origin(e.to) {
                self.ties.push(e.from as u64 << 32 | e.to as u64);
            }
        }
        let mut seen = Vector::<bool>::new();
        let mut stack = Vector::<u32>::new();
        for si in 0..self.istores.len() {
            let st = *self.istores.at(si);
            seen.truncate(0);
            seen.resize_default(no);
            stack.truncate(0);
            seen.set(st.via as usize, true);
            stack.push(st.via);
            while stack.len() != 0 {
                let x = stack[stack.len() - 1];
                stack.truncate(stack.len() - 1);
                for k in 0..self.ties.len() {
                    let a = (self.ties[k] >> 32) as u32;
                    let b = (self.ties[k] & 0xFFFFFFFFu64) as u32;
                    let y = if a == x {
                        b
                    } else if b == x {
                        a
                    } else {
                        BF_NONE
                    };
                    if y != BF_NONE && !seen[y as usize] {
                        seen.set(y as usize, true);
                        stack.push(y);
                        self.subset_d(st.from, y, st.point, sd_then(st.e, st.te));
                    }
                }
            }
        }
        self.ties.truncate(nt);
    }

    fn interior_store(self: &mut Self, from: u32, via: u32, point: u32, e: u8, te: u8) {
        if self.interior_origin(via) {
            self.istores.push(StoreVia::plain(from, via, point, e, te, false, 0));
        }
    }

    fn interior_origin(self: &mut Self, o: u32) bool {
        if o >= self.f.norigins {
            return false;
        }
        let l = self.f.origin_local[o as usize];
        if l == BF_NONE || l as usize >= self.body().locals_len() {
            return false;
        }
        let d = self.agg_decl(self.body().local(l).ty);
        return d.node != NODE_NONE && self.owner().interior_mask(d.module, d.node, 0) != 0;
    }

    const fn cap_skip(self: &Self, st: &StoreVia, l: u32, from: u32, to: u32) bool {
        if st.cnode == NODE_NONE {
            return false;
        }
        for i in 0..self.cap_tags.len() {
            let t = *self.cap_tags.at(i);
            if t.node == st.cnode && t.k < 64 && (st.caps >> t.k as u64 & 1u64) == 0 && t.loan == l && (l != BF_NONE || t.from == from && t.to == to) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn resolve_stores(self: &mut Self) {
        let ns = self.stores.len();
        if ns == 0 {
            return;
        }
        let no = self.f.norigins as usize;
        let nsub = self.f.subsets.len();
        let mut start = replace(&mut self.owner().sc_lb_start, Vector::<u32>::new());
        let mut flat = replace(&mut self.owner().sc_lb_flat, Vector::<u32>::new());
        let mut stack = replace(&mut self.owner().sc_curp, Vector::<u32>::new());
        let mut visit = replace(&mut self.owner().sc_visit, Vector::<u64>::new());
        start.truncate(0);
        start.resize_default(no + 1);
        for k in 0..nsub {
            let sb = self.f.subsets.at(k);
            if sd_keeps(sb.delta) {
                start.set(sb.to as usize + 1, start[sb.to as usize + 1] + 1);
            }
        }
        stack.truncate(0);
        for o in 0..no {
            start.set(o + 1, start[o + 1] + start[o]);
            stack.push(start[o]);
        }
        flat.truncate(0);
        flat.resize_default(start[no] as usize);
        for k in 0..nsub {
            let sb = *self.f.subsets.at(k);
            if sd_keeps(sb.delta) {
                flat.set(stack[sb.to as usize] as usize, sb.from);
                stack.set(sb.to as usize, stack[sb.to as usize] + 1);
            }
        }
        let vw = (no + 63) / 64;
        let mut si: usize = 0;
        while si < self.stores.len() {
            let st = *self.stores.at(si);
            si += 1;
            visit.truncate(0);
            visit.resize_default(vw);
            stack.truncate(0);
            stack.push(st.via);
            bits::bit_set(&mut visit, st.via);
            while stack.len() != 0 {
                let x = stack[stack.len() - 1];
                stack.truncate(stack.len() - 1);
                let mut reached = false;
                let mut l = self.origin_first_loan(x);
                while l != BF_NONE {
                    let lo = *self.f.loans.at(l as usize);
                    let ob = self.f.local_origin[self.place_of(lo.place).base as usize];
                    if ob != BF_NONE && self.cap_skip(&st, l, BF_NONE, BF_NONE) {
                        reached = true;
                    } else if ob != BF_NONE {
                        reached = true;
                        if lo.deref || self.behind(lo.place) {
                            if !bits::bit_get(&visit, ob) {
                                bits::bit_set(&mut visit, ob);
                                stack.push(ob);
                            }
                        } else {
                            self.subset_d(st.from, ob, st.point, sd_then(st.e, st.te));
                            self.interior_store(st.from, ob, st.point, st.e, st.te);
                            if self.view_ty(self.place_of(lo.place).ty) && !bits::bit_get(&visit, ob) {
                                bits::bit_set(&mut visit, ob);
                                stack.push(ob);
                            }
                            let pb = self.place_bounds(lo.place);
                            if (pb & MB_STATIC) != 0 {
                                self.subset_d(st.from, 0, st.point, sd_then(st.e, st.te));
                            }
                            if si <= ns && (st.inner || (pb & MB_THROUGH) != 0) {
                                self.stores.push(
                                    StoreVia::with_cap(st.from, ob, st.point, st.e, st.te, false, 0, st.cnode, st.caps),
                                );
                            }
                            if st.more != 0 {
                                if self.stores.len() < ns * 4 + self.f.loans.len() + 64 {
                                    let te2 = sd_lift(st.more - 1);
                                    self.stores.push(
                                        StoreVia::with_cap(
                                            st.from,
                                            ob,
                                            st.point,
                                            st.e,
                                            te2,
                                            false,
                                            st.more - 1,
                                            st.cnode,
                                            st.caps,
                                        ),
                                    );
                                } else {
                                    self.subset_d(st.from, 0, st.point, st.e);
                                }
                            }
                        }
                    }
                    l = self.f.loan_next[l as usize];
                }
                for k in start[x as usize]..start[x as usize + 1] {
                    let src = flat[k as usize];
                    reached = true;
                    if self.cap_skip(&st, BF_NONE, src, x) {
                        continue;
                    }
                    if src < self.f.nuniversal {
                        self.subset_d(st.from, src, st.point, sd_then(sd_then(st.e, st.te), SD_REF));
                    } else if !bits::bit_get(&visit, src) {
                        bits::bit_set(&mut visit, src);
                        stack.push(src);
                    }
                }
                if !reached {
                    self.subset_d(st.from, x, st.point, sd_then(sd_then(st.e, st.te), SD_REF));
                }
            }
        }
        self.owner().sc_lb_start = start;
        self.owner().sc_lb_flat = flat;
        self.owner().sc_curp = stack;
        self.owner().sc_visit = visit;
    }

    const fn place_edge(self: &Self, p: ir::PlaceId) u8 {
        return sd_sink(self.ref_steps(p));
    }

    const fn store_edge(self: &Self, p: ir::PlaceId) u8 {
        return sd_lift(self.ref_steps(p));
    }

    @always_inline
    fn op_read(self: &mut Self, opid: ir::OperandId, point: u32, sp: tok::Span) {
        let op = self.body().operand(opid);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || self.in_ghost {
            return;
        }
        let pl = self.place_of(op.data);
        self.live_use(pl.base);
        if self.loans && pl.proj_len == 0 && self.f.drop_slot[pl.base as usize] != BF_NONE {
            self.live_use(self.f.drop_slot[pl.base as usize]);
        }
        let path = self.forest().place_path[op.data as usize];
        let base_st = self.body().local(pl.base).storage;
        if base_st == ir::LS_STATIC_REF {
            return;
        }
        let owned = self.owner().owns(self.body().owner, self.body().module, pl.ty) && !self.calling;
        if owned {
            let mut mpath = path;
            if mpath == mp::MP_NONE {
                mpath = self.forest().place_cut[op.data as usize];
            }
            if mpath != mp::MP_NONE {
                let ak = ast::pick(self.in_caps, ACC_CAP, ACC_MOVE);
                let ek = if mpath == path {
                    EV_MOVE
                } else {
                    EV_MOVE_CUT
                };
                self.push_ev(ek, mpath, point, sp);
                self.access(op.data, BF_NONE, ak, point, sp);
                return;
            }
        }
        if self.plain_copy && path != mp::MP_NONE && (self.mut_ref_place(op.data) || self.mut_view_place(op.data)) {
            self.push_ev(EV_MOVE, path, point, sp);
            self.access(op.data, BF_NONE, ACC_MOVE, point, sp);
            return;
        }
        let mut upath = path;
        if upath == mp::MP_NONE {
            upath = self.forest().place_cut[op.data as usize];
        }
        if upath != mp::MP_NONE {
            self.push_ev(EV_USE, upath, point, sp);
        }
        self.access(op.data, BF_NONE, ACC_READ, point, sp);
    }

    fn write_place(self: &mut Self, pid: ir::PlaceId, point: u32, sp: tok::Span) {
        let pl = self.place_of(pid);
        if pl.proj_len == 0 {
            self.live_def(pl.base);
            let org = self.origin_of_place(pid);
            if org != BF_NONE && point > 0 {
                self.f.cuts.push(org as u64 << 32 | (point - 1) as u64);
            }
        } else {
            self.live_use(pl.base);
        }
        let path = self.forest().place_path[pid as usize];
        if path != mp::MP_NONE {
            self.push_ev(EV_ASSIGN, path, point, sp);
        } else {
            let upath = self.forest().place_cut[pid as usize];
            if upath != mp::MP_NONE && pl.proj_len != 0 {
                self.push_ev(EV_USE, upath, point - 1, sp);
            }
        }
        if self.loans {
            self.f.accesses.push(
                Access {
                    place: pid,
                    local: BF_NONE,
                    kind: ACC_WRITE,
                    copy_out: false,
                    def: pl.proj_len == 0,
                    point: point,
                    span: sp,
                },
            );
            self.assign_sites.push(KillSite { place: pid, local: BF_NONE, point: point });
        }
    }

    fn value_sig(self: &Self, op: u32, ckey: &mut u64) TypeId {
        let a = self.owner().ast_of(self.body().module);
        let y = *a.type_at(self.body().operand(op).ty);
        let mut sig = TYPE_NONE;
        *ckey = 0;
        if y.fn_sig() {
            sig = self.body().operand(op).ty;
        } else if y.kind == TypeKind::TYPE_DYN {
            sig = a.dyn_fn_sig(&y);
        } else if y.kind == TypeKind::TYPE_GENERIC || y.kind == TypeKind::TYPE_FUNCTION {
            let key = y.module as u64 << 32 | y.as_data.decl as u64;
            switch self.owner().gen_sigs.get(&key) {
                Some(v) => {
                    sig = *v;
                },
                None => {},
            }
            if self.owner().gen_cls.contains_key(&key) {
                *ckey = key;
            }
        }
        if sig == TYPE_NONE || !a.type_at(sig).fn_sig() || *ckey == 0 && a.instance(a.type_at(sig).as_data.fnp.sig).lts == 0 {
            return TYPE_NONE;
        }
        return sig;
    }

    fn call_lt_pairs(self: &Self, sp: tok::Span, out: &mut Vector<u64>) {
        let a = self.owner().ast_of(self.body().module);
        if a.call_lts.len() == 0 {
            return;
        }
        let key = sp.start as u64 << 32 | sp.end as u64;
        let mut i = switch a.call_lt_at.get(&key) {
            Some(v) => *v,
            None => 0u32,
        };
        for _ in 0..a.call_lts.len() / 4 {
            if i == 0 {
                return;
            }
            let b = (i - 1) as usize * 4;
            out.push(a.call_lts[b + 1]);
            out.push(a.call_lts[b + 2]);
            i = a.call_lts[b + 3] as u32;
        }
    }

    fn call_lt_classes(self: &Self, sp: tok::Span, cls: &mut Vector<u8>) {
        let mut ext = Vector::<u64>::new();
        self.call_lt_pairs(sp, &mut ext);
        for i in 0..ext.len() / 2 {
            let sup = ext[2 * i];
            let sub = ext[2 * i + 1];
            if sup >> 62 != 1 {
                continue;
            }
            let mut fresh = LC_GROUP;
            for k in 0..cls.len() {
                if cls[k] >= LC_GROUP && cls[k] < LC_OUTER {
                    fresh = fresh.max(cls[k] + 1);
                }
            }
            let to = if sub == static_tok() {
                LC_STATIC
            } else {
                fresh.min(LC_OUTER - 1)
            };
            for k in 0..cls.len() {
                if lt_class_hit(cls, k, sup) || sub >> 62 == 1 && lt_class_hit(cls, k, sub) {
                    cls.set(k, to);
                }
            }
        }
    }

    // Emits origin-subset and store-through facts for an indirect/closure/fn-pointer call typed by
    // signature `sig` using lifetime equivalence classes (`sig_classes` + call-site specializations).
    // Covers arg->dest return ties, `'static` parameter bounds, outer-captured stores into closure
    // environments, and cross-argument stores through `&mut`/interior-mutable parameters.
    fn sig_call(self: &mut Self, t: &ir::Terminator, sig: TypeId, ckey: u64, entry: u32) {
        // Compute signature lifetime equivalence classes and per-parameter slot offsets `at`.
        let bm = self.body().module;
        let sy = *self.owner().ast_of(bm).type_at(sig);
        let mut cls = Vector::<u8>::new();
        let mut fl = Vector::<u8>::new();
        let mut nres: u32 = 0;
        self.owner().p().sig_classes(
            self.owner().ast_of(bm),
            &sy,
            &mut cls,
            &mut fl,
            &mut nres,
            &mut loader::Invariant {},
        );
        switch self.owner().gen_cls.get(&ckey) {
            Some(r) => {
                let st = (*r >> 16) as usize;
                for k in 0..cls.len().min((*r & 0xFFFF) as usize) {
                    cls.set(k, self.owner().gen_cls_pool[st + k]);
                }
            },
            None => {},
        }
        self.call_lt_classes(t.span, &mut cls);
        let np = self.owner().ast_of(bm).sig_len(&sy, false).min(t.args_len);
        let mut at = Vector::<u32>::new();
        let mut p = nres;
        for i in 0..np {
            at.push(p);
            p = p + self.owner().p().lt_count(self.owner().ast_of(bm), self.owner().ast_of(bm).sig_at(&sy, false, i));
        }
        at.push(p);
        // Tie callable and matching argument origins into call destinations.
        for d2 in 0..t.dests_len {
            let dor = self.origin_of_place(self.body().dest_arg((t.dests_start + d2) as usize));
            if dor == BF_NONE {
                continue;
            }
            if t.a != ir::IR_NONE {
                let cop = self.body().operand(t.a);
                if cop.kind == ir::OP_COPY || cop.kind == ir::OP_MOVE {
                    self.subset_d(self.origin_of_place(cop.data), dor, entry, SD_KEEP_SAT);
                }
            }
            for i in 0..np {
                let oi = self.body().operand(self.body().oper_arg((t.args_start + i) as usize));
                if (oi.kind == ir::OP_COPY || oi.kind == ir::OP_MOVE) && lt_meet(
                    &cls,
                    at[i as usize],
                    at[i as usize + 1],
                    &cls,
                    0,
                    nres,
                ) {
                    self.subset_d(self.origin_of_place(oi.data), dor, entry, SD_KEEP_SAT);
                }
            }
        }
        if !self.loans {
            return;
        }
        // Enforce `'static` argument classes (origin 0) and outer-lifetime stores into closure captures.
        for i in 0..np {
            let oi = self.body().operand(self.body().oper_arg((t.args_start + i) as usize));
            if oi.kind != ir::OP_COPY && oi.kind != ir::OP_MOVE {
                continue;
            }
            let s0 = at[i as usize];
            let s1 = at[i as usize + 1];
            let mut st = false;
            let mut whole = false;
            for k in s0..s1 {
                if cls[k as usize] == LC_STATIC {
                    st = true;
                    whole = whole || (fl[k as usize] & LTF_REF) == 0;
                }
            }
            if st {
                let e = ast::pick(whole, SD_KEEP, SD_DEREF);
                self.subset_d(self.origin_of_place(oi.data), 0, entry, sd_then(self.place_edge(oi.data), e));
            }
        }
        let cop = if t.a != ir::IR_NONE {
            self.body().operand(t.a)
        } else {
            ir::Operand { kind: ir::OP_CONST, data: 0, ty: TYPE_NONE }
        };
        let reach = switch self.owner().cap_reach.get(&ckey) {
            Some(r) => *r,
            None => 0u64,
        };
        let cnode = if reach != 0 {
            (ckey & 0xFFFFFFFFu64) as NodeId
        } else {
            NODE_NONE
        };
        if (cop.kind == ir::OP_COPY || cop.kind == ir::OP_MOVE) && !self.behind_raw(cop.data) {
            let tor = self.origin_of_place(cop.data);
            for i in 0..np {
                let oi = self.body().operand(self.body().oper_arg((t.args_start + i) as usize));
                if tor == BF_NONE || oi.kind != ir::OP_COPY && oi.kind != ir::OP_MOVE {
                    continue;
                }
                let aor = self.origin_of_place(oi.data);
                let s0 = at[i as usize];
                let s1 = at[i as usize + 1];
                let mut outer = false;
                for k in s0..s1 {
                    outer = outer || cls[k as usize] >= LC_OUTER;
                }
                if aor == BF_NONE || !outer {
                    continue;
                }
                let mut e = self.place_edge(oi.data);
                let pk = self.owner().ast_of(bm).type_at(self.owner().ast_of(bm).sig_at(&sy, false, i)).kind;
                if (pk == TypeKind::TYPE_REFERENCE || pk == TypeKind::TYPE_SLICE) && cls[s0 as usize] < LC_OUTER {
                    e = sd_then(e, SD_DEREF);
                }
                if cnode == NODE_NONE {
                    self.store(aor, tor, false, entry, e, SD_SAT, true, 0);
                    continue;
                }
                let caps = if i < (reach & 0xFFFF) as u32 {
                    self.owner().cap_reach_pool[(reach >> 16) as usize + i as usize]
                } else {
                    0u64
                };
                if caps == 0 {
                    continue;
                }
                self.stores.push(StoreVia::with_cap(aor, tor, entry, e, SD_SAT, true, 0, cnode, caps));
                if (caps & self.owned_caps(ckey)) == 0 {
                    continue;
                }
                if self.behind(cop.data) {
                    self.stores.push(StoreVia::with_cap(aor, tor, entry, e, SD_KEEP, false, 0, cnode, 0));
                } else {
                    self.subset_d(aor, tor, entry, e);
                }
            }
        }
        // Emit cross-argument stores into `&mut` or interior-mutable reference parameters.
        for j in 0..np {
            let pt = self.owner().ast_of(bm).sig_at(&sy, false, j);
            let py = *self.owner().ast_of(bm).type_at(pt);
            if py.kind != TypeKind::TYPE_REFERENCE {
                continue;
            }
            let mut reach = Vector::<bool>::new();
            reach.push(false);
            if py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                for _ in at[j as usize] + 1..at[j as usize + 1] {
                    reach.push(true);
                }
            } else {
                self.interior_reach(py.as_data.elem, &mut reach);
            }
            let oj = self.body().operand(self.body().oper_arg((t.args_start + j) as usize));
            if oj.kind != ir::OP_COPY && oj.kind != ir::OP_MOVE || self.behind_raw(oj.data) {
                continue;
            }
            let jty = self.place_of(oj.data).ty;
            let y = *self.owner().ast_of(bm).type_at(jty);
            let mut pointee_ty = jty;
            if y.kind == TypeKind::TYPE_REFERENCE {
                pointee_ty = y.as_data.elem;
            }
            if y.kind == TypeKind::TYPE_POINTER || !self.owner().carries(bm, pointee_ty) {
                continue;
            }
            let tor = self.origin_of_place(oj.data);
            if tor == BF_NONE {
                continue;
            }
            let owned = y.kind != TypeKind::TYPE_REFERENCE && !self.behind(oj.data);
            let through = self.type_through(pointee_ty);
            let mut behind = Vector::<u8>::new();
            self.owner().p().lt_walk(
                self.owner().ast_of(bm),
                py.as_data.elem,
                0,
                &mut behind,
                0,
                &mut loader::Invariant {},
            );
            for i in 0..np {
                let oi = self.body().operand(self.body().oper_arg((t.args_start + i) as usize));
                if i == j || oi.kind != ir::OP_COPY && oi.kind != ir::OP_MOVE {
                    continue;
                }
                let aor = self.origin_of_place(oi.data);
                let s0 = at[i as usize];
                let s1 = at[i as usize + 1];
                if aor == BF_NONE || !lt_meet_where(&cls, s0, s1, at[j as usize], &reach) {
                    continue;
                }
                let mut e = self.place_edge(oi.data);
                let it = self.owner().ast_of(bm).type_at(self.owner().ast_of(bm).sig_at(&sy, false, i)).kind;
                if it == TypeKind::TYPE_REFERENCE && !lt_meet_where(&cls, s0, s0 + 1, at[j as usize], &reach) {
                    e = sd_then(e, SD_DEREF);
                }
                let mut te = SD_KEEP;
                for k in 0..behind.len() {
                    let pk = at[j as usize] + 1 + k as u32;
                    if (behind[k] & LTF_BEHIND) != 0 && pk as usize < cls.len() && cls[pk as usize] >= LC_GROUP && lt_meet(
                        &cls,
                        s0,
                        s1,
                        &cls,
                        pk,
                        pk + 1,
                    ) {
                        te = SD_SAT;
                    }
                }
                let more = self.sig_store_more(&cls, at[j as usize] + 1, py.as_data.elem, s0, s1);
                self.store(aor, tor, owned, entry, e, te, through, more);
            }
        }
    }

    fn owned_caps(self: &mut Self, ckey: u64) u64 {
        let m = (ckey >> 32) as ModuleId;
        let c = (ckey & 0xFFFFFFFFu64) as NodeId;
        let by_ptr = switch self.owner().ast_of(m).closure_fact_ref(c) {
            Some(cf) => cf.mut_caps | cf.ref_caps,
            None => 0u64,
        };
        let caps = self.owner().ast_of(m).ext(c).closure.captures;
        let mut r: u64 = 0;
        for k in 0..caps.len.min(64) {
            let ty = self.owner().ast_of(m).type_of(self.owner().ast_of(m).list(caps)[k as usize]);
            if (by_ptr >> k as u64 & 1u64) == 0 && self.owner().owns(self.body().owner, m, ty) {
                r = r | 1u64 << k as u64;
            }
        }
        return r;
    }

    fn sig_store_more(self: &Self, cls: &Vector<u8>, p0: u32, pt0: TypeId, s0: u32, s1: u32) u8 {
        let bm = self.body().module;
        let mut n: u8 = 0;
        let mut pt = pt0;
        let mut p = p0;
        while n < 255 {
            let y = *self.owner().ast_of(bm).type_at(pt);
            if y.kind != TypeKind::TYPE_REFERENCE || y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                break;
            }
            let inner = self.owner().p().lt_count(self.owner().ast_of(bm), y.as_data.elem);
            if !lt_meet(cls, s0, s1, cls, p + 1, p + 1 + inner) {
                break;
            }
            n += 1;
            p = p + 1;
            pt = y.as_data.elem;
        }
        return n;
    }

    fn interior_reach(self: &mut Self, pt: TypeId, reach: &mut Vector<bool>) {
        let bm = self.body().module;
        let y = *self.owner().ast_of(bm).type_at(pt);
        if y.kind != TypeKind::TYPE_INSTANCE {
            for _ in 0..self.owner().p().lt_count(self.owner().ast_of(bm), pt) {
                reach.push(false);
            }
            return;
        }
        let it = *self.owner().ast_of(bm).instance(y.as_data.inst);
        let mask = self.owner().interior_mask(it.module, it.decl, 0);
        for _ in 0..self.owner().p().decl_nlt(self.owner().ast_of(bm), it.module, it.decl) {
            reach.push(mask != 0);
        }
        for i in 0..it.n {
            let c = self.owner().p().lt_count(self.owner().ast_of(bm), it.args[i as usize]);
            for _ in 0..c {
                reach.push(i < 64 && (mask >> i as u64 & 1u64) != 0);
            }
        }
    }

    fn call_term(self: &Self, t0: ir::Terminator) ir::Terminator {
        let mut t = t0;
        if t.kind != ir::TM_CALL || t.callee.node != NODE_NONE || t.a == ir::IR_NONE {
            return t;
        }
        let y = *self.owner().ast_of(self.body().module).type_at(self.body().operand(t.a).ty);
        if y.kind == TypeKind::TYPE_FUNCTION && !y.fn_sig() && self.owner().ast_of(y.module).at_const(y.as_data.decl).kind == NodeKind::NODE_FUNCTION {
            t.callee = DefId { module: y.module, node: y.as_data.decl };
        }
        return t;
    }

    fn arg_kinds(self: &mut Self, callee: DefId, n: u32, out: &mut Vector<u8>) {
        out.clear();
        out.resize_default(n as usize);
        if callee.node == NODE_NONE {
            return;
        }
        let kkey = skey_mix(0, callee.module as u64 << 32 | callee.node as u64);
        let mut hit = false;
        let mut range: u64 = 0;
        switch self.owner().kinds_memo.get(&kkey) {
            Some(v) => {
                hit = true;
                range = *v;
            },
            _ => {},
        }
        if hit {
            let kst = (range >> 16) as usize;
            let kl = (range & 0xFFFF) as u32;
            let lim2 = n.min(kl);
            for i in 0..lim2 {
                out.set(i as usize, self.owner().kinds_pool[kst + i as usize]);
            }
            return;
        }
        let mut tys = replace(&mut self.owner().sc_tys, Vector::<TypeId>::new());
        tys.truncate(0);
        {
            let a = self.owner().ast_of(callee.module);
            let nd = a.at_const(callee.node);
            if nd.kind != NodeKind::NODE_FUNCTION {
                self.owner().sc_tys = tys;
                return;
            }
            let ps = a.ext(callee.node).function.params;
            for i in 0..ps.len {
                let pid = a.list(ps)[i as usize];
                tys.push(a.type_of(pid));
            }
        }
        let cm = callee.module;
        let kst2 = self.owner().kinds_pool.len();
        for i in 0..tys.len() {
            let t = tys[i];
            let mut k: u8 = 0;
            if t != TYPE_NONE {
                let y = *self.owner().ast_of(cm).type_at(t);
                if y.kind == TypeKind::TYPE_REFERENCE {
                    k = 1;
                    if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                        k = 2;
                    }
                } else if y.kind == TypeKind::TYPE_POINTER {
                    k = 3;
                }
            }
            self.owner().kinds_pool.push(k);
            if i as u32 < n {
                out.set(i, k);
            }
        }
        self.owner().kinds_memo.insert(kkey, kst2 as u64 << 16 | tys.len() as u64);
        self.owner().sc_tys = tys;
    }

    fn stores_borrows(self: &mut Self, mid: ModuleId, ty: TypeId) bool {
        if ty == TYPE_NONE {
            return false;
        }
        let y = *self.owner().ast_of(mid).type_at(ty);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return self.owner().ast_of(y.module).lifetimes_of(y.as_data.decl).len != 0;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.owner().ast_of(mid).instance(y.as_data.inst);
            if self.owner().ast_of(it.module).lifetimes_of(it.decl).len != 0 {
                return true;
            }
            for k in 0..it.n {
                let arg = it.args[k as usize];
                if self.owner().carries(mid, arg) {
                    return true;
                }
            }
        }
        return false;
    }

    fn lt_tokens(self: &mut Self, m: ModuleId, tyn: NodeId, out: &mut Vector<u64>, depth: i32) {
        if tyn == NODE_NONE || depth > 6 {
            return;
        }
        let key = skey_mix(0, m as u64 << 32 | tyn as u64);
        let mut hit = false;
        let mut range: u64 = 0;
        switch self.owner().tok_memo.get(&key) {
            Some(v) => {
                hit = true;
                range = *v;
            },
            _ => {},
        }
        if hit {
            let tst = (range >> 16) as usize;
            for i in 0..range & 0xFFFF {
                let tv = self.owner().tok_pool[tst + i as usize];
                out.push(tv);
            }
            return;
        }
        let mark = out.len();
        self.lt_tokens_walk(m, tyn, out, depth);
        let start = self.owner().tok_pool.len();
        for i in mark..out.len() {
            let tv = out[i];
            self.owner().tok_pool.push(tv);
        }
        self.owner().tok_memo.insert(key, start as u64 << 16 | (out.len() - mark) as u64);
    }

    fn bound_tokens(self: &mut Self, m: ModuleId, bs: NodeList, out: &mut Vector<u64>, depth: i32) {
        for i in 0..bs.len {
            let b = self.owner().ast_of(m).list(bs)[i as usize];
            if self.owner().ast_of(m).at_const(b).kind == NodeKind::NODE_FUNCTION_TYPE {
                self.fn_type_tokens(m, b, out, depth, true);
                continue;
            }
            if self.owner().ast_of(m).at_const(b).kind != NodeKind::NODE_TYPE_PATH {
                continue;
            }
            let args = self.owner().ast_of(m).at_const(b).as_data.type_path.args;
            for j in 0..args.len {
                let aid = self.owner().ast_of(m).list(args)[j as usize];
                if self.owner().ast_of(m).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                    self.lt_name_token(m, aid, out);
                } else {
                    self.lt_tokens(m, aid, out, depth + 1);
                }
            }
        }
    }

    fn fn_type_tokens(self: &mut Self, m: ModuleId, fnn: NodeId, out: &mut Vector<u64>, depth: i32, params: bool) {
        let ft = self.owner().ast_of(m).at_const(fnn).as_fn_type();
        let mark = out.len();
        let first = if params {
            0u32
        } else {
            ft.params.len
        };
        for i in first..ft.params.len + ft.returns.len {
            let a = self.owner().ast_of(m);
            let sl = if i < ft.params.len {
                a.list(ft.params)[i as usize]
            } else {
                a.list(ft.returns)[(i - ft.params.len) as usize]
            };
            let tn = a.slot_type_node(sl);
            self.lt_tokens(m, tn, out, depth + 1);
        }
        let bound = self.owner().ast_of(m).lifetimes_of(fnn);
        let mut k = mark;
        for j in mark..out.len() {
            let tv = out[j];
            let mut own = false;
            for q in 0..bound.len {
                own = own || self.owner().lt_tok(m, self.owner().ast_of(m).list(bound)[q as usize]) == tv;
            }
            if !own {
                out.set(k, tv);
                k += 1;
            }
        }
        out.truncate(k);
    }

    fn lt_tokens_walk(self: &mut Self, m: ModuleId, tyn0: NodeId, out: &mut Vector<u64>, depth: i32) {
        let tyn = self.unself(m, tyn0);
        let mut k = NodeKind::NODE_NONE_KIND;
        let mut lt = NODE_NONE;
        let mut lts = false;
        let mut inner = NODE_NONE;
        let mut args = NodeList { start: 0, len: 0 };
        {
            let a = self.owner().ast_of(m);
            let node = a.at_const(tyn);
            k = node.kind;
            lts = node.has_lt_slot();
            if lts {
                lt = node.as_data.indirect_type.lifetime;
                inner = node.as_data.indirect_type.ty;
            } else if k == NodeKind::NODE_ARRAY_TYPE {
                inner = node.as_data.array_type.element;
            } else if k == NodeKind::NODE_TYPE_PATH {
                args = a.at_const(tyn).as_data.type_path.args;
            } else if k == NodeKind::NODE_TUPLE_TYPE {
                args = node.as_data.array_literal.elements;
            }
        }
        if k == NodeKind::NODE_TUPLE_TYPE {
            for i in 0..args.len {
                self.lt_tokens(m, self.owner().ast_of(m).list(args)[i as usize], out, depth + 1);
            }
            return;
        }
        if k == NodeKind::NODE_LIFETIME || k == NodeKind::NODE_GENERIC_PARAM {
            self.lt_name_token(m, tyn, out);
            return;
        }
        if lts {
            self.lt_name_token(m, lt, out);
            self.lt_tokens(m, inner, out, depth + 1);
            return;
        }
        if k == NodeKind::NODE_ARRAY_TYPE {
            self.lt_tokens(m, inner, out, depth + 1);
            return;
        }
        if k == NodeKind::NODE_TYPE_PATH {
            let d = self.owner().ast_of(m).path_def(tyn);
            let dk = if d.node != NODE_NONE {
                self.owner().ast_of(d.module).at_const(d.node).kind
            } else {
                NodeKind::NODE_NONE_KIND
            };
            if dk == NodeKind::NODE_GENERIC_PARAM {
                out.push(d.module as u64 << 32 | d.node as u64);
                let bs = self.owner().ast_of(d.module).ext(d.node).generic_param.bounds;
                self.bound_tokens(d.module, bs, out, depth);
                let nw = self.owner().ast_of(d.module).where_bounds.len();
                for w in 0..nw {
                    if self.owner().ast_of(d.module).where_scope(w, d.node, NODE_NONE) == WHERE_OWN {
                        let pred = self.owner().ast_of(d.module).where_bounds.at(w).pred;
                        let pbs = self.owner().ast_of(d.module).at_const(pred).as_data.where_predicate.bounds;
                        self.bound_tokens(d.module, pbs, out, depth);
                    }
                }
            } else if dk == NodeKind::NODE_INTERFACE {
                let ia = self.owner().ast_of(d.module);
                let lts = ia.lifetimes_of(d.node);
                for i in 0..lts.len {
                    self.lt_name_token(d.module, self.owner().ast_of(d.module).list(lts)[i as usize], out);
                }
                let gs = self.owner().ast_of(d.module).ext(d.node).interface_def.generics;
                for i in 0..gs.len {
                    out.push(d.module as u64 << 32 | self.owner().ast_of(d.module).list(gs)[i as usize] as u64);
                }
            }
            for i in 0..args.len {
                let aid = self.owner().ast_of(m).list(args)[i as usize];
                if self.owner().ast_of(m).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                    self.lt_name_token(m, aid, out);
                } else {
                    self.lt_tokens(m, aid, out, depth + 1);
                }
            }
        }
    }

    fn behind_range(self: &mut Self, m: ModuleId, tyn: NodeId, ret: bool) u64 {
        let key = skey_mix(0, m as u64 << 32 | tyn as u64);
        switch self.owner().beh_memo.get(&key) {
            Some(v) => {
                return *v;
            },
            _ => {},
        }
        let mut pool = replace(&mut self.owner().tok_pool, Vector::<u64>::new());
        let start = pool.len();
        if ret {
            let rets = self.owner().ast_of(m).ext(tyn).function.returns;
            for r in 0..rets.len {
                let a = self.owner().ast_of(m);
                let rn = a.slot_type_node(a.list(rets)[r as usize]);
                self.tok_walk(m, rn, false, 0, &mut pool, 0);
            }
        } else {
            self.tok_walk(m, tyn, false, 0, &mut pool, 0);
        }
        let r = start as u64 << 16 | (pool.len() - start) as u64;
        self.owner().tok_pool = pool;
        self.owner().beh_memo.insert(key, r);
        return r;
    }

    const fn range_has(self: &Self, r: u64, tk: u64) bool {
        let st = (r >> 16) as usize;
        for i in 0..r & 0xFFFF {
            if self.owner().tok_pool[st + i as usize] == tk {
                return true;
            }
        }
        return false;
    }

    const fn range_meets(self: &Self, r: u64, toks: &Vector<u64>) bool {
        let st = (r >> 16) as usize;
        for i in 0..r & 0xFFFF {
            if toks.contains(&self.owner().tok_pool[st + i as usize]) {
                return true;
            }
        }
        return false;
    }

    const fn is_self_path(self: &Self, m: ModuleId, tyn: NodeId) bool {
        let a = self.owner().ast_of(m);
        let parts = a.at_const(tyn).as_data.type_path.parts;
        return parts.len == 1 && self.owner().span_text_is(m, a.at_const(a.list(parts)[0]).as_data.name.text, "Self");
    }

    fn tok_walk(self: &mut Self, m: ModuleId, tyn0: NodeId, own: bool, param: u32, out: &mut Vector<u64>, depth: i32) {
        if tyn0 == NODE_NONE {
            return;
        }
        if depth > 6 {
            if own {
                self.lt_tokens(m, tyn0, out, 0);
            }
            return;
        }
        let tyn = self.unself(m, tyn0);
        let n = *self.owner().ast_of(m).at_const(tyn);
        if n.has_lt_slot() {
            if own || param != 0 {
                let tk = self.owner().lt_tok(m, n.as_data.indirect_type.lifetime);
                out.push(ast::pick(tk == 0, ELIDED_TOK, tk));
            }
            if !own || param != 0 {
                let next = if own {
                    param - 1
                } else {
                    1u32
                };
                self.tok_walk(m, n.as_data.indirect_type.ty, own, next, out, depth + 1);
            }
            return;
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            self.tok_walk(m, n.as_data.array_type.element, own, param, out, depth + 1);
            return;
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                self.tok_walk(m, self.owner().ast_of(m).list(es)[i as usize], own, param, out, depth + 1);
            }
            return;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            if own {
                self.lt_tokens(m, tyn, out, depth);
            }
            return;
        }
        let d = self.owner().ast_of(m).path_def(tyn);
        if d.node == NODE_NONE {
            return;
        }
        let dk = self.owner().ast_of(d.module).at_const(d.node).kind;
        if dk == NodeKind::NODE_GENERIC_PARAM || own && dk == NodeKind::NODE_INTERFACE {
            if own {
                self.lt_tokens(m, tyn, out, depth);
            } else if param != 0 {
                out.push(d.module as u64 << 32 | d.node as u64);
            }
            return;
        }
        let args = self.owner().ast_of(m).at_const(tyn).as_data.type_path.args;
        let nlt = self.owner().ast_of(d.module).lifetimes_of(d.node).len;
        let sl = self.owner().slice;
        let sm = self.owner().slice_mut;
        let view = d.module == sl.module && d.node == sl.node || d.module == sm.module && d.node == sm.node;
        let inner = ast::pick(param != 0 || nlt != 0, 1u32, 0u32);
        let mut named: u32 = 0;
        for i in 0..args.len {
            let aid = self.owner().ast_of(m).list(args)[i as usize];
            if self.owner().ast_of(m).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                let tk = self.owner().lt_tok(m, aid);
                if tk != 0 {
                    named += 1;
                    out.push(tk);
                }
            } else if !own {
                self.tok_walk(m, aid, false, inner, out, depth + 1);
            } else if !view {
                self.tok_walk(m, aid, true, param, out, depth + 1);
            } else if param != 0 {
                self.tok_walk(m, aid, true, param - 1, out, depth + 1);
            }
        }
        if named < nlt && !self.is_self_path(m, tyn) {
            out.push(ELIDED_TOK);
        }
    }

    fn own_range(self: &mut Self, m: ModuleId, tyn: NodeId, refs: u32) u64 {
        let key = skey_mix(skey_mix(0, m as u64 << 32 | tyn as u64), 1 + refs as u64);
        switch self.owner().beh_memo.get(&key) {
            Some(v) => {
                return *v;
            },
            _ => {},
        }
        let mut own = Vector::<u64>::new();
        self.tok_walk(m, tyn, true, refs, &mut own, 0);
        let start = self.owner().tok_pool.len();
        for i in 0..own.len() {
            self.owner().tok_pool.push(own[i]);
        }
        let r = start as u64 << 16 | own.len() as u64;
        self.owner().beh_memo.insert(key, r);
        return r;
    }

    fn own_ties(self: &mut Self, cm: ModuleId, ptn: NodeId, toks: &Vector<u64>, elided: bool, refs: u32) bool {
        let r = self.own_range(cm, ptn, refs);
        if elided && self.range_has(r, ELIDED_TOK) {
            return true;
        }
        if (self.rel & 0xFFFF) == 0 {
            return self.range_meets(r, toks);
        }
        let mut ts = Vector::<u64>::new();
        let st = (r >> 16) as usize;
        for i in 0..(r & 0xFFFF) as usize {
            ts.push(self.owner().tok_pool[st + i]);
        }
        self.owner().rel_widen(self.rel, false, &mut ts);
        return tokens_meet(&ts, toks);
    }

    fn tie_depth(self: &mut Self, cm: ModuleId, ptn: NodeId, toks: &Vector<u64>, elided: bool) u32 {
        if self.own_ties(cm, ptn, toks, elided, 0) {
            return 0;
        }
        if self.own_ties(cm, ptn, toks, elided, 1) {
            return 1;
        }
        return 2;
    }

    fn ref_deep(self: &Self, cm: ModuleId, ptyn: &Vector<NodeId>, rbeh: u64, i: u32) bool {
        if i as usize >= ptyn.len() {
            return true;
        }
        let pn = self.owner().ast_of(cm).at_const(ptyn[i as usize]);
        if !pn.is_ref_type() {
            return true;
        }
        let tk = self.owner().lt_tok(cm, pn.as_data.indirect_type.lifetime);
        if tk == 0 {
            return self.range_has(rbeh, ELIDED_TOK);
        }
        if (self.rel & 0xFFFF) == 0 {
            return self.range_has(rbeh, tk);
        }
        let mut ts = Vector::<u64>::new();
        ts.push(tk);
        self.owner().rel_widen(self.rel, false, &mut ts);
        return self.range_meets(rbeh, &ts);
    }

    fn tie_edge(
        self: &mut Self,
        cm: ModuleId,
        ptyn: &Vector<NodeId>,
        rbeh: u64,
        rtok: &Vector<u64>,
        pid: ir::PlaceId,
        k: u8,
        i: u32,
        lvl: bool,
        picked: bool,
        by_tok: bool,
        relided: bool,
    ) u8 {
        let e = self.place_edge(pid);
        let ty = self.place_of(pid).ty;
        let mut yk = TypeKind::TYPE_ERROR;
        if ty != TYPE_NONE {
            yk = self.ref_kind(self.body().module, ty);
        }
        if i as usize >= ptyn.len() {
            return sd_then(e, SD_SAT);
        }
        let ptn = ptyn[i as usize];
        let pn = *self.owner().ast_of(cm).at_const(ptn);
        if k != 0 && yk != TypeKind::TYPE_POINTER && (pn.is_ref_type() || yk == TypeKind::TYPE_REFERENCE) {
            let mut r = ast::pick(self.ref_deep(cm, ptyn, rbeh, i), SD_SAT, SD_KEEP);
            if !lvl && !pn.is_ref_type() {
                r = sd_then(SD_DEREF, self.tie_lift(cm, ptn, rbeh, picked, 1));
            } else if !lvl {
                let d = if by_tok {
                    self.tie_depth(cm, pn.as_data.indirect_type.ty, rtok, picked && relided)
                } else {
                    0u32
                };
                r = sd_then(sd_sink(1 + d), self.tie_lift(cm, pn.as_data.indirect_type.ty, rbeh, picked, d));
            }
            if yk == TypeKind::TYPE_REFERENCE {
                return sd_then(e, r);
            }
            return sd_then(e, sd_then(SD_REF, r));
        }
        if k != 0 && yk != TypeKind::TYPE_POINTER {
            if lvl {
                return sd_then(e, SD_SAT);
            }
            return e;
        }
        let mut d = if by_tok && k == 0 {
            self.tie_depth(cm, ptn, rtok, picked && relided)
        } else {
            0u32
        };
        if d == 0 && by_tok && k == 0 && self.closure_result_tie(cm, ptn, rtok, ty) {
            d = 1;
        }
        return sd_then(e, sd_then(sd_sink(d), self.tie_lift(cm, ptn, rbeh, picked, d)));
    }

    fn fn_bounded_param(self: &Self, cm: ModuleId, ptn: NodeId, out_d: &mut DefId) bool {
        if self.owner().ast_of(cm).at_const(ptn).kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let d = self.owner().ast_of(cm).path_def(ptn);
        if d.node == NODE_NONE || self.owner().ast_of(d.module).at_const(d.node).kind != NodeKind::NODE_GENERIC_PARAM {
            return false;
        }
        let bs = self.owner().ast_of(d.module).ext(d.node).generic_param.bounds;
        if bs.len == 0 {
            return false;
        }
        for i in 0..bs.len {
            let b = self.owner().ast_of(d.module).list(bs)[i as usize];
            if self.owner().ast_of(d.module).at_const(b).kind != NodeKind::NODE_FUNCTION_TYPE {
                return false;
            }
        }
        let nw = self.owner().ast_of(d.module).where_bounds.len();
        for w in 0..nw {
            if self.owner().ast_of(d.module).where_scope(w, d.node, NODE_NONE) == WHERE_OWN {
                return false;
            }
        }
        *out_d = d;
        return true;
    }

    fn callable_out_tokens(self: &mut Self, cm: ModuleId, ptn: NodeId, ty: TypeId, out: &mut Vector<u64>) bool {
        let mut d = DefId { module: 0, node: NODE_NONE };
        if ty == TYPE_NONE || !self.closure_ty(ty) || !self.fn_bounded_param(cm, ptn, &mut d) {
            return false;
        }
        let bs = self.owner().ast_of(d.module).ext(d.node).generic_param.bounds;
        let y = *self.owner().ast_of(self.body().module).type_at(ty);
        if y.module != self.body().module {
            return false;
        }
        let ps = self.owner().ast_of(y.module).ext(y.as_data.decl).closure.params;
        for i in 0..ps.len {
            let pt = self.owner().ast_of(y.module).type_of(self.owner().ast_of(y.module).list(ps)[i as usize]);
            if pt == TYPE_NONE || self.takes_store(pt) {
                return false;
            }
        }
        out.push(d.module as u64 << 32 | d.node as u64);
        for i in 0..bs.len {
            let b = self.owner().ast_of(d.module).list(bs)[i as usize];
            self.fn_type_tokens(d.module, b, out, 0, false);
        }
        return true;
    }

    fn takes_store(self: &mut Self, pt: TypeId) bool {
        let m = self.body().module;
        let y = *self.owner().ast_of(m).type_at(pt);
        if y.kind == TypeKind::TYPE_POINTER {
            return true;
        }
        if y.kind == TypeKind::TYPE_REFERENCE {
            if !self.owner().carries(m, y.as_data.elem) {
                return false;
            }
            return y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 || self.reaches_cell(y.as_data.elem, 0);
        }
        return self.owner().carries(m, pt) && (self.holds_mut(pt, 0) || self.reaches_cell(pt, 0));
    }

    fn reaches_cell(self: &mut Self, ty: TypeId, depth: i32) bool {
        if ty == TYPE_NONE || depth > 6 {
            return true;
        }
        let m = self.body().module;
        let y = *self.owner().ast_of(m).type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            return self.reaches_cell(y.as_data.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.reaches_cell(y.as_data.arr.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_BUILTIN || y.fn_sig() {
            return false;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return self.owner().decl_has_cell(y.module, y.as_data.decl, 0);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return true;
        }
        let it = *self.owner().ast_of(m).instance(y.as_data.inst);
        if self.owner().decl_has_cell(it.module, it.decl, 0) {
            return true;
        }
        for k in 0..it.n {
            if self.reaches_cell(it.args[k as usize], depth + 1) {
                return true;
            }
        }
        return false;
    }

    fn closure_result_tie(self: &mut Self, cm: ModuleId, ptn: NodeId, rtok: &Vector<u64>, ty: TypeId) bool {
        if ty == TYPE_NONE || !self.closure_ty(ty) {
            return false;
        }
        let y = *self.owner().ast_of(self.body().module).type_at(ty);
        let deep = switch self.owner().res_deep.get(&(y.module as u64 << 32 | y.as_data.decl as u64)) {
            Some(v) => *v,
            None => false,
        };
        let mut d = DefId { module: 0, node: NODE_NONE };
        if !deep || !self.fn_bounded_param(cm, ptn, &mut d) {
            return false;
        }
        return !rtok.contains(&(d.module as u64 << 32 | d.node as u64));
    }

    fn tie_lift(self: &mut Self, cm: ModuleId, ptn: NodeId, rbeh: u64, picked: bool, d: u32) u8 {
        if (rbeh & 0xFFFF) == 0 {
            return SD_KEEP;
        }
        let elided = picked && self.range_has(rbeh, ELIDED_TOK);
        let mut toks = replace(&mut self.owner().sc_tok_b, Vector::<u64>::new());
        toks.truncate(0);
        let st = (rbeh >> 16) as usize;
        for i in 0..(rbeh & 0xFFFF) as usize {
            toks.push(self.owner().tok_pool[st + i]);
        }
        let mut r = SD_KEEP;
        for j in 0..d + 2 {
            if self.own_ties(cm, ptn, &toks, elided, j) {
                r = ast::pick(j <= d, SD_SAT, SD_KEEP_SAT);
                break;
            }
        }
        self.owner().sc_tok_b = toks;
        return r;
    }

    fn store_arg_edge(self: &mut Self, cm: ModuleId, pid: ir::PlaceId, k: u8, ptn: NodeId, jtok: &Vector<u64>) u8 {
        let e = self.place_edge(pid);
        let ty = self.place_of(pid).ty;
        let mut yk = TypeKind::TYPE_ERROR;
        if ty != TYPE_NONE {
            yk = self.ref_kind(self.body().module, ty);
        }
        let pn = *self.owner().ast_of(cm).at_const(ptn);
        if k == 0 {
            return sd_then(e, sd_sink(self.tie_depth(cm, ptn, jtok, false)));
        }
        if yk == TypeKind::TYPE_POINTER || !pn.is_ref_type() {
            return e;
        }
        let tk = self.owner().lt_tok(cm, pn.as_data.indirect_type.lifetime);
        let r = if tk != 0 && jtok.contains(&tk) {
            SD_KEEP
        } else {
            sd_sink(1 + self.tie_depth(cm, pn.as_data.indirect_type.ty, jtok, false))
        };
        if yk == TypeKind::TYPE_REFERENCE {
            return sd_then(e, r);
        }
        return sd_then(e, sd_then(SD_REF, r));
    }

    fn store_target_edge(self: &mut Self, cm: ModuleId, ptn: NodeId, itok: &Vector<u64>) u8 {
        let pn = *self.owner().ast_of(cm).at_const(ptn);
        if !pn.is_ref_type() {
            return SD_SAT;
        }
        if self.range_meets(self.behind_range(cm, pn.as_data.indirect_type.ty, false), itok) {
            return SD_SAT;
        }
        return SD_KEEP;
    }

    fn lt_name_token(self: &mut Self, m: ModuleId, lt: NodeId, out: &mut Vector<u64>) {
        let tk = self.owner().lt_tok(m, lt);
        if tk != 0 {
            out.push(tk);
        }
    }

    fn arg_tokens(self: &mut Self, cm: ModuleId, place: ir::PlaceId, kind: u8, ptn: NodeId, out: &mut Vector<u64>) {
        let oty = self.place_of(place).ty;
        let mut pointee_carries = false;
        if oty != TYPE_NONE {
            let ya = *self.owner().ast_of(self.body().module).type_at(oty);
            if ya.kind == TypeKind::TYPE_REFERENCE {
                pointee_carries = self.owner().carries(self.body().module, ya.as_data.elem);
            }
        }
        let a = self.owner().ast_of(cm);
        if (kind == 1 || kind == 2) && !pointee_carries && a.at_const(ptn).is_ref_type() {
            self.lt_name_token(cm, a.at_const(ptn).as_data.indirect_type.lifetime, out);
        } else {
            self.lt_tokens(cm, ptn, out, 0);
        }
    }

    fn reborrow_ties(
        self: &Self,
        cm: ModuleId,
        ptyn: &Vector<NodeId>,
        rtok: &Vector<u64>,
        i: u32,
        ref_self: bool,
        nborrowing: u32,
        bidx: u32,
        relided: bool,
    ) bool {
        if i as usize >= ptyn.len() {
            return true;
        }
        let pn = self.owner().ast_of(cm).at_const(ptyn[i as usize]);
        if !pn.is_ref_type() {
            return true;
        }
        let tk = self.owner().lt_tok(cm, pn.as_data.indirect_type.lifetime);
        if tk != 0 {
            return rtok.contains(&tk);
        }
        if !relided {
            return false;
        }
        if ref_self {
            return i == 0;
        }
        return nborrowing == 1 && i == bidx;
    }

    fn has_elided_lt(self: &Self, m: ModuleId, tyn: NodeId, depth: i32) bool {
        if tyn == NODE_NONE || depth > 6 {
            return false;
        }
        let a = self.owner().ast_of(m);
        let n = a.at_const(tyn);
        if n.has_lt_slot() {
            let sp = self.lt_name(m, n.as_data.indirect_type.lifetime);
            return sp.end <= sp.start || self.has_elided_lt(m, n.as_data.indirect_type.ty, depth + 1);
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.has_elided_lt(m, n.as_data.array_type.element, depth + 1);
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                if self.has_elided_lt(m, a.list(es)[i as usize], depth + 1) {
                    return true;
                }
            }
            return false;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let tp = a.at_const(tyn).as_data.type_path;
        if self.is_self_path(m, tyn) {
            return false;
        }
        let mut nlt: u32 = 0;
        for i in 0..tp.args.len {
            let aid = a.list(tp.args)[i as usize];
            if a.at_const(aid).kind == NodeKind::NODE_LIFETIME {
                let sp = self.lt_name(m, aid);
                if sp.end > sp.start {
                    nlt += 1;
                }
            } else if self.has_elided_lt(m, aid, depth + 1) {
                return true;
            }
        }
        let d = a.path_def(tyn);
        return d.node != NODE_NONE && self.owner().ast_of(d.module).lifetimes_of(d.node).len > nlt;
    }

    fn enter_callee(self: &mut Self, callee: DefId) {
        self.ext = NODE_NONE;
        if callee.node == NODE_NONE {
            return;
        }
        let a = self.owner().ast_of(callee.module);
        let c = a.container_of(callee.node);
        if c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_EXTEND {
            self.ext = c;
            self.ext_mod = callee.module;
        }
    }

    const fn unself(self: &Self, m: ModuleId, tyn: NodeId) NodeId {
        if self.ext == NODE_NONE || m != self.ext_mod {
            return tyn;
        }
        let a = self.owner().ast_of(m);
        let n = a.at_const(tyn);
        if n.kind != NodeKind::NODE_TYPE_PATH || !self.is_self_path(m, tyn) {
            return tyn;
        }
        let tt = a.ext(self.ext).extend_def.target_type;
        if tt == NODE_NONE {
            return tyn;
        }
        return tt;
    }

    fn call_sig(self: &mut Self, callee: DefId) CallSig {
        let mut cs = CallSig { fl: 0, rel: 0, rbeh: 0, rtok: 0, lts: 0 };
        if callee.node == NODE_NONE {
            return cs;
        }
        let key = skey_mix(0, callee.module as u64 << 32 | callee.node as u64);
        switch self.owner().call_sigs.get(&key) {
            Some(v) => {
                return *v;
            },
            _ => {},
        }
        let ext0 = self.ext;
        let em0 = self.ext_mod;
        self.enter_callee(callee);
        cs.rel = self.owner().callee_rel(callee);
        let mut stat = replace(&mut self.owner().sc_stat, Vector::<u64>::new());
        self.owner().rel_static(cs.rel, &mut stat);
        cs.fl = 4;
        let mut pn = tok::Span { start: 0, end: 0 };
        let mut fn0 = tok::Span { start: 0, end: 0 };
        let mut rets = NodeList { start: 0, len: 0 };
        let mut ps = NodeList { start: 0, len: 0 };
        let mut isfn = false;
        {
            let a = self.owner().ast_of(callee.module);
            let nd = a.at_const(callee.node);
            if nd.kind == NodeKind::NODE_FUNCTION {
                isfn = true;
                fn0 = a.at_const(a.ext_name(callee.node)).as_data.name.text;
                if a.ext(callee.node).function.params.len != 0 {
                    let p0 = a.list(a.ext(callee.node).function.params)[0];
                    pn = a.at_const(a.at_const(p0).as_data.parameter.name).as_data.name.text;
                }
                rets = a.ext(callee.node).function.returns;
                for r in 0..rets.len {
                    if self.has_elided_lt(callee.module, a.slot_type_node(a.list(rets)[r as usize]), 0) {
                        cs.fl = cs.fl | 8;
                    }
                }
                ps = a.ext(callee.node).function.params;
                for i in 0..ps.len.min(STATIC_PARAMS_MAX) {
                    let ptn = a.at_const(a.list(ps)[i as usize]).as_data.parameter.ty;
                    cs.fl = cs.fl | self.static_kind(callee.module, ptn, &stat) as u64 << (8 + 2 * i) as u64;
                }
            }
        }
        self.owner().sc_stat = stat;
        if pn.end > pn.start && self.owner().span_text_is(callee.module, pn, "self") {
            cs.fl = cs.fl | 1;
        }
        if fn0.end > fn0.start && self.owner().span_text_is(callee.module, fn0, "free") {
            cs.fl = cs.fl | 2;
        }
        if isfn {
            cs.rbeh = self.behind_range(callee.module, callee.node, true);
        }
        let mut rt = replace(&mut self.owner().sc_tok_r, Vector::<u64>::new());
        rt.truncate(0);
        for r in 0..rets.len {
            let ca = self.owner().ast_of(callee.module);
            let rn = ca.slot_type_node(ca.list(rets)[r as usize]);
            self.lt_tokens(callee.module, rn, &mut rt, 0);
        }
        let start = self.owner().tok_pool.len();
        for i in 0..rt.len() {
            self.owner().tok_pool.push(rt[i]);
        }
        cs.rtok = start as u64 << 16 | rt.len() as u64;
        self.owner().sc_tok_r = rt;
        for i in 0..ps.len.min(64) {
            let ptn = self.owner().ast_of(callee.module).at_const(
                self.owner().ast_of(callee.module).list(ps)[i as usize],
            ).as_data.parameter.ty;
            if self.sig_lt(callee.module, ptn) {
                cs.lts = cs.lts | 1u64 << i as u64;
            }
        }
        self.ext = ext0;
        self.ext_mod = em0;
        self.owner().call_sigs.insert(key, cs);
        return cs;
    }

    fn sig_lt(self: &mut Self, m: ModuleId, ptn: NodeId) bool {
        if self.has_elided_lt(m, ptn, 0) {
            return true;
        }
        let mut ptok = replace(&mut self.owner().sc_tok_b, Vector::<u64>::new());
        ptok.truncate(0);
        self.lt_tokens(m, ptn, &mut ptok, 0);
        let mut lt = false;
        for k in 0..ptok.len() {
            if ptok[k] >> 63 != 0 {
                lt = true;
            }
        }
        self.owner().sc_tok_b = ptok;
        return lt;
    }

    fn static_kind(self: &Self, m: ModuleId, ptn: NodeId, stat: &Vector<u64>) u8 {
        if ptn == NODE_NONE {
            return 0;
        }
        let n = self.owner().ast_of(m).at_const(ptn);
        if n.has_lt_slot() {
            if stat.contains(&self.owner().lt_tok(m, n.as_data.indirect_type.lifetime)) {
                return 1;
            }
            if self.names_static(m, n.as_data.indirect_type.ty, stat, 1) {
                return 2;
            }
            return 0;
        }
        if self.names_static(m, ptn, stat, 0) {
            return 1;
        }
        return 0;
    }

    fn names_static(self: &Self, m: ModuleId, tyn0: NodeId, stat: &Vector<u64>, depth: i32) bool {
        if tyn0 == NODE_NONE || depth > 6 {
            return false;
        }
        let tyn = self.unself(m, tyn0);
        let a = self.owner().ast_of(m);
        let n = a.at_const(tyn);
        if n.kind == NodeKind::NODE_LIFETIME {
            return stat.contains(&self.owner().lt_tok(m, tyn));
        }
        if n.has_lt_slot() {
            return stat.contains(&self.owner().lt_tok(m, n.as_data.indirect_type.lifetime)) || self.names_static(
                m,
                n.as_data.indirect_type.ty,
                stat,
                depth + 1,
            );
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.names_static(m, n.as_data.array_type.element, stat, depth + 1);
        }
        if n.kind == NodeKind::NODE_DYN_TYPE && n.as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_NONE {
            return true;
        }
        let mut es = NodeList { start: 0, len: 0 };
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            es = n.as_data.array_literal.elements;
        } else if n.kind == NodeKind::NODE_TYPE_PATH {
            es = a.at_const(tyn).as_data.type_path.args;
            let d = a.path_def(tyn);
            if d.node != NODE_NONE && self.owner().ast_of(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM {
                if stat.contains(&(d.module as u64 << 32 | d.node as u64)) {
                    return true;
                }
                let bs = self.owner().ast_of(d.module).ext(d.node).generic_param.bounds;
                for i in 0..bs.len {
                    let b = self.owner().ast_of(d.module).list(bs)[i as usize];
                    if self.owner().ast_of(d.module).at_const(b).kind == NodeKind::NODE_LIFETIME && self.owner().span_text_is(
                        d.module,
                        self.lt_name(d.module, b),
                        "'static",
                    ) {
                        return true;
                    }
                }
            }
        }
        for i in 0..es.len {
            if self.names_static(m, a.list(es)[i as usize], stat, depth + 1) {
                return true;
            }
        }
        return false;
    }

    fn reborrow_store(self: &mut Self, p: ir::PlaceId, dor: u32, dst: ir::PlaceId, exit: u32, sp: tok::Span) {
        if self.loans && dor != BF_NONE && !self.behind_raw(p) && (self.mut_ref_place(p) || self.mut_view_place(p)) {
            self.push_loan(false, true, self.store_level(dst), p, LK_MUT, dor, exit, sp);
        }
    }

    fn arg_share(self: &mut Self, t: &ir::Terminator, k: u8, p: ir::PlaceId) u8 {
        let ty = self.place_of(p).ty;
        if ty == TYPE_NONE {
            return 0;
        }
        let m = self.body().module;
        let yk = self.ref_kind(m, ty);
        if k == 3 {
            return 0;
        }
        if k != 0 && yk != TypeKind::TYPE_REFERENCE && yk != TypeKind::TYPE_POINTER {
            return k;
        }
        if self.mut_ref_place(p) && (k != 1 || t.callee.node == NODE_NONE) || self.mut_view_place(p) {
            return 2;
        }
        if self.owner().carries(m, ty) {
            return 1;
        }
        return 0;
    }

    fn arg_clashes(self: &mut Self, t: &ir::Terminator, kinds: &Vector<u8>) {
        for j in 1..t.args_len {
            let oj = self.body().operand(self.body().oper_arg((t.args_start + j) as usize));
            if oj.kind != ir::OP_COPY && oj.kind != ir::OP_MOVE {
                continue;
            }
            let sj = self.arg_share(t, kinds[j as usize], oj.data);
            if sj == 0 {
                continue;
            }
            for i in 0..j {
                let oi = self.body().operand(self.body().oper_arg((t.args_start + i) as usize));
                if oi.kind != ir::OP_COPY && oi.kind != ir::OP_MOVE {
                    continue;
                }
                let si = self.arg_share(t, kinds[i as usize], oi.data);
                if si == 0 || si == 1 && sj == 1 || !places_conflict(self.body(), oi.data, oj.data) {
                    continue;
                }
                self.f.clashes.push(ArgClash { span: t.span, first: si, second: sj });
                return;
            }
        }
    }

    fn implicit_borrow(
        self: &mut Self,
        pid: ir::PlaceId,
        k: u8,
        entry: u32,
        dorigin: u32,
        tie: bool,
        deep: bool,
        dsd: u8,
        mutres: bool,
        sp: tok::Span,
    ) {
        let pl = self.place_of(pid);
        self.live_use(pl.base);
        let mut upath = self.forest().place_path[pid as usize];
        if upath == mp::MP_NONE {
            upath = self.forest().place_cut[pid as usize];
        }
        if upath != mp::MP_NONE {
            self.push_ev(EV_USE, upath, entry, sp);
        }
        let ak = ast::pick(k == 2, ACC_WRITE, ACC_READ);
        self.access(pid, BF_NONE, ak, entry, sp);
        if dorigin != BF_NONE && !self.behind_raw(pid) {
            if self.owner().carries(self.body().module, pl.ty) {
                let mut e = self.place_edge(pid);
                if tie {
                    e = sd_then(
                        e,
                        if deep {
                            SD_SAT
                        } else {
                            SD_REF
                        },
                    );
                }
                self.subset_d(self.origin_of_place(pid), dorigin, entry, sd_then(e, dsd));
            }
            if tie {
                let lk = ast::pick(k == 2 && mutres, LK_MUT, LK_SHARED);
                self.push_loan(
                    true,
                    false,
                    if deep {
                        2u8
                    } else {
                        sd_level(dsd, 0) as u8
                    },
                    pid,
                    lk,
                    dorigin,
                    entry + 1,
                    sp,
                );
            }
        }
    }

    fn grants_write(self: &Self, ty: TypeId, depth: i32) bool {
        if ty == TYPE_NONE || depth > 4 {
            return false;
        }
        let a = self.owner().ast_of(self.body().module);
        let y = *a.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            return y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *a.instance(y.as_data.inst);
        if it.decl == self.owner().slice_mut.node && it.module == self.owner().slice_mut.module {
            return true;
        }
        for k in 0..it.n {
            if self.grants_write(it.args[k as usize], depth + 1) {
                return true;
            }
        }
        return false;
    }

    fn bounded_param(self: &Self, ty: TypeId) bool {
        let y = *self.owner().ast_of(self.body().module).type_at(ty);
        if y.kind != TypeKind::TYPE_GENERIC {
            return false;
        }
        let ga = self.owner().ast_of(y.module);
        let gn = ga.at_const(y.as_data.decl);
        if gn.kind != NodeKind::NODE_GENERIC_PARAM {
            return false;
        }
        let bs = ga.ext(y.as_data.decl).generic_param.bounds;
        for i in 0..bs.len {
            let b = ga.at_const(ga.list(bs)[i as usize]);
            if b.kind != NodeKind::NODE_TYPE_PATH || ga.at_const(ga.list(bs)[i as usize]).as_data.type_path.args.len != 0 {
                return true;
            }
        }
        for w in 0..ga.where_bounds.len() {
            if ga.where_scope(w, y.as_data.decl, NODE_NONE) != WHERE_NONE {
                return true;
            }
        }
        return false;
    }

    fn holds_mut(self: &Self, ty: TypeId, depth: i32) bool {
        if self.grants_write(ty, depth) {
            return true;
        }
        let d = self.agg_decl(ty);
        return d.node != NODE_NONE && self.decl_holds_mut(d, depth + 1);
    }

    fn decl_holds_mut(self: &Self, d: DefId, depth: i32) bool {
        if depth > 4 {
            return false;
        }
        let a = self.owner().ast_of(d.module);
        let n = a.at_const(d.node);
        if n.kind != NodeKind::NODE_STRUCT && n.kind != NodeKind::NODE_ENUM {
            return false;
        }
        let ms = a.ext(d.node).aggregate.members;
        for j in 0..ms.len {
            let mn = a.list(ms)[j as usize];
            let m = a.at_const(mn);
            if m.kind == NodeKind::NODE_FIELD {
                if self.node_holds_mut(d.module, m.as_data.field.ty, depth) {
                    return true;
                }
            } else if m.kind == NodeKind::NODE_VARIANT {
                let ps = m.as_data.variant.payload;
                for k in 0..ps.len {
                    let pn = a.list(ps)[k as usize];
                    let tn = if a.at_const(pn).kind == NodeKind::NODE_FIELD {
                        a.at_const(pn).as_data.field.ty
                    } else {
                        pn
                    };
                    if self.node_holds_mut(d.module, tn, depth) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    fn node_holds_mut(self: &Self, m: ModuleId, tn: NodeId, depth: i32) bool {
        if tn == NODE_NONE || depth > 4 {
            return false;
        }
        let a = self.owner().ast_of(m);
        let n = a.at_const(tn);
        if n.has_lt_slot() {
            return n.as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_MUT;
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.node_holds_mut(m, n.as_data.array_type.element, depth + 1);
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                if self.node_holds_mut(m, a.list(es)[i as usize], depth + 1) {
                    return true;
                }
            }
            return false;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let d = a.path_def(tn);
        if d.node == self.owner().slice_mut.node && d.module == self.owner().slice_mut.module {
            return true;
        }
        return d.node != NODE_NONE && self.decl_holds_mut(d, depth + 1);
    }

    // Single-pass Core IR walk over every basic block: generates per-statement and per-terminator
    // init/move events, liveness `luse`/`ldef` bitsets, loans, accesses, call-boundary lifetime ties,
    // cross-argument store-through records, and `DropUse` records in deterministic block order.
    pub(module) fn walk(self: &mut Self) {
        let nlocals = self.body().locals_len() as u32;
        let nb = self.body().blocks_len();
        let ew = ((nlocals + 63) / 64).max(1);
        if self.f.nlive < nlocals {
            self.f.nlive = nlocals;
        }
        let lw = ((self.f.nlive + 63) / 64).max(1);
        self.f.ewords = ew;
        self.f.lwords = lw;
        let rows = nb * lw as usize;
        self.f.easy_use.resize_default(nb * ew as usize);
        if self.loans {
            self.f.luse.resize_default(rows);
            self.f.ldef.resize_default(rows);
        }
        for bi in 0..nb {
            self.cur_block = bi as u32;
            self.in_ghost = ir::in_blocks(&self.ghost, bi as u32);
            let ne = self.f.events.len() as u32;
            self.f.ev_start.push(ne);
            self.f.mev_start.push(self.f.mev.len() as u32);
            self.f.rep_blk.push(false);
            self.f.easy_blk.push(true);
            if self.loans {
                self.seen.truncate(0);
                self.seen.resize_default(lw as usize);
            }
            // Statements: assignments (with store-through and member tracking) and storage live/dead.
            let blk = self.body().block(bi as u32);
            for si in 0..blk.stmt_len {
                let s = self.body().stmt(blk.stmt_start + si);
                let entry = self.stmt_entry(bi as u32, si);
                let exit = entry + 1;
                if s.kind == ir::ST_ASSIGN {
                    let mark = self.f.subsets.len();
                    self.pre_v.truncate(0);
                    self.stmt_assign(&s, entry, exit);
                    self.store_through(&s, mark, entry);
                    self.member_store(&s, mark);
                } else if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
                    let root = self.forest().local_root[s.a as usize];
                    self.push_ev(EV_DEAD, root, exit, s.span);
                    if self.loans {
                        self.assign_sites.push(KillSite { place: BF_NONE, local: s.a, point: exit });
                        if s.kind == ir::ST_STORAGE_DEAD {
                            if self.f.observed[s.a as usize] {
                                let slot = if self.f.drop_slot[s.a as usize] != BF_NONE {
                                    self.f.drop_slot[s.a as usize]
                                } else {
                                    s.a
                                };
                                self.f.drop_uses.push(
                                    DropUse {
                                        block: bi as u32,
                                        slot: slot,
                                        path: root,
                                        point: exit,
                                        access: self.f.accesses.len() as u32,
                                        seen: (self.seen[(slot / 64) as usize] >> (slot & 63) as u64 & 1u64) != 0,
                                    },
                                );
                            }
                            self.access(BF_NONE, s.a, ACC_WRITE, exit, s.span);
                        }
                    }
                }
            }
            // Terminator: switch/assert operand reads, calls, returns, and explicit drops.
            let t = self.call_term(blk.term);
            let entry = self.term_entry(bi as u32);
            let exit = entry + 1;
            if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT {
                self.op_read(t.a, entry, t.span);
                self.calling = true;
                for i2 in 0..t.args_len {
                    self.op_read(self.body().oper_arg((t.args_start + i2) as usize), entry, t.span);
                }
                self.calling = false;
            } else if t.kind == ir::TM_CALL {
                // Call setup: load cached `CallSig`, extend outlives relation, and dispatch indirect/closure signatures.
                self.enter_callee(t.callee);
                let cs = self.call_sig(t.callee);
                self.rel = ast::pick(self.loans, cs.rel, 0u64);
                let mut cext = Vector::<u64>::new();
                if self.loans && t.callee.node != NODE_NONE {
                    self.call_lt_pairs(t.span, &mut cext);
                    if cext.len() != 0 {
                        self.rel = self.owner().rel_extend(self.rel, &cext);
                    }
                }
                if t.callee.node != NODE_NONE && self.owner().ast_of(t.callee.module).at_const(t.callee.node).kind == NodeKind::NODE_CLOSURE {
                    let csig = switch self.owner().gen_sigs.get(&(t.callee.module as u64 << 32 | t.callee.node as u64)) {
                        Some(v) => *v,
                        None => TYPE_NONE,
                    };
                    if csig != TYPE_NONE && csig != TYPE_ERROR {
                        self.sig_call(&t, csig, t.callee.module as u64 << 32 | t.callee.node as u64, entry);
                    }
                }
                if t.callee.node == NODE_NONE && t.a != ir::IR_NONE {
                    self.calling = true;
                    self.op_read(t.a, entry, t.span);
                    self.calling = false;
                    let mut ckey: u64 = 0;
                    let sig = self.value_sig(t.a, &mut ckey);
                    if sig != TYPE_NONE {
                        self.sig_call(&t, sig, ckey, entry);
                    }
                    for d2 in 0..t.dests_len {
                        if sig != TYPE_NONE {
                            break;
                        }
                        let dp2 = self.body().dest_arg((t.dests_start + d2) as usize);
                        let dor2 = self.origin_of_place(dp2);
                        if dor2 == BF_NONE {
                            continue;
                        }
                        let cop = self.body().operand(t.a);
                        if cop.kind == ir::OP_COPY || cop.kind == ir::OP_MOVE {
                            self.subset_d(self.origin_of_place(cop.data), dor2, entry, SD_KEEP_SAT);
                        }
                        for i2 in 0..t.args_len {
                            let oi2 = self.body().operand(self.body().oper_arg((t.args_start + i2) as usize));
                            if oi2.kind == ir::OP_COPY || oi2.kind == ir::OP_MOVE {
                                self.subset_d(self.origin_of_place(oi2.data), dor2, entry, SD_KEEP_SAT);
                            }
                        }
                    }
                }
                let mut dor0 = BF_NONE;
                let mut dsd0 = SD_KEEP;
                let mut dmut0 = false;
                for d in 0..t.dests_len {
                    let dp = self.body().dest_arg((t.dests_start + d) as usize);
                    if dor0 == BF_NONE {
                        dor0 = self.origin_of_place(dp);
                        dsd0 = self.store_edge(dp);
                        dmut0 = self.grants_write(self.place_of(dp).ty, 0);
                    }
                }
                let mut kinds = replace(&mut self.owner().sc_kinds, Vector::<u8>::new());
                self.arg_kinds(t.callee, t.args_len, &mut kinds);
                let mut ptyn = replace(&mut self.owner().sc_ptyn, Vector::<NodeId>::new());
                ptyn.truncate(0);
                if self.loans && t.callee.node != NODE_NONE {
                    let a = self.owner().ast_of(t.callee.module);
                    let nd = a.at_const(t.callee.node);
                    if nd.kind == NodeKind::NODE_FUNCTION {
                        let ps = a.ext(t.callee.node).function.params;
                        for i in 0..ps.len.min(t.args_len) {
                            ptyn.push(a.at_const(a.list(ps)[i as usize]).as_data.parameter.ty);
                        }
                    }
                }
                let recv = t.args_len != 0 && (cs.fl & 1) != 0;
                let mut rtok = replace(&mut self.owner().sc_tok_r, Vector::<u64>::new());
                rtok.truncate(0);
                let mut relide = false;
                let mut relided = false;
                let mut nborrowing: u32 = 0;
                let mut bidx: u32 = 0;
                let mut rbeh: u64 = 0;
                if self.loans && t.callee.node != NODE_NONE {
                    rbeh = cs.rbeh;
                    let rst = (cs.rtok >> 16) as usize;
                    for r3 in 0..(cs.rtok & 0xFFFF) as usize {
                        let tv = self.owner().tok_pool[rst + r3];
                        rtok.push(tv);
                    }
                    self.owner().rel_widen(self.rel, true, &mut rtok);
                    relide = rtok.len() == 0;
                    relided = (cs.fl & 8) != 0;
                    for i3 in 0..t.args_len {
                        let mut lt = kinds[i3 as usize] == 1 || kinds[i3 as usize] == 2;
                        if !lt && i3 as usize < ptyn.len() {
                            lt = if i3 < 64 {
                                (cs.lts >> i3 as u64 & 1u64) != 0
                            } else {
                                self.sig_lt(t.callee.module, ptyn[i3 as usize])
                            };
                        }
                        if lt {
                            nborrowing += 1;
                            bidx = i3;
                        }
                    }
                }
                // Evaluate arguments: implicit autorefs, `free` moves, reads, aliasing clashes, and `'static` params.
                let ref_self = recv && kinds[0] != 0;
                let frees = t.args_len == 1 && (cs.fl & 2) != 0;
                let mut autoref: u64 = 0;
                for i in 0..t.args_len {
                    let opid = self.body().oper_arg((t.args_start + i) as usize);
                    let op = self.body().operand(opid);
                    let mut implicit = false;
                    if kinds[i as usize] != 0 && (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) {
                        let bmod = self.body().module;
                        let pty = self.place_of(op.data).ty;
                        let yk = self.ref_kind(bmod, pty);
                        if yk != TypeKind::TYPE_REFERENCE && yk != TypeKind::TYPE_POINTER {
                            implicit = true;
                        }
                    }
                    if implicit && frees && i == 0 && kinds[0] == 2 && self.forest().place_path[op.data as usize] != mp::MP_NONE {
                        let path = self.forest().place_path[op.data as usize];
                        self.live_use(self.place_of(op.data).base);
                        self.push_ev(EV_MOVE, path, entry, t.span);
                        self.access(op.data, BF_NONE, ACC_FREE, entry, t.span);
                        self.f.freed.push(path);
                    } else if implicit {
                        if i < STATIC_PARAMS_MAX {
                            autoref = autoref | 1u64 << i as u64;
                        }
                        let tie = self.reborrow_ties(
                            t.callee.module,
                            &ptyn,
                            &rtok,
                            i,
                            ref_self,
                            nborrowing,
                            bidx,
                            relided,
                        );
                        let deep = tie && self.ref_deep(t.callee.module, &ptyn, rbeh, i);
                        self.implicit_borrow(op.data, kinds[i as usize], entry, dor0, tie, deep, dsd0, dmut0, t.span);
                    } else {
                        if self.loans && (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) {
                            self.copy_out = !self.owner().carries(self.body().module, self.place_of(op.data).ty);
                        }
                        self.op_read(opid, entry, t.span);
                        self.copy_out = false;
                        if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && ((kinds[i as usize] == 2 || t.callee.node == NODE_NONE) && self.mut_ref_place(
                            op.data,
                        ) || self.mut_view_place(op.data)) {
                            self.access(op.data, BF_NONE, ACC_WRITE, entry, t.span);
                        }
                        if self.loans && kinds[i as usize] == 3 && (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) {
                            let oty = self.place_of(op.data).ty;
                            if oty != TYPE_NONE && self.owner().ast_of(self.body().module).type_at(oty).kind == TypeKind::TYPE_REFERENCE {
                                let mut l = self.origin_first_loan(self.origin_of_place(op.data));
                                while l != BF_NONE {
                                    self.f.kills.push(KillAt { loan: l, point: entry });
                                    l = self.f.loan_next[l as usize];
                                }
                            }
                        }
                    }
                }
                if self.loans {
                    self.arg_clashes(&t, &kinds);
                }
                let mut sfl = if self.loans && t.callee.node != NODE_NONE {
                    cs.fl >> 8
                } else {
                    0u64
                };
                if cext.len() != 0 {
                    let mut stat = replace(&mut self.owner().sc_stat, Vector::<u64>::new());
                    self.owner().rel_static(self.rel, &mut stat);
                    sfl = 0;
                    for i in 0..ptyn.len().min(STATIC_PARAMS_MAX as usize) {
                        sfl = sfl | self.static_kind(t.callee.module, ptyn[i], &stat) as u64 << (2 * i) as u64;
                    }
                    self.owner().sc_stat = stat;
                }
                if sfl != 0 {
                    for i in 0..t.args_len.min(STATIC_PARAMS_MAX) {
                        let sk = (sfl >> (2 * i) as u64 & 3u64) as u8;
                        let oi = self.body().operand(self.body().oper_arg((t.args_start + i) as usize));
                        if sk != 0 && (oi.kind == ir::OP_COPY || oi.kind == ir::OP_MOVE) {
                            let auto = (autoref >> i as u64 & 1u64) != 0;
                            let e = ast::pick(sk == 1 || auto, SD_KEEP, SD_DEREF);
                            self.subset_d(self.origin_of_place(oi.data), 0, entry, sd_then(self.place_edge(oi.data), e));
                            if auto && sk == 1 && !self.behind_raw(oi.data) {
                                let o = self.f.norigins;
                                self.f.norigins += 1;
                                self.f.origin_local.push(BF_NONE);
                                self.push_loan(false, false, 0u8, oi.data, LK_SHARED, o, entry + 1, t.span);
                                self.subset_d(o, 0, entry + 1, SD_KEEP);
                            }
                        }
                    }
                }
                // Cross-argument and `&mut self` receiver store-through edges matched by lifetime tokens.
                for j in 0..ptyn.len() {
                    let mut interior = false;
                    if kinds[j] == 0 {
                        let oj = self.body().operand(self.body().oper_arg((t.args_start + j as u32) as usize));
                        interior = (oj.kind == ir::OP_COPY || oj.kind == ir::OP_MOVE) && self.holds_mut(
                            self.place_of(oj.data).ty,
                            0,
                        );
                    }
                    if kinds[j] != 2 && kinds[j] != 1 && !interior {
                        continue;
                    }
                    let mut jtok = replace(&mut self.owner().sc_tok_a, Vector::<u64>::new());
                    jtok.truncate(0);
                    let mut pointee = ptyn[j];
                    {
                        let pn = self.owner().ast_of(t.callee.module).at_const(pointee);
                        if pn.is_ref_type() {
                            pointee = pn.as_data.indirect_type.ty;
                        }
                    }
                    if kinds[j] == 2 || interior {
                        self.lt_tokens(t.callee.module, pointee, &mut jtok, 0);
                    } else {
                        self.interior_tokens(t.callee.module, pointee, &mut jtok);
                    }
                    self.owner().rel_widen(self.rel, true, &mut jtok);
                    if jtok.len() != 0 {
                        let oj = self.body().operand(self.body().oper_arg((t.args_start + j as u32) as usize));
                        let mut tor = BF_NONE;
                        let mut owned = false;
                        let mut through = false;
                        if (oj.kind == ir::OP_COPY || oj.kind == ir::OP_MOVE) && !self.behind_raw(oj.data) {
                            let bmod = self.body().module;
                            let jty = self.place_of(oj.data).ty;
                            let y = *self.owner().ast_of(bmod).type_at(jty);
                            let mut pointee_ty = jty;
                            if y.kind == TypeKind::TYPE_REFERENCE {
                                pointee_ty = y.as_data.elem;
                            } else if interior && self.mut_view_ty(jty) {
                                pointee_ty = self.owner().ast_of(bmod).instance(y.as_data.inst).args[0];
                            }
                            if y.kind != TypeKind::TYPE_POINTER && (self.owner().carries(bmod, pointee_ty) || self.bounded_param(
                                pointee_ty,
                            )) {
                                tor = self.origin_of_place(oj.data);
                                owned = y.kind != TypeKind::TYPE_REFERENCE && !self.behind(oj.data);
                                through = self.type_through(pointee_ty) || interior;
                            }
                        }
                        for i in 0..ptyn.len() {
                            if i == j || tor == BF_NONE {
                                continue;
                            }
                            let oi = self.body().operand(self.body().oper_arg((t.args_start + i as u32) as usize));
                            if oi.kind != ir::OP_COPY && oi.kind != ir::OP_MOVE {
                                continue;
                            }
                            let mut itok = replace(&mut self.owner().sc_tok_b, Vector::<u64>::new());
                            itok.truncate(0);
                            if kinds[i] != 0 || !self.callable_out_tokens(
                                t.callee.module,
                                ptyn[i],
                                self.place_of(oi.data).ty,
                                &mut itok,
                            ) {
                                self.arg_tokens(t.callee.module, oi.data, kinds[i], ptyn[i], &mut itok);
                            }
                            self.owner().rel_widen(self.rel, false, &mut itok);
                            if tokens_meet(&itok, &jtok) {
                                let aor = self.origin_of_place(oi.data);
                                if aor != BF_NONE {
                                    let te = self.store_target_edge(t.callee.module, ptyn[j], &itok);
                                    let e = self.store_arg_edge(t.callee.module, oi.data, kinds[i], ptyn[i], &jtok);
                                    let more = self.store_more(t.callee.module, pointee, &itok);
                                    self.store(aor, tor, owned, entry, e, te, through, more);
                                }
                            }
                            self.owner().sc_tok_b = itok;
                        }
                    }
                    self.owner().sc_tok_a = jtok;
                }
                if self.loans && t.args_len != 0 && kinds[0] == 2 && (cs.fl & 1) != 0 {
                    let op0 = self.body().operand(self.body().oper_arg(t.args_start as usize));
                    if op0.kind == ir::OP_COPY || op0.kind == ir::OP_MOVE {
                        let mut tor = BF_NONE;
                        let mut through0 = false;
                        let p0 = self.place_of(op0.data);
                        let mut owned0 = !self.behind(op0.data);
                        let b0ty = self.body().local(p0.base).ty;
                        if b0ty != TYPE_NONE && (self.owner().ast_of(self.body().module).type_at(b0ty).kind == TypeKind::TYPE_REFERENCE || self.owner().ast_of(
                            self.body().module,
                        ).type_at(b0ty).kind == TypeKind::TYPE_DYN) {
                            owned0 = false;
                        }
                        let p0ty = p0.ty;
                        if p0ty != TYPE_NONE && !self.behind_raw(op0.data) {
                            let y0 = *self.owner().ast_of(self.body().module).type_at(p0ty);
                            let mut inner = p0ty;
                            if y0.kind == TypeKind::TYPE_REFERENCE {
                                inner = y0.as_data.elem;
                                owned0 = false;
                            }
                            let ik = self.owner().ast_of(self.body().module).type_at(inner).kind;
                            if self.stores_borrows(self.body().module, inner) || ik == TypeKind::TYPE_DYN || ik == TypeKind::TYPE_GENERIC {
                                tor = self.origin_of_place(op0.data);
                                through0 = self.type_through(inner);
                            }
                        }
                        if tor != BF_NONE {
                            let mut jtok0 = replace(&mut self.owner().sc_tok_a, Vector::<u64>::new());
                            jtok0.truncate(0);
                            if ptyn.len() != 0 {
                                self.lt_tokens(t.callee.module, ptyn[0], &mut jtok0, 0);
                            }
                            self.owner().rel_widen(self.rel, true, &mut jtok0);
                            for j in 1..ptyn.len() {
                                let oj = self.body().operand(self.body().oper_arg(t.args_start as usize + j));
                                if oj.kind != ir::OP_COPY && oj.kind != ir::OP_MOVE {
                                    continue;
                                }
                                let aor = self.origin_of_place(oj.data);
                                if aor == BF_NONE {
                                    continue;
                                }
                                let mut itok3 = replace(&mut self.owner().sc_tok_b, Vector::<u64>::new());
                                itok3.truncate(0);
                                if kinds[j] != 0 || !self.callable_out_tokens(
                                    t.callee.module,
                                    ptyn[j],
                                    self.place_of(oj.data).ty,
                                    &mut itok3,
                                ) {
                                    self.arg_tokens(t.callee.module, oj.data, kinds[j], ptyn[j], &mut itok3);
                                }
                                self.owner().rel_widen(self.rel, false, &mut itok3);
                                if tokens_meet(&itok3, &jtok0) {
                                    let e = self.store_arg_edge(t.callee.module, oj.data, kinds[j], ptyn[j], &jtok0);
                                    let te = self.store_target_edge(t.callee.module, ptyn[0], &itok3);
                                    let more = if ptyn.len() != 0 {
                                        self.store_more(
                                            t.callee.module,
                                            self.pointee_node(t.callee.module, ptyn[0]),
                                            &itok3,
                                        )
                                    } else {
                                        0u8
                                    };
                                    self.store(aor, tor, owned0, entry, e, te, through0, more);
                                }
                                self.owner().sc_tok_b = itok3;
                            }
                            self.owner().sc_tok_a = jtok0;
                        }
                    }
                }
                // Write call destinations, then link tied argument origins and pinned reborrow loans into destinations.
                for d in 0..t.dests_len {
                    let dp = self.body().dest_arg((t.dests_start + d) as usize);
                    self.write_place(dp, exit, t.span);
                }
                if self.loans {
                    for d in 0..t.dests_len {
                        let dp = self.body().dest_arg((t.dests_start + d) as usize);
                        let dor = self.origin_of_place(dp);
                        if dor == BF_NONE {
                            continue;
                        }
                        let dty = self.place_of(dp).ty;
                        if dty != TYPE_NONE && self.owner().ast_of(self.body().module).type_at(dty).kind == TypeKind::TYPE_POINTER {
                            continue;
                        }
                        for i in 0..t.args_len {
                            let opid = self.body().oper_arg((t.args_start + i) as usize);
                            let op = self.body().operand(opid);
                            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                                continue;
                            }
                            let mut tie = i == 0 && recv;
                            if !tie && relide && relided && nborrowing == 1 && i == bidx {
                                tie = true;
                            }
                            let mut by_tok = false;
                            if !tie && rtok.len() != 0 && i as usize < ptyn.len() {
                                let mut itok2 = replace(&mut self.owner().sc_tok_b, Vector::<u64>::new());
                                itok2.truncate(0);
                                self.lt_tokens(t.callee.module, ptyn[i as usize], &mut itok2, 0);
                                tie = tokens_meet(&itok2, &rtok);
                                by_tok = tie;
                                self.owner().sc_tok_b = itok2;
                            }
                            let lvl = self.reborrow_ties(
                                t.callee.module,
                                &ptyn,
                                &rtok,
                                i,
                                ref_self,
                                nborrowing,
                                bidx,
                                relided,
                            );
                            if tie {
                                let aor = self.origin_of_place(op.data);
                                if aor != BF_NONE {
                                    let picked = if ref_self {
                                        i == 0
                                    } else {
                                        nborrowing == 1 && i == bidx
                                    };
                                    let e = self.tie_edge(
                                        t.callee.module,
                                        &ptyn,
                                        rbeh,
                                        &rtok,
                                        op.data,
                                        kinds[i as usize],
                                        i,
                                        lvl,
                                        picked,
                                        by_tok,
                                        relided,
                                    );
                                    self.subset_d(aor, dor, entry, sd_then(e, self.store_edge(dp)));
                                }
                                if i as usize < ptyn.len() {
                                    let mut itok3 = replace(&mut self.owner().sc_tok_c, Vector::<u64>::new());
                                    itok3.truncate(0);
                                    self.interior_tokens(
                                        t.callee.module,
                                        self.pointee_node(t.callee.module, ptyn[i as usize]),
                                        &mut itok3,
                                    );
                                    let back = tokens_meet(&itok3, &rtok);
                                    self.owner().sc_tok_c = itok3;
                                    let ao = self.origin_of_place(op.data);
                                    if back && ao != BF_NONE && !self.behind_raw(op.data) {
                                        self.ties.push(ao as u64 << 32 | dor as u64);
                                    }
                                }
                            }
                            let kd = kinds[i as usize];
                            if (kd == 1 || kd == 2 || t.callee.node == NODE_NONE) && self.mut_ref_place(op.data) && lvl {
                                let level = if self.ref_deep(t.callee.module, &ptyn, rbeh, i) {
                                    2u8
                                } else {
                                    self.store_level(dp)
                                };
                                let lk = ast::pick(kd != 1 && self.grants_write(dty, 0), LK_MUT, LK_SHARED);
                                self.push_loan(false, true, level, op.data, lk, dor, exit, t.span);
                            }
                        }
                    }
                }
                self.owner().sc_tok_r = rtok;
                self.owner().sc_kinds = kinds;
                self.owner().sc_ptyn = ptyn;
            } else if t.kind == ir::TM_RETURN {
                let nrets = self.body().returns;
                for r in 0..nrets {
                    self.live_use(r);
                }
                for r in 0..nrets {
                    if r as usize < self.f.ret_origin.len() && self.f.ret_origin[r as usize] != BF_NONE {
                        let lo = self.f.local_origin[r as usize];
                        let ro = self.f.ret_origin[r as usize];
                        self.subset(lo, ro, entry);
                    }
                }
            } else if t.kind == ir::TM_DROP {
                if t.a != ir::IR_NONE {
                    self.live_use(self.place_of(t.a).base);
                    let path = self.forest().place_path[t.a as usize];
                    if self.behind_raw(t.a) {
                        if path != mp::MP_NONE {
                            self.push_ev(EV_USE, path, entry, t.span);
                        }
                        self.access(t.a, BF_NONE, ACC_READ, entry, t.span);
                    } else {
                        if path != mp::MP_NONE {
                            self.push_ev(EV_MOVE, path, entry, t.span);
                        }
                        self.access(t.a, BF_NONE, ACC_FREE, entry, t.span);
                    }
                }
            }
        }
        let ne = self.f.events.len() as u32;
        self.f.ev_start.push(ne);
        self.f.mev_start.push(self.f.mev.len() as u32);
    }

    @always_inline
    fn push_ev(self: &mut Self, kind: u8, path: u32, point: u32, sp: tok::Span) {
        self.f.events.push(ev(kind, path, point, sp));
        if kind == EV_ASSIGN || kind == EV_DEAD || kind == EV_MOVE {
            self.f.mev.push(ev(kind, path, point, sp));
        }
        if kind == EV_USE || kind == EV_MOVE || kind == EV_MOVE_CUT {
            self.f.rep_blk.set(self.cur_block as usize, true);
        }
        if kind == EV_MOVE || kind == EV_MOVE_CUT {
            self.f.nmoves += 1;
        }
        if kind != EV_ASSIGN {
            let fo = self.forest();
            if kind != EV_USE || fo.parent[path as usize] != mp::MP_NONE || !fo.is_leaf(path) {
                self.f.easy_blk.set(self.cur_block as usize, false);
            } else {
                let slot = (self.cur_block * self.f.ewords + path / 64) as usize;
                self.f.easy_use.set(slot, self.f.easy_use[slot] | 1u64 << (path & 63) as u64);
            }
        }
    }

    fn borrow_place(self: &mut Self, s: &ir::Statement, src: ir::PlaceId, mutb: bool, dor: u32, entry: u32, exit: u32) {
        let spl = self.place_of(src);
        self.live_use(spl.base);
        let mut ak = ACC_READ;
        if mutb && self.body().local(self.place_of(s.place).base).storage != ir::LS_TEMP {
            ak = ACC_WRITE;
        }
        self.access(src, BF_NONE, ak, entry, s.span);
        let mut upath = self.forest().place_path[src as usize];
        if upath == mp::MP_NONE {
            upath = self.forest().place_cut[src as usize];
        }
        if upath != mp::MP_NONE {
            self.push_ev(EV_USE, upath, entry, s.span);
        }
        if self.loans {
            let mut kind = LK_SHARED;
            if mutb {
                kind = LK_MUT;
                if self.body().local(self.place_of(s.place).base).storage == ir::LS_TEMP {
                    kind = LK_RESERVED;
                }
            }
            let mut org = dor;
            if org == BF_NONE {
                org = 0;
            }
            let mut own = BF_NONE;
            if dor != BF_NONE && self.place_of(s.place).proj_len != 0 && !self.behind_raw(s.place) && self.place_bounds(
                s.place,
            ) != 0 {
                own = self.f.norigins;
                self.f.norigins += 1;
                self.f.origin_local.push(BF_NONE);
                org = own;
            }
            if !self.behind_raw(src) && !(mutb && self.shared_deref(src)) {
                self.push_loan(false, false, self.store_level(s.place), src, kind, org, exit, s.span);
            }
            let src_carries = self.owner().carries(self.body().module, self.place_of(src).ty);
            if !self.behind_raw(src) {
                if self.behind(src) {
                    self.flow_into(self.f.local_origin[spl.base as usize], org, entry, SD_KEEP, s.place);
                } else if src_carries {
                    self.flow_into(self.f.local_origin[spl.base as usize], org, entry, SD_REF, s.place);
                }
                if mutb && src_carries {
                    self.subset_d(org, self.f.local_origin[spl.base as usize], entry, SD_DEREF);
                }
            }
            if own != BF_NONE {
                self.subset_d(own, dor, entry, SD_KEEP);
                self.subset_d(own, dor, exit, SD_KEEP);
            }
        }
        self.write_place(s.place, exit, s.span);
    }

    fn cap_contents(self: &mut Self, p: ir::PlaceId, org: u32, entry: u32, dst: ir::PlaceId) {
        let po = self.f.local_origin[self.place_of(p).base as usize];
        if self.behind(p) {
            self.flow_into(po, org, entry, SD_KEEP, dst);
        } else if self.owner().carries(self.body().module, self.place_of(p).ty) {
            self.flow_into(po, org, entry, SD_REF, dst);
        }
    }

    // Processes one `ST_ASSIGN` statement: issues borrow/capture/slice loans, propagates origin
    // subsets from rvalue operands into `s.place` (erasing origin flow into raw pointers), and
    // records the destination write at `exit`.
    fn stmt_assign(self: &mut Self, s: &ir::Statement, entry: u32, exit: u32) {
        let rv = self.body().rvalue(s.rvalue);
        let mut dor = self.origin_of_place(s.place);
        {
            let dty = self.place_of(s.place).ty;
            if dty != TYPE_NONE && self.owner().ast_of(self.body().module).type_at(dty).kind == TypeKind::TYPE_POINTER {
                dor = BF_NONE;
            }
        }
        // Fast paths for references, reborrows, and raw address-of.
        if rv.kind == ir::RV_REF {
            self.borrow_place(s, rv.a, rv.b == 1, dor, entry, exit);
            return;
        }
        if rv.kind == ir::RV_USE && rv.b != 0 {
            let op = self.body().operand(rv.a);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                self.borrow_place(s, op.data, rv.b == 2, dor, entry, exit);
                return;
            }
        }
        if rv.kind == ir::RV_ADDR {
            self.live_use(self.place_of(rv.a).base);
            self.write_place(s.place, exit, s.span);
            return;
        }
        // Closure construction: bind explicit closure lifetimes, issue capture loans, and tag `cap_tags`.
        if rv.kind == ir::RV_CLOSURE {
            let mut mut_caps: u64 = 0;
            let mut ref_caps: u64 = 0;
            if rv.item.node != NODE_NONE {
                if let Some(cf) = self.owner().ast_of(self.body().module).closure_fact_ref(rv.item.node) {
                    mut_caps = cf.mut_caps;
                    ref_caps = cf.ref_caps;
                }
            }
            let mut org = dor;
            if org == BF_NONE {
                org = 0;
            }
            if self.loans && rv.item.node != NODE_NONE {
                let bm = self.body().module;
                for k in 0..self.owner().ast_of(bm).closure_lts.len() {
                    let e = self.owner().ast_of(bm).closure_lts[k];
                    if (e >> 32) as NodeId != rv.item.node {
                        continue;
                    }
                    let nm = self.lt_name(bm, (e & 0xFFFFFFFFu64) as NodeId);
                    for u in 1..self.f.nuniversal {
                        if org >= self.f.nuniversal && self.name_eq(self.f.uni_name[u as usize], nm) {
                            self.f.named.push(org as u64 << 32 | u as u64);
                        }
                    }
                }
            }
            for i in 0..rv.b {
                let opid = self.body().oper_arg((rv.a + i) as usize);
                let op = self.body().operand(opid);
                if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                    continue;
                }
                let l0 = self.f.loans.len() as u32;
                self.no_drop = i < 64 && (self.owner().cap_keep_of(self.body().module, rv.item.node) >> i as u64 & 1u64) == 0;
                if (mut_caps >> i as u64 & 1u64) != 0 {
                    let pl = self.place_of(op.data);
                    self.live_use(pl.base);
                    self.access(op.data, BF_NONE, ACC_WRITE, entry, s.span);
                    if self.loans && !self.behind_raw(op.data) {
                        self.push_loan(false, false, self.store_level(s.place), op.data, LK_CAP, org, exit, s.span);
                        self.cap_contents(op.data, org, entry, s.place);
                    }
                } else if (ref_caps >> i as u64 & 1u64) != 0 {
                    let pl = self.place_of(op.data);
                    self.live_use(pl.base);
                    self.access(op.data, BF_NONE, ACC_READ, entry, s.span);
                    if self.loans && !self.behind_raw(op.data) {
                        self.push_loan(false, false, self.store_level(s.place), op.data, LK_SHARED, org, exit, s.span);
                        self.cap_contents(op.data, org, entry, s.place);
                    }
                } else {
                    self.in_caps = true;
                    self.op_read(opid, entry, s.span);
                    self.in_caps = false;
                    let aor = self.origin_of_place(op.data);
                    self.flow_into(aor, dor, entry, self.place_edge(op.data), s.place);
                    if aor != BF_NONE && dor != BF_NONE && aor != dor {
                        self.cap_tags.push(CapTag { loan: BF_NONE, from: aor, to: dor, node: rv.item.node, k: i });
                    }
                    self.reborrow_store(op.data, dor, s.place, exit, s.span);
                }
                for l in l0..self.f.loans.len() as u32 {
                    self.cap_tags.push(CapTag { loan: l, from: BF_NONE, to: BF_NONE, node: rv.item.node, k: i });
                }
                self.no_drop = false;
            }
            self.write_place(s.place, exit, s.span);
            return;
        }
        // General rvalues: moves/casts, slice views, binaries, aggregates/SIMD, and metadata reads.
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_DYN || rv.kind == ir::RV_REPEAT {
            let mut field_store = false;
            if rv.kind == ir::RV_USE {
                let dpl = self.place_of(s.place);
                let own_kind = self.mut_ref_place(s.place) || self.mut_view_place(s.place);
                self.plain_copy = own_kind && dpl.proj_len == 0;
                field_store = own_kind && dpl.proj_len != 0;
            }
            self.op_read(rv.a, entry, s.span);
            self.plain_copy = false;
            let op = self.body().operand(rv.a);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                let aor = self.origin_of_place(op.data);
                self.flow_into(aor, dor, entry, self.place_edge(op.data), s.place);
                if field_store {
                    self.reborrow_store(op.data, dor, s.place, exit, s.span);
                }
                let opl = self.place_of(op.data);
                if dor != BF_NONE && rv.kind == ir::RV_USE && opl.ty != TYPE_NONE && opl.proj_len != 0 {
                    self.pin_view(op.data, opl.ty, dor, self.store_level(s.place), exit, s.span);
                }
            }
        } else if rv.kind == ir::RV_SLICE {
            let sub_mut = self.mut_view_ty(rv.target);
            if !self.behind(rv.a) && !self.view_ty(self.place_of(rv.a).ty) && !self.behind_raw(rv.a) {
                if rv.b != ir::IR_NONE {
                    self.op_read(rv.b, entry, s.span);
                }
                if rv.item.node != ir::IR_NONE {
                    self.op_read(rv.item.node, entry, s.span);
                }
                self.borrow_place(s, rv.a, sub_mut, dor, entry, exit);
                return;
            }
            let bpl = self.place_of(rv.a);
            self.live_use(bpl.base);
            self.access(rv.a, BF_NONE, ACC_READ, entry, s.span);
            if rv.b != ir::IR_NONE {
                self.op_read(rv.b, entry, s.span);
            }
            if rv.item.node != ir::IR_NONE {
                self.op_read(rv.item.node, entry, s.span);
            }
            self.flow_into(self.origin_of_place(rv.a), dor, entry, SD_KEEP, s.place);
            if dor != BF_NONE && self.loans && self.mut_view_place(rv.a) && !self.behind_raw(rv.a) {
                let lk = ast::pick(sub_mut, LK_MUT, LK_SHARED);
                self.push_loan(false, true, self.store_level(s.place), rv.a, lk, dor, exit, s.span);
            }
        } else if rv.kind == ir::RV_BINARY {
            self.calling = true;
            self.op_read(rv.a, entry, s.span);
            self.op_read(rv.b, entry, s.span);
            self.calling = false;
        } else if rv.kind == ir::RV_INTRINSIC && ir::type_payload(rv.c) {} else if rv.kind == ir::RV_AGGREGATE || rv.kind == ir::RV_INTRINSIC || rv.kind == ir::RV_SIMD {
            for i in 0..rv.b {
                let opid = self.body().oper_arg((rv.a + i) as usize);
                if opid == ir::IR_NONE {
                    continue;
                }
                self.op_read(opid, entry, s.span);
                let op = self.body().operand(opid);
                if rv.kind == ir::RV_SIMD && i == 0 && ir::simd_writes(rv.c) && op.kind != ir::OP_CONST && self.mut_view_place(
                    op.data,
                ) {
                    self.access(op.data, BF_NONE, ACC_WRITE, entry, s.span);
                }
                if rv.kind == ir::RV_AGGREGATE {
                    let op = self.body().operand(opid);
                    if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                        let aor = self.origin_of_place(op.data);
                        self.flow_into(aor, dor, entry, self.place_edge(op.data), s.place);
                        self.reborrow_store(op.data, dor, s.place, exit, s.span);
                        if self.loans && aor != BF_NONE && dor != BF_NONE && (rv.c == ir::AGG_STRUCT || rv.c == ir::AGG_VARIANT || rv.c == ir::AGG_TUPLE && rv.item.node != NODE_NONE) {
                            self.member_value(&rv, i, aor, op.data, dor, s.place, entry);
                        }
                    }
                }
            }
        } else if rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            let pl = self.place_of(rv.a);
            self.live_use(pl.base);
            self.access(rv.a, BF_NONE, ACC_READ, entry, s.span);
        }
        self.write_place(s.place, exit, s.span);
    }

    pub(module) fn finish(self: &mut Self) {
        if !self.loans {
            return;
        }
        let na = self.assign_sites.len();
        let nl = self.f.loans.len();
        if nl == 0 {
            return;
        }
        if na * nl >= 1024 {
            let mut lb_start = replace(&mut self.owner().sc_lb_start, Vector::<u32>::new());
            let mut lb_flat = replace(&mut self.owner().sc_lb_flat, Vector::<u32>::new());
            let mut curp = replace(&mut self.owner().sc_curp, Vector::<u32>::new());
            bucket_loans_by_base(self.body(), &self.f.loans, &mut lb_start, &mut lb_flat, &mut curp);
            for a in 0..na {
                let site = *self.assign_sites.at(a);
                let base = if site.local != BF_NONE {
                    site.local as usize
                } else {
                    self.place_of(site.place).base as usize
                };
                for li in lb_start[base]..lb_start[base + 1] {
                    let l = lb_flat[li as usize];
                    if site.local != BF_NONE || self.kill_covers(site.place, self.f.loans.at(l as usize).place) {
                        self.f.kills.push(KillAt { loan: l, point: site.point });
                    }
                }
            }
            self.owner().sc_lb_start = lb_start;
            self.owner().sc_lb_flat = lb_flat;
            self.owner().sc_curp = curp;
        } else {
            let nloc = self.body().locals_len();
            let mut lmask: u64 = ~0u64;
            if nloc <= 64 {
                lmask = 0;
                for l in 0..nl {
                    lmask |= 1u64 << self.place_of(self.f.loans.at(l).place).base as u64;
                }
            }
            for a in 0..na {
                let site = *self.assign_sites.at(a);
                let base = if site.local != BF_NONE {
                    site.local
                } else {
                    self.place_of(site.place).base
                };
                if nloc <= 64 && (lmask >> base as u64 & 1u64) == 0 {
                    continue;
                }
                for l in 0..nl {
                    let lp = self.f.loans.at(l).place;
                    if site.local != BF_NONE {
                        if self.place_of(lp).base == site.local {
                            self.f.kills.push(KillAt { loan: l as u32, point: site.point });
                        }
                    } else if self.kill_covers(site.place, lp) {
                        self.f.kills.push(KillAt { loan: l as u32, point: site.point });
                    }
                }
            }
        }
        let nacc = self.f.accesses.len();
        for l in 0..nl {
            if self.f.loans.at(l).kind != LK_RESERVED {
                continue;
            }
            let ip = self.f.loans.at(l).issued_at;
            let mut lo2: usize = 0;
            let mut hi2 = nacc;
            while lo2 < hi2 {
                let mid = (lo2 + hi2) / 2;
                if self.f.accesses.at(mid).point < ip {
                    lo2 = mid + 1;
                } else {
                    hi2 = mid;
                }
            }
            let mut holder = BF_NONE;
            let mut a = lo2;
            while a < nacc && self.f.accesses.at(a).point == ip {
                let ac = *self.f.accesses.at(a);
                if ac.kind == ACC_WRITE && ac.place != BF_NONE && self.place_of(ac.place).proj_len == 0 {
                    holder = self.place_of(ac.place).base;
                    break;
                }
                a += 1;
            }
            if holder == BF_NONE {
                continue;
            }
            let mut act = BF_NONE;
            a = lo2;
            while a < nacc {
                let ac = *self.f.accesses.at(a);
                if (ac.kind == ACC_READ || ac.kind == ACC_MOVE) && ac.place != BF_NONE && ac.point > ip && self.place_of(
                    ac.place,
                ).base == holder {
                    act = ac.point;
                    break;
                }
                a += 1;
            }
            self.f.loans[l].activated_at = act;
            if act != BF_NONE {
                let lpl = self.f.loans.at(l).place;
                let lsp = self.f.loans.at(l).span;
                self.access(lpl, BF_NONE, ACC_ACT, act, lsp);
            }
        }
    }

    const fn kill_covers(self: &Self, a: ir::PlaceId, bp: ir::PlaceId) bool {
        let pa = self.place_of(a);
        let pb = self.place_of(bp);
        if pa.base != pb.base || pa.proj_len > pb.proj_len {
            return false;
        }
        for i in 0..pa.proj_len {
            let ea = self.body().proj(pa.proj_start + i);
            let eb = self.body().proj(pb.proj_start + i);
            if ea.kind != eb.kind {
                return false;
            }
            if ea.kind == ir::PJ_FIELD && (ea.sub != eb.sub || ir::field_data(&ea) != ir::field_data(&eb)) {
                return false;
            }
            if (ea.kind == ir::PJ_DOWNCAST || ea.kind == ir::PJ_INDEX_CONST) && (ea.data != eb.data || ea.sub != eb.sub) {
                return false;
            }
            if ea.kind == ir::PJ_INDEX_OP {
                return false;
            }
        }
        return true;
    }
}
