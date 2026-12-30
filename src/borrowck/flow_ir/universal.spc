// Flow-sensitive borrowck universal-region lifetime polymorphism checks.
import borrowck::borrowck as bck;
import borrowck::flow_ir::core as *;
import borrowck::flow_ir::driver as *;
import lexer::token as tok;
import ast::ast as *;
import typechecker::typechecker as tc;
import ir::core as ir;
import borrowck::facts as bfx;

extend tc::TypeChecker {
    // Verifies universal lifetime outlives relations across a body's Core IR subset graph.
    // Computes transitive declared outlives closure over up to `UNI_MAX` signature regions, propagates
    // slot-level region masks monotonically along `BodyFacts.subsets`, and reports missing outlives
    // bounds on returns, `'static` demands, and caller-visible parameter stores.
    pub(module) fn bc_ir_universal(
        self: &mut Self,
        ow: &mut bfx::Owner,
        body: &ir::CoreBody,
        ctx: &mut BorrowCtx,
        seen: &mut Vector<u64>,
        out: &mut Vector<FlowErr>,
    ) {
        let f = &ctx.facts;
        let nu = f.nuniversal;
        let mut into = false;
        for k in 0..f.subsets.len() {
            let e = f.subsets.at(k);
            let tl = f.origin_local[e.to as usize];
            if e.from >= nu && (e.to < nu || tl != bfx::BF_NONE && tl >= body.returns && tl < body.returns + body.args) {
                into = true;
                break;
            }
        }
        if !into {
            return;
        }
        // Phase 1: intern signature lifetime positions (region 0 = `'static`) and close declared outlives via Floyd-Warshall.
        let fnid = body.owner.node;
        let es = self.tc_elision_source(fnid);
        let mut params = NodeList { start: 0, len: 0 };
        let mut rets = NodeList { start: 0, len: 0 };
        let _ = self.ast_ref().sig_lists(fnid, &mut params, &mut rets);
        let np = params.len.min(body.args);
        let nr = rets.len.min(body.returns);
        let u = &mut ctx.uni;
        u.names.truncate(0);
        u.ol.truncate(0);
        u.pos.truncate(0);
        u.over = false;
        u.look = false;
        let _ = u.fresh(tok::Span { start: 0, end: 0 });
        let mut elide = UNI_UNSOURCED;
        for i in 0..np {
            u.first = UNI_NONE;
            u.m0 = 0;
            u.m1 = 0;
            let _ = self.bc_uni_type(
                u,
                self.ast_ref().slot_type_node(self.ast_ref().list(params)[i as usize]),
                false,
                UNI_NONE,
                0,
            );
            if i as i32 == es && u.first != UNI_NONE {
                elide = u.first;
            }
        }
        for r in 0..nr {
            let _ = self.bc_uni_type(
                u,
                self.ast_ref().slot_type_node(self.ast_ref().list(rets)[r as usize]),
                false,
                elide,
                0,
            );
        }
        if u.over {
            let sp = self.name_span(self.ast_ref().ext_name(fnid));
            self.bc_ir_push(
                out,
                seen,
                CAT_U_LIMIT,
                sp,
                format("this function exceeds the borrow checker's limit of {} lifetime positions", UNI_MAX),
            );
            return;
        }
        let n = u.names.len();
        for i in 1..n {
            let ri = self.tc_lt_region_of_name(u.names[i]);
            if ri == tc::REGION_NONE {
                continue;
            }
            for j in 0..n {
                let rj = if j == 0 {
                    tc::REGION_STATIC
                } else {
                    self.tc_lt_region_of_name(u.names[j])
                };
                if j != i && rj != tc::REGION_NONE && self.region_outlives(ri, rj) {
                    u.ol.set(i, u.ol[i] | 1u64 << j as u64);
                }
            }
        }
        let every = if n == UNI_MAX {
            0xFFFFFFFFFFFFFFFFu64
        } else {
            (1u64 << n as u64) - 1u64
        };
        u.ol.set(0, every);
        for k in 0..n {
            for i in 0..n {
                if (u.ol[i] >> k as u64 & 1u64) != 0 {
                    u.ol.set(i, u.ol[i] | u.ol[k]);
                }
            }
        }
        // Phase 2: allocate per-origin lifetime slots (collapsing > `UNI_SLOTS_MAX` types to one opaque slot)
        // and seed parameter, return, and explicitly named closure origins.
        let no = f.norigins as usize;
        u.base.truncate(0);
        u.cnt.truncate(0);
        u.opq.truncate(0);
        let mut ns: u32 = 0;
        for o in 0..no {
            let l = f.origin_local[o];
            let mut c: u32 = UNI_SLOTS_MAX + 1;
            if o >= nu as usize && l != bfx::BF_NONE && l as usize < body.locals_len() {
                c = self.bc_uni_len(body.local(l).ty, 0);
            }
            let opq = c > UNI_SLOTS_MAX;
            if opq {
                c = 1;
            }
            u.base.push(ns);
            u.cnt.push(c);
            u.opq.push(opq);
            ns += c;
        }
        u.st.truncate(0);
        u.st.resize_default(ns as usize);
        u.sk.truncate(0);
        u.sk.resize_default(ns as usize);
        u.cv.truncate(0);
        u.cv.resize_default(ns as usize);
        u.gen.truncate(0);
        u.gen.resize_default(ns as usize);
        u.vr.truncate(0);
        u.vr.resize_default(ns as usize);
        u.queue.truncate(0);
        u.queued.truncate(0);
        u.queued.resize_default(no);
        u.phl.truncate(0);
        for _o in 0..nu {
            u.phl.push(bfx::BF_NONE);
        }
        u.look = true;
        for i in 0..np {
            let l = body.returns + i;
            let uo = f.arg_universal[l as usize];
            if uo != bfx::BF_NONE {
                u.phl.set(uo as usize, l);
            }
            let lo = f.local_origin[l as usize];
            if lo != bfx::BF_NONE {
                self.bc_uni_seed(
                    ow,
                    u,
                    lo,
                    self.ast_ref().slot_type_node(self.ast_ref().list(params)[i as usize]),
                    body.local(l).ty,
                    UNI_NONE,
                    true,
                );
                if u.all(lo) != 0 && !u.queued[lo as usize] {
                    u.queued.set(lo as usize, true);
                    u.queue.push(lo);
                }
            }
        }
        for r in 0..nr {
            let lo = f.local_origin[r as usize];
            if lo != bfx::BF_NONE && lo >= nu {
                self.bc_uni_seed(
                    ow,
                    u,
                    lo,
                    self.ast_ref().slot_type_node(self.ast_ref().list(rets)[r as usize]),
                    body.local(r).ty,
                    elide,
                    false,
                );
            }
        }
        u.look = false;
        for k in 0..f.named.len() {
            let to = (f.named[k] >> 32) as u32;
            let nm = f.uni_name[(f.named[k] & 0xFFFFFFFFu64) as usize];
            for i in 1..u.names.len() {
                if tc::spans_eq2(self.source, u.names[i], self.source, nm) {
                    for s in 0..u.cnt[to as usize] {
                        let at = (u.base[to as usize] + s) as usize;
                        u.st.set(at, u.st[at] | 1u64 << i as u64);
                    }
                    if !u.queued[to as usize] {
                        u.queued.set(to as usize, true);
                        u.queue.push(to);
                    }
                }
            }
        }
        // Phase 3: build CSR adjacency over non-universal subset edges and propagate region masks to fixpoint.
        u.start.truncate(0);
        u.start.resize_default(no + 1);
        for k in 0..f.subsets.len() {
            let e = f.subsets.at(k);
            if e.from >= nu {
                u.start.set(e.from as usize + 1, u.start[e.from as usize + 1] + 1);
            }
        }
        for o in 0..no {
            u.start.set(o + 1, u.start[o + 1] + u.start[o]);
        }
        u.edges.truncate(0);
        u.edges.resize_default(u.start[no] as usize);
        for k in 0..f.subsets.len() {
            let fr = f.subsets.at(k).from as usize;
            if fr >= nu as usize {
                u.edges.set(u.start[fr] as usize, k as u32);
                u.start.set(fr, u.start[fr] + 1);
            }
        }
        let mut o = no;
        while o > 0 {
            u.start.set(o, u.start[o - 1]);
            o -= 1;
        }
        u.start.set(0, 0);
        u.emap.truncate(0);
        for _k in 0..f.subsets.len() {
            u.emap.push(EM_NONE);
        }
        u.pairs.truncate(0);
        let bound = u.queue.len() as u64 + ns as u64 * UNI_MAX as u64;
        let mut pushes = u.queue.len() as u64;
        while u.queue.len() != 0 {
            let x = u.queue[u.queue.len() - 1] as usize;
            u.queue.truncate(u.queue.len() - 1);
            u.queued.set(x, false);
            for k in u.start[x]..u.start[x + 1] {
                let ek = u.edges[k as usize];
                let t = f.subsets.at(ek as usize).to;
                if t < nu {
                    continue;
                }
                if !self.bc_uni_pass(ow, u, body, f, ek) {
                    continue;
                }
                if !u.queued[t as usize] {
                    u.queued.set(t as usize, true);
                    u.queue.push(t);
                    pushes += 1;
                    assert(pushes <= bound, "the universal-region flow stays within its monotone bound");
                }
            }
        }
        // Phase 4: validate every boundary edge (returns, `'static` sinks, and caller-visible parameter stores).
        for k in 0..f.subsets.len() {
            let e = *f.subsets.at(k);
            if e.from < nu {
                continue;
            }
            let mut rs = UNI_NONE;
            for r in 0..nr {
                if f.ret_origin[r as usize] != bfx::BF_NONE && f.local_origin[r as usize] == e.to {
                    rs = r;
                }
            }
            let tl = if e.to >= nu {
                f.origin_local[e.to as usize]
            } else {
                bfx::BF_NONE
            };
            let mut vis = rs == UNI_NONE && tl != bfx::BF_NONE && tl >= body.returns && tl < body.returns + np;
            if vis {
                let mut si: u32 = 0;
                let blk = body.block(self.bc_uni_site(f, e.point, &mut si) as u32);
                if si < blk.stmt_len {
                    let st = body.stmt(blk.stmt_start + si);
                    let rv = body.rvalue(st.rvalue);
                    vis = !(st.kind == ir::ST_ASSIGN && (rv.kind == ir::RV_REF || rv.kind == ir::RV_USE && rv.b != 0) && body.place(
                        st.place,
                    ).base == f.origin_local[e.from as usize]);
                }
            }
            if e.to >= nu && rs == UNI_NONE && !vis || e.to < nu && f.origin_local[e.from as usize] < body.returns {
                continue;
            }
            let ph = if rs == UNI_NONE {
                e.to as usize
            } else {
                f.ret_origin[rs as usize] as usize
            };
            if !self.bc_uni_check(ow, u, body, f, k as u32, ph == 0 && rs == UNI_NONE, vis) {
                continue;
            }
            let mut si: u32 = 0;
            let blk = body.block(self.bc_uni_site(f, e.point, &mut si) as u32);
            let mut sp = blk.term.span;
            if si < blk.stmt_len {
                sp = body.stmt(blk.stmt_start + si).span;
            }
            let mut cat = CAT_U_STORE;
            let mut msg = format(
                "borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive",
            );
            if ph == 0 {
                cat = CAT_U_STATIC;
                msg = format("lifetime mismatch: this argument's lifetime is not declared to outlive 'static");
            } else if rs != UNI_NONE {
                cat = CAT_U_RET;
                msg = format(
                    "lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime",
                );
            }
            let mut dup = false;
            for d in self.err_wm..self.errors.errors.len() {
                if self.errors.errors[d].msg.equals(&msg) {
                    dup = true;
                }
            }
            if cat == CAT_U_STORE && seen.contains(&(CAT_U_STATIC as u64 << 32 | sp.start as u64)) || cat == CAT_U_STATIC && seen.contains(
                &(CAT_U_STORE as u64 << 32 | sp.start as u64),
            ) {
                dup = true;
            }
            if !dup {
                self.bc_ir_push(out, seen, cat, sp, msg);
            }
        }
    }

    fn bc_uni_seed(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        o: u32,
        tn: NodeId,
        ty: TypeId,
        elide: u32,
        param: bool,
    ) {
        let b = u.base[o as usize] as usize;
        if param && !u.opq[o as usize] {
            let mut lv = replace(&mut u.toks, Vector::<u64>::new());
            lv.truncate(0);
            self.bc_uni_levels(ty, false, 0, &mut lv);
            for i in 0..lv.len().min(u.cnt[o as usize] as usize) {
                u.cv.set(b + i, lv[i] != 0);
            }
            u.toks = lv;
        }
        let el = ast::pick(param, UNI_NONE, elide);
        let init_flags = ast::pick(param, 0u64, UA_CO);
        u.keys.truncate(0);
        if !u.opq[o as usize] && self.bc_uni_walk(ow, u, self.cur_module(), self.bc_uni_ext(), tn, ty, init_flags, 0) {
            let mut ok = true;
            for i in 0..u.cnt[o as usize] as usize {
                let key = u.keys[2 * i];
                let aux = u.keys[2 * i + 1];
                let mut r: u64 = 0;
                let mut sink = true;
                if key == UK_STATIC {
                    r = 1;
                } else if key >> 63 != 0 {
                    let x = self.bc_uni_named(u, self.tc_lt_name((aux >> 32) as NodeId));
                    if x != UNI_NONE {
                        r = 1u64 << x as u64;
                    }
                } else if (key & UK_EL) != 0 {
                    if param {
                        let at = key ^ UK_EL;
                        let mut j: usize = 0;
                        while j + 1 < u.pos.len() {
                            if u.pos[j] == at {
                                r = 1u64 << u.pos[j + 1];
                            }
                            j += 2;
                        }
                    } else if elide < UNI_UNSOURCED {
                        r = 1u64 << elide as u64;
                    } else {
                        sink = false;
                    }
                } else {
                    u.m0 = 0;
                    u.m1 = 0;
                    let _ = self.bc_uni_type(u, (aux >> 32) as NodeId, false, el, 0);
                    r = u.m0 | u.m1;
                    u.gen.set(b + i, (key & UK_GEN) != 0);
                }
                if r == 0 && sink && !u.gen[b + i] {
                    ok = false;
                }
                if param {
                    u.st.set(b + i, r);
                }
                if sink {
                    u.sk.set(b + i, r);
                    let v = (aux >> 17 & 3u64) as u8;
                    u.vr.set(
                        b + i,
                        if v == 3 {
                            2
                        } else if v == 2 {
                            1
                        } else {
                            0
                        },
                    );
                }
            }
            if ok {
                return;
            }
        }
        u.m0 = 0;
        u.m1 = 0;
        let _ = self.bc_uni_type(u, tn, false, el, 0);
        u.opq.set(o as usize, true);
        if param {
            u.st.set(b, u.m0 | u.m1);
        }
        u.sk.set(b, u.m0 | u.m1);
    }

    fn bc_uni_ext(self: &Self) NodeId {
        let ext = self.enclosing(self.cur_module(), self.icx.current_fn, NodeKind::NODE_EXTEND);
        if ext != NODE_NONE {
            return ext;
        }
        return self.enclosing(self.cur_module(), self.icx.current_fn, NodeKind::NODE_INTERFACE);
    }

    fn bc_uni_pass(self: &Self, ow: &mut bfx::Owner, u: &mut UniSt, body: &ir::CoreBody, f: &bfx::BodyFacts, k: u32) bool {
        let e = *f.subsets.at(k as usize);
        let m = self.bc_uni_map(ow, u, body, f, k);
        let mut grew = false;
        if m == EM_COARSE {
            let rs = u.all(e.from);
            for i in 0..u.cnt[e.to as usize] {
                let at = (u.base[e.to as usize] + i) as usize;
                if (u.st[at] | rs) != u.st[at] {
                    u.st.set(at, u.st[at] | rs);
                    grew = true;
                }
            }
            return grew;
        }
        for i in m >> 32..(m >> 32) + (m & 0xFFFFFFFFu64) {
            let p = u.pairs[i as usize];
            let src = (p >> 32) as usize;
            let dst = (p & 0xFFFFFFFFu64) as usize;
            if (u.st[dst] | u.st[src]) != u.st[dst] {
                u.st.set(dst, u.st[dst] | u.st[src]);
                grew = true;
            }
        }
        return grew;
    }

    fn bc_uni_check(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        k: u32,
        stat: bool,
        vis: bool,
    ) bool {
        let e = *f.subsets.at(k as usize);
        if stat {
            return u.fails(self.bc_uni_static(ow, u, body, f, &e), 1);
        }
        let mut tor = e.to;
        if e.to < f.nuniversal {
            let l = u.phl[e.to as usize];
            if l == bfx::BF_NONE {
                return false;
            }
            tor = f.local_origin[l as usize];
        }
        let m = self.bc_uni_map(ow, u, body, f, k);
        if m == EM_COARSE {
            let rs = u.all(e.from);
            for i in 0..u.cnt[tor as usize] {
                let s = (u.base[tor as usize] + i) as usize;
                if (!vis || u.cv[s]) && u.fails_at_vr(u.typed(rs, s), s, u.vr[s]) {
                    return true;
                }
            }
            return false;
        }
        let param_store = vis || e.to < f.nuniversal && u.phl[e.to as usize] != bfx::BF_NONE;
        let mut pvr = Vector::<u64>::new();
        if param_store {
            let mut si: u32 = 0;
            let blk = body.block(self.bc_uni_site(f, e.point, &mut si) as u32);
            if si < blk.stmt_len && body.stmt(blk.stmt_start + si).kind == ir::ST_ASSIGN {
                let st = body.stmt(blk.stmt_start + si);
                let dty = body.place(st.place).ty;
                let mut vbuf = replace(&mut u.toks, Vector::<u64>::new());
                vbuf.truncate(0);
                self.bc_uni_ty_vr(ow, dty, 1, 0, &mut vbuf);
                let mut has_inv = false;
                for vi in 0..vbuf.len() {
                    if vbuf[vi] == 2 {
                        has_inv = true;
                        break;
                    }
                }
                if has_inv {
                    let tl = f.origin_local[tor as usize];
                    let mut pb = replace(&mut u.pb, Vector::<u32>::new());
                    let mut pc = replace(&mut u.pc, Vector::<u32>::new());
                    let nc = self.bc_uni_dest(ow, u, body, tor, tl, st.place, &mut pb, &mut pc) as usize;
                    let lv = vbuf.len();
                    if nc != 0 && pb.len() == nc * lv {
                        for cnd in 0..nc {
                            for vi in 0..lv {
                                if vbuf[vi] == 2 && pb[cnd * lv + vi] < POS_STATIC {
                                    pvr.push(pb[cnd * lv + vi]);
                                }
                            }
                        }
                    }
                    u.pb = pb;
                    u.pc = pc;
                }
                u.toks = vbuf;
            }
        }
        for i in m >> 32..(m >> 32) + (m & 0xFFFFFFFFu64) {
            let p = u.pairs[i as usize];
            let s = (p & 0xFFFFFFFFu64) as usize;
            let mut v = u.vr[s];
            if v != 2 && pvr.contains(&(s as u64)) {
                v = 2;
            }
            if (!vis || u.cv[s]) && u.fails_at_vr(u.typed(u.st[(p >> 32) as usize], s), s, v) {
                return true;
            }
        }
        return false;
    }

    fn bc_uni_static(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        e: &bfx::SubsetAt,
    ) u64 {
        let x = e.from;
        let xl = f.origin_local[x as usize];
        if u.opq[x as usize] {
            return u.all(x);
        }
        let mut reads = replace(&mut u.pc, Vector::<u32>::new());
        reads.truncate(0);
        self.bc_uni_reads(body, f, e.point, xl, &mut reads);
        let mut pa = replace(&mut u.pa, Vector::<u32>::new());
        let mut rs: u64 = 0;
        let mut all = reads.len() == 0;
        let drops = bfx::sd_level(e.delta, 0) == bfx::SD_DROP as u32;
        for i in 0..reads.len() {
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, x, reads[i], &mut pa) {
                all = true;
                break;
            }
            let deref = drops && !self.bc_uni_through(body, reads[i]);
            rs = rs | self.bc_uni_behind(u, &pa, body.place(reads[i]).ty, deref);
        }
        if all {
            pa.truncate(0);
            for i in 0..u.cnt[x as usize] {
                pa.push(u.base[x as usize] + i);
            }
            rs = self.bc_uni_behind(u, &pa, body.local(xl).ty, drops);
        }
        u.pa = pa;
        u.pc = reads;
        return rs;
    }

    fn bc_uni_behind(self: &Self, u: &mut UniSt, pos: &Vector<u32>, ty: TypeId, deref: bool) u64 {
        let mut keep = replace(&mut u.toks, Vector::<u64>::new());
        keep.truncate(0);
        if deref {
            self.bc_uni_levels(ty, false, 0, &mut keep);
        }
        let mut rs: u64 = 0;
        for i in 0..pos.len() {
            if pos[i] < POS_STATIC && (!deref || i < keep.len() && keep[i] != 0) {
                rs = rs | u.st[pos[i] as usize];
            }
        }
        u.toks = keep;
        return rs;
    }

    fn bc_uni_levels(self: &Self, ty: TypeId, behind: bool, depth: i32, out: &mut Vector<u64>) {
        let n = self.bc_uni_len(ty, depth);
        if n == 0 || n > UNI_SLOTS_MAX {
            return;
        }
        let b = ast::pick(behind, 1u64, 0u64);
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            out.push(b);
            self.bc_uni_levels(y.as_data.elem, true, depth + 1, out);
        } else if y.kind == TypeKind::TYPE_ARRAY {
            self.bc_uni_levels(y.as_data.arr.elem, behind, depth + 1, out);
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.ast_ref().instance(y.as_data.inst);
            let view = self.bc_uni_view(it.module, it.decl);
            for _k in 0..self.mod_ast_ref(it.module).lifetimes_of(it.decl).len {
                out.push(b);
            }
            for i in 0..it.n {
                self.bc_uni_levels(it.args[i as usize], behind || view, depth + 1, out);
            }
        } else if y.kind == TypeKind::TYPE_DYN && self.ast_ref().dyn_fn_sig(&y) == TYPE_NONE {
            out.push(b);
            if self.ast_ref().instance_valid(y.as_data.inst) {
                let it = *self.ast_ref().instance(y.as_data.inst);
                if it.decl != NODE_NONE {
                    for _k in 0..self.mod_ast_ref(it.module).lifetimes_of(it.decl).len {
                        out.push(1u64);
                    }
                    for i in 0..it.n {
                        self.bc_uni_levels(it.args[i as usize], true, depth + 1, out);
                    }
                }
            }
        } else {
            for _k in 0..n {
                out.push(b);
            }
        }
    }

    fn bc_uni_ty_vr(self: &Self, ow: &mut bfx::Owner, ty: TypeId, v: u64, depth: i32, out: &mut Vector<u64>) {
        let n = self.bc_uni_len(ty, depth);
        if n == 0 || n > UNI_SLOTS_MAX {
            return;
        }
        let vr = if v == 3 {
            2u64
        } else if v == 2 {
            1u64
        } else {
            0u64
        };
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            out.push(vr);
            let iv = if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                3u64
            } else {
                v
            };
            self.bc_uni_ty_vr(ow, y.as_data.elem, iv, depth + 1, out);
        } else if y.kind == TypeKind::TYPE_ARRAY {
            self.bc_uni_ty_vr(ow, y.as_data.arr.elem, v, depth + 1, out);
        } else if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_INSTANCE {
            let (dm, dd) = if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *self.ast_ref().instance(y.as_data.inst);
                (it.module, it.decl)
            } else {
                (y.module, y.as_data.decl)
            };
            let vm = ow.var_mask(dm, dd, 0);
            let nlt = self.mod_ast_ref(dm).lifetimes_of(dd).len;
            for k in 0..nlt {
                let pv = bfx::Owner::var_slot(vm, k);
                let cv = bfx::Owner::var_combine(v, pick(pv == 0, 1u32, pv));
                out.push(
                    if cv == 3 {
                        2u64
                    } else if cv == 2 {
                        1u64
                    } else {
                        0u64
                    },
                );
            }
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *self.ast_ref().instance(y.as_data.inst);
                for i in 0..it.n {
                    let pv = bfx::Owner::var_slot(vm, nlt + i);
                    let cv = bfx::Owner::var_combine(v, pick(pv == 0, 1u32, pv));
                    self.bc_uni_ty_vr(ow, it.args[i as usize], cv, depth + 1, out);
                }
            }
        } else if y.kind == TypeKind::TYPE_DYN && self.ast_ref().dyn_fn_sig(&y) == TYPE_NONE {
            out.push(vr);
            for _k in 1..n {
                out.push(2u64);
            }
        } else {
            for _k in 0..n {
                out.push(vr);
            }
        }
    }

    fn bc_uni_reads(self: &Self, body: &ir::CoreBody, f: &bfx::BodyFacts, point: u32, xl: u32, out: &mut Vector<u32>) {
        let mut si: u32 = 0;
        let blk = body.block(self.bc_uni_site(f, point, &mut si) as u32);
        let mut start: u32 = 0;
        let mut len: u32 = 0;
        let mut pool = true;
        if si < blk.stmt_len {
            let st = body.stmt(blk.stmt_start + si);
            if st.kind != ir::ST_ASSIGN {
                return;
            }
            let rv = body.rvalue(st.rvalue);
            if rv.kind == ir::RV_REF || rv.kind == ir::RV_SLICE {
                if body.place(rv.a).base == xl {
                    out.push(rv.a);
                }
                return;
            }
            if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_DYN || rv.kind == ir::RV_REPEAT {
                start = rv.a;
                len = 1;
                pool = false;
            } else if rv.kind == ir::RV_AGGREGATE || rv.kind == ir::RV_CLOSURE {
                start = rv.a;
                len = rv.b;
            }
        } else if blk.term.kind == ir::TM_CALL {
            start = blk.term.args_start;
            len = blk.term.args_len;
        }
        for k in 0..len {
            let oi = if pool {
                body.oper_arg((start + k) as usize)
            } else {
                start
            };
            if oi == ir::IR_NONE {
                continue;
            }
            let op = body.operand(oi);
            if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && body.place(op.data).base == xl {
                out.push(op.data);
            }
        }
    }

    fn bc_uni_len(self: &Self, ty: TypeId, depth: i32) u32 {
        if ty == TYPE_NONE {
            return 0;
        }
        if depth > 8 {
            return UNI_SLOTS_MAX + 1;
        }
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            return (1 + self.bc_uni_len(y.as_data.elem, depth + 1)).min(UNI_SLOTS_MAX + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.bc_uni_len(y.as_data.arr.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return self.mod_ast_ref(y.module).lifetimes_of(y.as_data.decl).len;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            if !self.ast_ref().instance_valid(y.as_data.inst) {
                return UNI_SLOTS_MAX + 1;
            }
            let it = *self.ast_ref().instance(y.as_data.inst);
            let mut n = self.mod_ast_ref(it.module).lifetimes_of(it.decl).len;
            for i in 0..it.n {
                n += self.bc_uni_len(it.args[i as usize], depth + 1);
                if n > UNI_SLOTS_MAX {
                    return UNI_SLOTS_MAX + 1;
                }
            }
            return n;
        }
        if y.fn_sig() && !self.bc_uni_wide(&y) {
            return self.bc_uni_outer_count(&y);
        }
        if y.kind == TypeKind::TYPE_DYN {
            if self.ast_ref().dyn_fn_sig(&y) != TYPE_NONE {
                return 1 + self.bc_uni_outer_count(self.type_at(self.ast_ref().dyn_fn_sig(&y)));
            }
            let mut n: u32 = 1;
            if self.ast_ref().instance_valid(y.as_data.inst) {
                let it = *self.ast_ref().instance(y.as_data.inst);
                if it.decl != NODE_NONE {
                    n += self.mod_ast_ref(it.module).lifetimes_of(it.decl).len;
                    for i in 0..it.n {
                        n += self.bc_uni_len(it.args[i as usize], depth + 1);
                        if n > UNI_SLOTS_MAX {
                            return UNI_SLOTS_MAX + 1;
                        }
                    }
                }
            }
            return n;
        }
        if y.kind == TypeKind::TYPE_GENERIC || y.kind == TypeKind::TYPE_FUNCTION || y.kind == TypeKind::TYPE_OPAQUE || y.kind == TypeKind::TYPE_ASSOC || y.kind == TypeKind::TYPE_FIELD_PROJECTION || y.kind == TypeKind::TYPE_SLICE {
            return 1;
        }
        return 0;
    }

    fn bc_uni_wide(self: &Self, y: &Ty) bool {
        return self.ast_ref().instance(y.as_data.fnp.sig).lts == LTS_WIDE;
    }

    fn bc_uni_outer_count(self: &Self, y: &Ty) u32 {
        let a = self.ast_ref();
        let mut g: u32 = 0;
        for k in 0..a.sig_lt_len(y) {
            let c = a.sig_lt_class(y, k);
            if c >= LC_OUTER && c != LC_TOO_MANY && (c - LC_OUTER) as u32 >= g {
                g = (c - LC_OUTER) as u32 + 1;
            }
        }
        return g;
    }

    const fn bc_uni_view(self: &Self, m: ModuleId, d: NodeId) bool {
        return d != NODE_NONE && (m == self.ph_slice.mid && d == self.ph_slice.node || m == self.ph_slicemut.mid && d == self.ph_slicemut.node);
    }

    fn bc_uni_decl(self: &Self, ty: TypeId, d: &mut DefId, nargs: &mut u32) bool {
        let y = *self.type_at(ty);
        *nargs = 0;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            *d = DefId { module: y.module, node: y.as_data.decl };
            return y.as_data.decl != NODE_NONE;
        }
        if y.kind != TypeKind::TYPE_INSTANCE || !self.ast_ref().instance_valid(y.as_data.inst) {
            return false;
        }
        let it = *self.ast_ref().instance(y.as_data.inst);
        *d = DefId { module: it.module, node: it.decl };
        *nargs = it.n;
        return true;
    }

    fn bc_uni_arg(self: &Self, ty: TypeId, i: u32) TypeId {
        let it = *self.ast_ref().instance(self.type_at(ty).as_data.inst);
        return it.args[i as usize];
    }

    fn bc_uni_unself(self: &Self, m: ModuleId, ext: NodeId, tyn: NodeId) NodeId {
        if tyn == NODE_NONE || self.mod_ast_ref(m).at_const(tyn).kind != NodeKind::NODE_TYPE_PATH || !self.tc_path_is_self(
            m,
            tyn,
        ) {
            return tyn;
        }
        if ext == NODE_NONE {
            return NODE_NONE;
        }
        if self.mod_ast_ref(m).at_const(ext).kind == NodeKind::NODE_INTERFACE {
            return tyn;
        }
        return self.mod_ast_ref(m).ext(ext).extend_def.target_type;
    }

    fn bc_uni_ltkey(
        self: &Self,
        ow: &bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        lt: NodeId,
        at: NodeId,
        slot: u32,
        bf: u64,
    ) {
        if lt != NODE_NONE && tc::span_is(self.mod_src(m), self.tc_lt_name_in(m, lt), "'static") {
            u.keys.push(UK_STATIC);
            u.keys.push(bf);
            return;
        }
        let tk = ow.lt_tok(m, lt);
        if tk == 0 {
            u.keys.push(UK_EL | at as u64 << 8 | slot as u64);
            u.keys.push(bf);
            return;
        }
        u.keys.push(tk);
        u.keys.push(lt as u64 << 32 | bf);
    }

    fn bc_uni_walk(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        ext: NodeId,
        tn0: NodeId,
        ty: TypeId,
        flags: u64,
        depth: i32,
    ) bool {
        let ns = self.bc_uni_len(ty, 0);
        if ns == 0 {
            return true;
        }
        if ns > UNI_SLOTS_MAX || depth > 8 {
            return false;
        }
        let tn = self.bc_uni_unself(m, ext, tn0);
        if tn == NODE_NONE {
            return false;
        }
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tn);
        let bf = flags;
        if n.kind == NodeKind::NODE_TYPE_PATH {
            let mut d = a.path_def(tn);
            if ext != NODE_NONE && a.at_const(ext).kind == NodeKind::NODE_INTERFACE && self.tc_path_is_self(m, tn) {
                d = DefId { module: m, node: ext };
            }
            if d.node != NODE_NONE && (d.node == ext && d.module == m || self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM) {
                if u.wdecl.node != NODE_NONE {
                    let gi = self.bc_uni_gen_index(u.wdecl, d);
                    if gi != UNI_NONE && (gi as usize >= u.wargs.len() || u.wargs[gi as usize] != ty) {
                        return false;
                    }
                }
                for j in 0..ns {
                    u.keys.push(UK_GEN | d.module as u64 << 32 | d.node as u64);
                    u.keys.push(tn as u64 << 32 | bf | j as u64);
                }
                return true;
            }
        }
        let y = *self.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE {
            if !n.is_ref_type() {
                return false;
            }
            self.bc_uni_ltkey(ow, u, m, n.as_data.indirect_type.lifetime, tn, 0, bf);
            let mut nf = bf | UA_BEHIND;
            if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && (bf & (UA_CO | UA_CONTRA)) != 0 {
                nf = nf | UA_CO | UA_CONTRA;
            }
            return self.bc_uni_walk(ow, u, m, ext, n.as_data.indirect_type.ty, y.as_data.elem, nf, depth + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return n.kind == NodeKind::NODE_ARRAY_TYPE && self.bc_uni_walk(
                ow,
                u,
                m,
                ext,
                n.as_data.array_type.element,
                y.as_data.arr.elem,
                bf,
                depth + 1,
            );
        }
        if y.fn_sig() && !self.bc_uni_wide(&y) {
            return self.bc_uni_walk_fn(ow, u, m, tn, &y, ns, bf, depth);
        }
        if y.kind == TypeKind::TYPE_DYN {
            if n.kind == NodeKind::NODE_TYPE_PATH && a.at_const(tn).as_data.type_path.args.len >= 1 {
                let bd = a.path_def(tn);
                if bd.node == self.ph_box.node && bd.module == self.ph_box.mid {
                    return self.bc_uni_walk(
                        ow,
                        u,
                        m,
                        ext,
                        a.list(a.at_const(tn).as_data.type_path.args)[0],
                        ty,
                        bf,
                        depth + 1,
                    );
                }
            }
            if n.is_ref_type() {
                let itn = self.bc_uni_unself(m, ext, n.as_data.indirect_type.ty);
                if itn != NODE_NONE && a.at_const(itn).kind == NodeKind::NODE_TYPE_PATH {
                    let mut id = a.path_def(itn);
                    if ext != NODE_NONE && a.at_const(ext).kind == NodeKind::NODE_INTERFACE && self.tc_path_is_self(
                        m,
                        itn,
                    ) {
                        id = DefId { module: m, node: ext };
                    }
                    if id.node != NODE_NONE && id.node == ext && id.module == m {
                        for j in 0..ns {
                            u.keys.push(UK_GEN | id.module as u64 << 32 | id.node as u64);
                            u.keys.push(tn as u64 << 32 | bf | j as u64);
                        }
                        return true;
                    }
                }
            }
            if n.kind != NodeKind::NODE_DYN_TYPE {
                return false;
            }
            if y.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8 {
                u.keys.push(UK_STATIC);
                u.keys.push(bf);
            } else {
                self.bc_uni_ltkey(ow, u, m, n.as_data.indirect_type.lifetime, tn, 0, bf);
            }
            let fsid = self.ast_ref().dyn_fn_sig(&y);
            if fsid != TYPE_NONE {
                let fy = *self.type_at(fsid);
                return self.bc_uni_walk_fn(ow, u, m, n.as_data.indirect_type.ty, &fy, ns - 1, bf, depth);
            }
            if ns == 1 {
                return true;
            }
            if self.ast_ref().instance_valid(y.as_data.inst) {
                let it = *self.ast_ref().instance(y.as_data.inst);
                if it.decl != NODE_NONE {
                    let mut nf = bf | UA_BEHIND;
                    if (bf & (UA_CO | UA_CONTRA)) != 0 {
                        nf = nf | UA_CO | UA_CONTRA;
                    }
                    return self.bc_uni_walk_decl(
                        ow,
                        u,
                        m,
                        ext,
                        n.as_data.indirect_type.ty,
                        ty,
                        DefId { module: it.module, node: it.decl },
                        it.n,
                        nf,
                        depth + 1,
                        None,
                    );
                }
            }
            return true;
        }
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(ty, &mut d, &mut nargs) {
            u.keys.push(UK_OPQ);
            u.keys.push(tn as u64 << 32 | bf);
            return true;
        }
        return self.bc_uni_walk_decl(ow, u, m, ext, tn, ty, d, nargs, bf, depth, None);
    }

    fn bc_uni_walk_fn(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        tn: NodeId,
        y: &Ty,
        ns: u32,
        bf: u64,
        depth: i32,
    ) bool {
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tn);
        if n.kind != NodeKind::NODE_FUNCTION_TYPE {
            return false;
        }
        let k0 = u.keys.len();
        for _g in 0..ns {
            u.keys.push(0);
            u.keys.push(bf & UA_BEHIND);
        }
        let ft = n.as_fn_type();
        let mut ou = UniOuter { fy: y, kp: 0, k0: k0 };
        let ov = bf >> 17 & 3u64;
        for i in 0..ft.returns.len + ft.params.len {
            let r = i < ft.returns.len;
            let j = if r {
                i
            } else {
                i - ft.returns.len
            };
            let sl = a.list(
                if r {
                    ft.returns
                } else {
                    ft.params
                },
            )[j as usize];
            let st = self.ast_ref().sig_at(y, r, j);
            let mut f = ast::pick(r, UA_CO, UA_CONTRA);
            if ov != 0 {
                f = bfx::Owner::var_combine(ov, f >> 17) << 17;
            }
            if !self.bc_uni_outer(ow, u, m, a.slot_type_node(sl), st, &mut ou, f, depth + 1) {
                return false;
            }
        }
        for g in 0..ns as usize {
            if u.keys[k0 + 2 * g] == 0 {
                return false;
            }
        }
        return true;
    }

    fn bc_uni_walk_decl(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        ext: NodeId,
        tn: NodeId,
        ty: TypeId,
        d: DefId,
        nargs: u32,
        flags: u64,
        depth: i32,
        ou0: Option<&mut UniOuter>,
    ) bool {
        let mut ou = ou0;
        let has_ou = ou.is_some();
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tn);
        if n.kind == NodeKind::NODE_SLICE_TYPE {
            if nargs != 1 || !has_ou && !self.bc_uni_view(d.module, d.node) {
                return false;
            }
            self.bc_uni_lt_or_outer(ow, u, m, n.as_data.indirect_type.lifetime, tn, 0, flags, &mut ou);
            let mut cf = ast::pick(has_ou, flags, flags | UA_BEHIND);
            if d.module == self.ph_slicemut.mid && d.node == self.ph_slicemut.node && (has_ou || (flags & (UA_CO | UA_CONTRA)) != 0) {
                cf = cf | UA_CO | UA_CONTRA;
            }
            return self.bc_uni_rec(
                ow,
                u,
                m,
                ext,
                n.as_data.indirect_type.ty,
                self.bc_uni_arg(ty, 0),
                cf,
                depth + 1,
                &mut ou,
            );
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            if es.len != nargs {
                return false;
            }
            for i in 0..nargs {
                if !self.bc_uni_rec(
                    ow,
                    u,
                    m,
                    ext,
                    a.list(es)[i as usize],
                    self.bc_uni_arg(ty, i),
                    flags,
                    depth + 1,
                    &mut ou,
                ) {
                    return false;
                }
            }
            return true;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let pd = a.path_def(tn);
        if pd.node != d.node || pd.module != d.module {
            return false;
        }
        let inner = ast::pick(has_ou, UA_CO | UA_CONTRA, UA_BEHIND);
        let ov = if has_ou {
            0u64
        } else {
            flags >> 17 & 3u64
        };
        let is_iface = self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_INTERFACE;
        let vm = if ov != 0 && !is_iface {
            ow.var_mask(d.module, d.node, 0)
        } else {
            0u64
        };
        let nlt = self.mod_ast_ref(d.module).lifetimes_of(d.node).len;
        let args = a.at_const(tn).as_data.type_path.args;
        let mut k: u32 = 0;
        for i in 0..args.len {
            let aid = a.list(args)[i as usize];
            if a.at_const(aid).kind == NodeKind::NODE_LIFETIME && k < nlt {
                let lf = Self::bc_uni_slot_flags(inner, ov, is_iface, vm, k);
                self.bc_uni_lt_or_outer(ow, u, m, aid, tn, k, lf, &mut ou);
                k += 1;
            }
        }
        while k < nlt {
            let lf = Self::bc_uni_slot_flags(inner, ov, is_iface, vm, k);
            self.bc_uni_lt_or_outer(ow, u, m, NODE_NONE, tn, k, lf, &mut ou);
            k += 1;
        }
        let mut ti: u32 = 0;
        for i in 0..args.len {
            let aid = a.list(args)[i as usize];
            if a.at_const(aid).kind != NodeKind::NODE_LIFETIME {
                let tf = Self::bc_uni_slot_flags(inner, ov, is_iface, vm, nlt + ti);
                if ti >= nargs || !self.bc_uni_rec(ow, u, m, ext, aid, self.bc_uni_arg(ty, ti), tf, depth + 1, &mut ou) {
                    return false;
                }
                ti += 1;
            }
        }
        if has_ou {
            return ti == nargs;
        }
        while ti < nargs {
            if self.bc_uni_len(self.bc_uni_arg(ty, ti), 0) != 0 {
                return false;
            }
            ti += 1;
        }
        return true;
    }

    const fn bc_uni_slot_flags(inner: u64, ov: u64, is_iface: bool, vm: u64, slot: u32) u64 {
        if ov == 0 {
            return inner;
        }
        let pv = if is_iface {
            3u64
        } else {
            bfx::Owner::var_slot(vm, slot)
        };
        return UA_BEHIND | bfx::Owner::var_combine(ov, pick(pv == 0, 1u64, pv)) << 17;
    }

    fn bc_uni_lt_or_outer(
        self: &Self,
        ow: &bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        lt: NodeId,
        tn: NodeId,
        k: u32,
        flags: u64,
        ou: &mut Option<&mut UniOuter>,
    ) {
        switch ou {
            Some(o) => {
                // Safety: `o.fy` points to the live signature `Ty` borrowed by the caller's walk.
                self.bc_uni_outer_at(ow, u, m, lt, tn, k, unsafe &*o.fy, &mut o.kp, o.k0, flags);
            },
            None => {
                self.bc_uni_ltkey(ow, u, m, lt, tn, k, flags);
            },
        }
    }

    fn bc_uni_rec(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        ext: NodeId,
        tn: NodeId,
        ty: TypeId,
        flags: u64,
        depth: i32,
        ou: &mut Option<&mut UniOuter>,
    ) bool {
        switch ou {
            Some(o) => {
                return self.bc_uni_outer(ow, u, m, tn, ty, *o, flags, depth);
            },
            None => {
                return self.bc_uni_walk(ow, u, m, ext, tn, ty, flags, depth);
            },
        }
    }

    fn bc_uni_outer(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        tn: NodeId,
        ty: TypeId,
        ou: &mut UniOuter,
        vf: u64,
        depth: i32,
    ) bool {
        if ty == TYPE_NONE {
            return true;
        }
        if tn == NODE_NONE || depth > 16 {
            return false;
        }
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tn);
        let y = *self.type_at(ty);
        if n.kind == NodeKind::NODE_TYPE_PATH {
            let gd = a.path_def(tn);
            if gd.node != NODE_NONE && self.mod_ast_ref(gd.module).at_const(gd.node).kind == NodeKind::NODE_GENERIC_PARAM {
                let mut sg = UniSig {
                    fy: ou.fy,
                    kpos: ou.kp,
                    gk: UK_GEN | gd.module as u64 << 32 | gd.node as u64,
                    k0: ou.k0,
                    vf: vf,
                };
                let ok = self.bc_uni_sig_walk(u, &mut sg, ty, false, true, depth + 1);
                ou.kp = sg.kpos;
                return ok;
            }
        }
        if y.kind == TypeKind::TYPE_REFERENCE {
            if !n.is_ref_type() {
                return false;
            }
            // Safety: `ou.fy` points to the live signature `Ty` borrowed by the caller's walk.
            self.bc_uni_outer_at(
                ow,
                u,
                m,
                n.as_data.indirect_type.lifetime,
                tn,
                0,
                unsafe &*ou.fy,
                &mut ou.kp,
                ou.k0,
                vf,
            );
            let iv = ast::pick(y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8, UA_CO | UA_CONTRA, vf);
            return self.bc_uni_outer(ow, u, m, n.as_data.indirect_type.ty, y.as_data.elem, ou, iv, depth + 1);
        }
        if y.kind == TypeKind::TYPE_POINTER {
            return n.kind == NodeKind::NODE_POINTER_TYPE && self.bc_uni_outer(
                ow,
                u,
                m,
                n.as_data.indirect_type.ty,
                y.as_data.elem,
                ou,
                UA_CO | UA_CONTRA,
                depth + 1,
            );
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return n.kind == NodeKind::NODE_ARRAY_TYPE && self.bc_uni_outer(
                ow,
                u,
                m,
                n.as_data.array_type.element,
                y.as_data.arr.elem,
                ou,
                vf,
                depth + 1,
            );
        }
        if y.fn_sig() || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_SLICE {
            return false;
        }
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(ty, &mut d, &mut nargs) {
            return true;
        }
        return self.bc_uni_walk_decl(ow, u, m, NODE_NONE, tn, ty, d, nargs, vf, depth, Some(ou));
    }

    fn bc_uni_outer_key(self: &Self, u: &mut UniSt, gk: u64, j: u32, fy: &Ty, kp: &mut u32, k0: usize, vf: u64) {
        let c = self.ast_ref().sig_lt_class(fy, *kp);
        *kp += 1;
        if c < LC_OUTER || c == LC_TOO_MANY {
            return;
        }
        let g = k0 + 2 * (c - LC_OUTER) as usize;
        if g >= u.keys.len() {
            return;
        }
        u.keys.set(g + 1, u.keys[g + 1] | vf);
        if u.keys[g] == 0 {
            u.keys.set(g, gk);
            u.keys.set(g + 1, u.keys[g + 1] | j as u64);
        }
    }

    fn bc_uni_outer_at(
        self: &Self,
        ow: &bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        lt: NodeId,
        at: NodeId,
        slot: u32,
        fy: &Ty,
        kp: &mut u32,
        k0: usize,
        vf: u64,
    ) {
        let c = self.ast_ref().sig_lt_class(fy, *kp);
        *kp += 1;
        if c < LC_OUTER || c == LC_TOO_MANY {
            return;
        }
        let g = k0 + 2 * (c - LC_OUTER) as usize;
        if g >= u.keys.len() {
            return;
        }
        u.keys.set(g + 1, u.keys[g + 1] | vf);
        if u.keys[g] != 0 {
            return;
        }
        let k1 = u.keys.len();
        self.bc_uni_ltkey(ow, u, m, lt, at, slot, 0);
        let key = u.keys[k1];
        let aux = u.keys[k1 + 1];
        u.keys.truncate(k1);
        if key >> 63 != 0 {
            u.keys.set(g, key);
            u.keys.set(g + 1, u.keys[g + 1] | aux);
        }
    }

    fn bc_uni_gen_index(self: &Self, d: DefId, g: DefId) u32 {
        if g.module != d.module {
            return UNI_NONE;
        }
        let gs = self.mod_ast_ref(d.module).ext(d.node).aggregate.generics;
        for i in 0..gs.len {
            if self.mod_ast_ref(d.module).list(gs)[i as usize] == g.node {
                return i;
            }
        }
        return UNI_NONE;
    }

    fn bc_uni_field(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        pty: TypeId,
        fnode: NodeId,
        fty: TypeId,
        pos: &mut Vector<u32>,
        mark: usize,
    ) bool {
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if fnode == NODE_NONE || !self.bc_uni_decl(pty, &mut d, &mut nargs) {
            return false;
        }
        let w0 = u.wdecl;
        let k0 = u.keys.len();
        let a0 = u.wargs.len();
        u.wdecl = d;
        for i in 0..nargs {
            u.wargs.push(self.bc_uni_arg(pty, i));
        }
        let mut wa = replace(&mut u.wargs, Vector::<TypeId>::new());
        let mut own = Vector::<TypeId>::new();
        for i in a0..wa.len() {
            own.push(wa[i]);
        }
        wa.truncate(a0);
        u.wargs = own;
        let ok = self.bc_uni_walk(ow, u, d.module, NODE_NONE, fnode, fty, 0, 0);
        u.wargs = wa;
        u.wdecl = w0;
        if !ok {
            u.keys.truncate(k0);
            return false;
        }
        let da = self.mod_ast_ref(d.module);
        let lts = da.lifetimes_of(d.node);
        let pl = pos.len();
        let mut i = k0;
        while i + 1 < u.keys.len() {
            let key = u.keys[i];
            let aux = u.keys[i + 1];
            i += 2;
            if key == UK_STATIC {
                pos.push(POS_STATIC);
                continue;
            }
            let mut at = POS_NONE;
            if key >> 63 != 0 {
                for k in 0..lts.len {
                    if ow.lt_tok(d.module, da.list(lts)[k as usize]) == key {
                        at = (mark + k as usize) as u32;
                    }
                }
            } else if (key & UK_GEN) != 0 {
                let gi = self.bc_uni_gen_index(
                    d,
                    DefId { module: (key >> 32 & 0xFFFFFF) as ModuleId, node: (key & 0xFFFFFFFFu64) as NodeId },
                );
                if gi != UNI_NONE && gi < nargs {
                    let mut off = lts.len;
                    for g in 0..gi {
                        off += self.bc_uni_len(self.bc_uni_arg(pty, g), 0);
                    }
                    at = (mark + (off + (aux & 0xFFFF) as u32) as usize) as u32;
                }
            }
            if at == POS_NONE || at as usize >= pl {
                pos.truncate(pl);
                u.keys.truncate(k0);
                return false;
            }
            pos.push(pos[at as usize]);
        }
        u.keys.truncate(k0);
        let cnt = pos.len() - pl;
        for j in 0..cnt {
            pos.set(mark + j, pos[pl + j]);
        }
        pos.truncate(mark + cnt);
        return true;
    }

    fn bc_uni_field_node(self: &Self, ty: TypeId, variant: NodeId, pj: &ir::Projection) NodeId {
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(ty, &mut d, &mut nargs) {
            return NODE_NONE;
        }
        let da = self.mod_ast_ref(d.module);
        let ms = if variant != NODE_NONE {
            da.at_const(variant).as_data.variant.payload
        } else {
            da.ext(d.node).aggregate.members
        };
        let mut mn = NODE_NONE;
        if pj.sub != NODE_NONE {
            for j in 0..ms.len {
                if da.list(ms)[j as usize] == pj.sub {
                    mn = pj.sub;
                }
            }
        } else if pj.data < ms.len {
            mn = da.list(ms)[pj.data as usize];
        }
        if mn != NODE_NONE && da.at_const(mn).kind == NodeKind::NODE_FIELD {
            return da.at_const(mn).as_data.field.ty;
        }
        return mn;
    }

    fn bc_uni_project(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        o: u32,
        p: ir::PlaceId,
        out: &mut Vector<u32>,
    ) bool {
        let mark = out.len();
        if u.opq[o as usize] {
            return false;
        }
        for i in 0..u.cnt[o as usize] {
            out.push(u.base[o as usize] + i);
        }
        let pl = body.place(p);
        let mut ty = body.local(pl.base).ty;
        let mut variant = NODE_NONE;
        for k in 0..pl.proj_len {
            let pj = body.proj(pl.proj_start + k);
            let y = *self.type_at(ty);
            if pj.kind == ir::PJ_DEREF || pj.kind == ir::PJ_INDEX_OP || pj.kind == ir::PJ_INDEX_CONST {
                let mut d = DefId { module: 0, node: NODE_NONE };
                let mut nargs: u32 = 0;
                let view = pj.kind != ir::PJ_DEREF && self.bc_uni_decl(ty, &mut d, &mut nargs) && self.bc_uni_view(
                    d.module,
                    d.node,
                );
                if y.kind == TypeKind::TYPE_REFERENCE && pj.kind == ir::PJ_DEREF || view {
                    for j in mark..out.len() - 1 {
                        out.set(j, out[j + 1]);
                    }
                    out.truncate(out.len() - 1);
                } else if y.kind == TypeKind::TYPE_POINTER {
                    out.truncate(mark);
                    for _j in 0..self.bc_uni_len(pj.ty, 0) {
                        out.push(POS_NONE);
                    }
                } else if y.kind != TypeKind::TYPE_ARRAY && !y.is_vec() {
                    return false;
                }
            } else if pj.kind == ir::PJ_DOWNCAST {
                variant = pj.sub;
            } else if pj.kind == ir::PJ_FIELD {
                if !self.bc_uni_field(ow, u, ty, self.bc_uni_field_node(ty, variant, &pj), pj.ty, out, mark) {
                    return false;
                }
                variant = NODE_NONE;
            } else {
                return false;
            }
            ty = pj.ty;
        }
        return out.len() - mark == self.bc_uni_len(pl.ty, 0) as usize;
    }

    fn bc_uni_through(self: &Self, body: &ir::CoreBody, p: ir::PlaceId) bool {
        let pl = body.place(p);
        let mut ty = body.local(pl.base).ty;
        for k in 0..pl.proj_len {
            let pj = body.proj(pl.proj_start + k);
            let mut d = DefId { module: 0, node: NODE_NONE };
            let mut nargs: u32 = 0;
            if pj.kind == ir::PJ_DEREF && self.type_at(ty).kind == TypeKind::TYPE_REFERENCE || (pj.kind == ir::PJ_INDEX_OP || pj.kind == ir::PJ_INDEX_CONST) && self.bc_uni_decl(
                ty,
                &mut d,
                &mut nargs,
            ) && self.bc_uni_view(d.module, d.node) {
                return true;
            }
            ty = pj.ty;
        }
        return false;
    }

    fn bc_uni_locate(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        c: TypeId,
        src: &Vector<u32>,
        at: usize,
        w: TypeId,
        out: &mut Vector<u32>,
        depth: i32,
    ) u32 {
        let lc = self.bc_uni_len(c, 0);
        if depth > 4 || lc > UNI_SLOTS_MAX || at + lc as usize > src.len() {
            return 0;
        }
        if c == w {
            for i in 0..lc {
                out.push(src[at + i as usize]);
            }
            return 1;
        }
        let y = *self.type_at(c);
        if y.kind == TypeKind::TYPE_REFERENCE {
            return self.bc_uni_locate(ow, u, y.as_data.elem, src, at + 1, w, out, depth + 1);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.bc_uni_locate(ow, u, y.as_data.arr.elem, src, at, w, out, depth + 1);
        }
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(c, &mut d, &mut nargs) {
            return 0;
        }
        let mut n: u32 = 0;
        let mut off = self.mod_ast_ref(d.module).lifetimes_of(d.node).len as usize;
        for i in 0..nargs {
            let ai = self.bc_uni_arg(c, i);
            n += self.bc_uni_locate(ow, u, ai, src, at + off, w, out, depth + 1);
            off += self.bc_uni_len(ai, 0) as usize;
        }
        let dn = *self.mod_ast_ref(d.module).at_const(d.node);
        if dn.kind == NodeKind::NODE_STRUCT {
            let ms = self.mod_ast_ref(d.module).ext(d.node).aggregate.members;
            for j in 0..ms.len {
                let fd = self.mod_ast_ref(d.module).list(ms)[j as usize];
                if self.mod_ast_ref(d.module).at_const(fd).kind != NodeKind::NODE_FIELD {
                    continue;
                }
                let mark = out.len();
                for i in 0..lc {
                    out.push(src[at + i as usize]);
                }
                if self.bc_uni_field(ow, u, c, self.mod_ast_ref(d.module).at_const(fd).as_data.field.ty, w, out, mark) {
                    n += 1;
                } else {
                    out.truncate(mark);
                }
            }
        }
        return n;
    }

    fn bc_uni_map(self: &Self, ow: &mut bfx::Owner, u: &mut UniSt, body: &ir::CoreBody, f: &bfx::BodyFacts, k: u32) u64 {
        if u.emap[k as usize] != EM_NONE {
            return u.emap[k as usize];
        }
        let e = *f.subsets.at(k as usize);
        let mut tor = e.to;
        if e.to < f.nuniversal {
            let l = u.phl[e.to as usize];
            tor = if l == bfx::BF_NONE {
                bfx::BF_NONE
            } else {
                f.local_origin[l as usize]
            };
        }
        let mut r = EM_COARSE;
        if tor != bfx::BF_NONE && !u.opq[e.from as usize] && !u.opq[tor as usize] {
            let start = u.pairs.len();
            let mut pa = replace(&mut u.pa, Vector::<u32>::new());
            let mut pb = replace(&mut u.pb, Vector::<u32>::new());
            let mut pc = replace(&mut u.pc, Vector::<u32>::new());
            pa.truncate(0);
            pb.truncate(0);
            pc.truncate(0);
            if self.bc_uni_map_op(ow, u, body, f, &e, tor, &mut pa, &mut pb, &mut pc) {
                r = start as u64 << 32 | (u.pairs.len() - start) as u64;
            } else {
                u.pairs.truncate(start);
            }
            u.pa = pa;
            u.pb = pb;
            u.pc = pc;
        }
        u.emap.set(k as usize, r);
        return r;
    }

    fn bc_uni_dest(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        tor: u32,
        tl: u32,
        p: ir::PlaceId,
        pb: &mut Vector<u32>,
        pc: &mut Vector<u32>,
    ) u32 {
        pb.truncate(0);
        if body.place(p).base == tl {
            if self.bc_uni_project(ow, u, body, tor, p, pb) {
                return 1;
            }
            pb.truncate(0);
            return 0;
        }
        pc.truncate(0);
        for i in 0..u.cnt[tor as usize] {
            pc.push(u.base[tor as usize] + i);
        }
        return self.bc_uni_locate(ow, u, body.local(tl).ty, pc, 0, body.place(p).ty, pb, 0);
    }

    // Maps one `SubsetAt` edge's source origin `e.from` to target origin `tor` at fine slot
    // granularity by inspecting the Core IR statement or call at `e.point` and appending `(src, dst)`
    // slot pairs to `u.pairs`. Returns `false` so the caller falls back to coarse all-to-all flow.
    fn bc_uni_map_op(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        f: &bfx::BodyFacts,
        e: &bfx::SubsetAt,
        tor: u32,
        pa: &mut Vector<u32>,
        pb: &mut Vector<u32>,
        pc: &mut Vector<u32>,
    ) bool {
        let xl = f.origin_local[e.from as usize];
        let tl = f.origin_local[tor as usize];
        let mut si: u32 = 0;
        let blk = body.block(self.bc_uni_site(f, e.point, &mut si) as u32);
        if si >= blk.stmt_len {
            return blk.term.kind == ir::TM_CALL && self.bc_uni_map_call(
                ow,
                u,
                body,
                e,
                xl,
                tor,
                tl,
                &blk.term,
                pa,
                pb,
                pc,
            );
        }
        let st = body.stmt(blk.stmt_start + si);
        if st.kind != ir::ST_ASSIGN {
            return false;
        }
        // Reference/reborrow/slice assignments: handle reverse flow through reborrowed places and
        // forward lifetime-slot shifting by +1 for the newly created reference layer.
        let rv = body.rvalue(st.rvalue);
        let dty = body.place(st.place).ty;
        let mut q: ir::PlaceId = ir::IR_NONE;
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_SLICE {
            q = rv.a;
        } else if rv.kind == ir::RV_USE && rv.b != 0 {
            let op = body.operand(rv.a);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                q = op.data;
            }
        }
        if q != ir::IR_NONE && rv.kind != ir::RV_SLICE && body.place(st.place).base == xl && body.place(q).base == tl {
            if !self.bc_uni_project(ow, u, body, e.from, st.place, pa) || !self.bc_uni_project(ow, u, body, tor, q, pb) || pa.len() != pb.len() + 1 {
                return false;
            }
            for i in 0..pb.len() {
                u.pair(pa[i + 1], pb[i]);
            }
            return true;
        }
        let nc = self.bc_uni_dest(ow, u, body, tor, tl, st.place, pb, pc);
        let lv = self.bc_uni_len(dty, 0) as usize;
        if nc == 0 || pb.len() != nc as usize * lv {
            return false;
        }
        if q != ir::IR_NONE {
            if body.place(q).base != xl {
                return false;
            }
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, e.from, q, pa) {
                return false;
            }
            if rv.kind == ir::RV_SLICE {
                pc.truncate(0);
                let mut d = DefId { module: 0, node: NODE_NONE };
                let mut nargs: u32 = 0;
                if !self.bc_uni_decl(dty, &mut d, &mut nargs) || nargs != 1 {
                    return false;
                }
                let elem = self.bc_uni_arg(dty, 0);
                let le = self.bc_uni_len(elem, 0) as usize;
                let ne = self.bc_uni_locate(ow, u, body.place(q).ty, pa, 0, elem, pc, 0) as usize;
                if le + 1 != lv || ne == 0 && le != 0 {
                    return false;
                }
                for c in 0..nc as usize {
                    for j in 0..ne {
                        for i in 0..le {
                            u.pair(pc[j * le + i], pb[c * lv + 1 + i]);
                        }
                    }
                }
                return true;
            }
            if pa.len() + 1 != lv {
                return false;
            }
            for c in 0..nc as usize {
                for i in 0..pa.len() {
                    u.pair(pa[i], pb[c * lv + 1 + i]);
                }
            }
            return true;
        }
        // Direct copies/casts/coercions (including `dyn` unsizing) and aggregate/closure field packing.
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_REPEAT || rv.kind == ir::RV_DYN {
            let op = body.operand(rv.a);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || body.place(op.data).base != xl {
                return false;
            }
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, e.from, op.data, pa) {
                return false;
            }
            if rv.kind == ir::RV_DYN {
                let qty = body.place(op.data).ty;
                let qy = *self.type_at(qty);
                if qy.kind == TypeKind::TYPE_DYN && pa.len() == lv {
                    for c in 0..nc as usize {
                        for i in 0..lv {
                            u.pair(pa[i], pb[c * lv + i]);
                        }
                    }
                    return true;
                }
                let start = if qy.kind == TypeKind::TYPE_REFERENCE && self.ast_ref().dyn_fn_sig(self.type_at(dty)) == TYPE_NONE {
                    1usize
                } else {
                    0usize
                };
                for c in 0..nc as usize {
                    if start == 1 && pa.len() != 0 && lv != 0 {
                        u.pair(pa[0], pb[c * lv]);
                    }
                    for i in start..pa.len() {
                        for j in 0..lv {
                            u.pair(pa[i], pb[c * lv + j]);
                        }
                    }
                }
                return true;
            }
            if pa.len() != lv {
                return false;
            }
            for c in 0..nc as usize {
                for i in 0..lv {
                    u.pair(pa[i], pb[c * lv + i]);
                }
            }
            return true;
        }
        if rv.kind == ir::RV_AGGREGATE || rv.kind == ir::RV_CLOSURE {
            let mut hit = false;
            for i in 0..rv.b {
                let oi = body.oper_arg((rv.a + i) as usize);
                if oi == ir::IR_NONE {
                    continue;
                }
                let op = body.operand(oi);
                if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || body.place(op.data).base != xl {
                    continue;
                }
                hit = true;
                pa.truncate(0);
                if !self.bc_uni_project(ow, u, body, e.from, op.data, pa) {
                    return false;
                }
                for c in 0..nc as usize {
                    if rv.kind == ir::RV_CLOSURE {
                        for s in 0..pa.len() {
                            for j in 0..lv {
                                u.pair(pa[s], pb[c * lv + j]);
                            }
                        }
                        continue;
                    }
                    pc.truncate(0);
                    for j in 0..lv {
                        pc.push(pb[c * lv + j]);
                    }
                    if rv.c != ir::AGG_ARRAY {
                        let mut fnode = NODE_NONE;
                        let mut d = DefId { module: 0, node: NODE_NONE };
                        let mut nargs: u32 = 0;
                        if self.bc_uni_decl(dty, &mut d, &mut nargs) {
                            let da = self.mod_ast_ref(d.module);
                            let ms = if rv.c == ir::AGG_VARIANT {
                                da.at_const(rv.item.node).as_data.variant.payload
                            } else {
                                da.ext(d.node).aggregate.members
                            };
                            if i < ms.len {
                                fnode = da.list(ms)[i as usize];
                                if da.at_const(fnode).kind == NodeKind::NODE_FIELD {
                                    fnode = da.at_const(fnode).as_data.field.ty;
                                }
                            }
                        }
                        if !self.bc_uni_field(ow, u, dty, fnode, body.place(op.data).ty, pc, 0) {
                            return false;
                        }
                    }
                    if pc.len() != pa.len() {
                        return false;
                    }
                    for s in 0..pa.len() {
                        u.pair(pa[s], pc[s]);
                    }
                }
            }
            return hit;
        }
        return false;
    }

    fn bc_uni_arg_keys(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        ext: NodeId,
        pn: NodeId,
        qty: TypeId,
    ) bool {
        let tn = self.bc_uni_unself(m, ext, pn);
        if tn == NODE_NONE {
            return false;
        }
        let n = *self.mod_ast_ref(m).at_const(tn);
        let yk = self.type_at(qty).kind;
        if n.is_ref_type() && yk != TypeKind::TYPE_REFERENCE && yk != TypeKind::TYPE_POINTER {
            return self.bc_uni_walk(ow, u, m, ext, n.as_data.indirect_type.ty, qty, UA_BEHIND, 0);
        }
        return self.bc_uni_walk(ow, u, m, ext, tn, qty, 0, 0);
    }

    fn bc_uni_gen_open(self: &Self, g: DefId) bool {
        let ga = self.mod_ast_ref(g.module);
        if ga.at_const(g.node).kind == NodeKind::NODE_INTERFACE {
            return ga.ext(g.node).interface_def.generics.len != 0 || ga.lifetimes_of(g.node).len != 0;
        }
        let bs = ga.ext(g.node).generic_param.bounds;
        for i in 0..bs.len {
            let b = *ga.at_const(ga.list(bs)[i as usize]);
            if b.kind != NodeKind::NODE_TYPE_PATH || ga.at_const(ga.list(bs)[i as usize]).as_data.type_path.args.len != 0 {
                return true;
            }
        }
        for w in 0..ga.where_bounds.len() {
            if ga.where_scope(w, g.node, NODE_NONE) != WHERE_NONE {
                return true;
            }
        }
        return false;
    }

    fn bc_uni_take(self: &Self, ow: &bfx::Owner, u: &mut UniSt, rel: u64, key: u64, aux: u64, dst: u32) {
        if dst >= POS_STATIC {
            return;
        }
        let gen = (key & UK_GEN) != 0 && key >> 63 == 0;
        let open = gen && self.bc_uni_gen_open(
            DefId { module: (key >> 32 & 0xFFFFFF) as ModuleId, node: (key & 0xFFFFFFFFu64) as NodeId },
        );
        let lt = key >> 63 != 0 || (key & UK_EL) != 0 || key == UK_STATIC;
        let mut toks = replace(&mut u.toks, Vector::<u64>::new());
        toks.truncate(0);
        if key >> 63 != 0 {
            toks.push(key);
            ow.rel_widen(rel, true, &mut toks);
        }
        let mut i: usize = 0;
        while i + 2 < u.bind.len() {
            let bk = u.bind[i];
            let ba = u.bind[i + 1];
            let src = u.bind[i + 2] as u32;
            i += 3;
            let bgen = (bk & UK_GEN) != 0 && bk >> 63 == 0;
            let ok = open || bk == UK_ANY || bgen && self.bc_uni_gen_open(
                DefId { module: (bk >> 32 & 0xFFFFFF) as ModuleId, node: (bk & 0xFFFFFFFFu64) as NodeId },
            ) || bk == key && (!gen || (ba & 0xFFFF) == (aux & 0xFFFF)) || lt && (bk == UK_STATIC || toks.contains(&bk));
            if ok {
                u.pair(src, dst);
            }
        }
        u.toks = toks;
    }

    fn bc_uni_first(
        self: &Self,
        ow: &bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        ext: NodeId,
        tn0: NodeId,
        depth: i32,
        first: &mut u64,
    ) u32 {
        let tn = self.bc_uni_unself(m, ext, tn0);
        if tn == NODE_NONE || depth > 6 {
            return 0;
        }
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tn);
        if n.has_lt_slot() {
            self.bc_uni_firstkey(ow, u, m, n.as_data.indirect_type.lifetime, tn, 0, first);
            return 1 + self.bc_uni_first(ow, u, m, ext, n.as_data.indirect_type.ty, depth + 1, first);
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.bc_uni_first(ow, u, m, ext, n.as_data.array_type.element, depth + 1, first);
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            let mut c: u32 = 0;
            for i in 0..es.len {
                c += self.bc_uni_first(ow, u, m, ext, a.list(es)[i as usize], depth + 1, first);
            }
            return c;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return 0;
        }
        let d = a.path_def(tn);
        let mut nlt: u32 = 0;
        if d.node != NODE_NONE && self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_GENERIC_PARAM {
            nlt = self.mod_ast_ref(d.module).lifetimes_of(d.node).len;
        }
        let args = a.at_const(tn).as_data.type_path.args;
        let mut c: u32 = 0;
        let mut named: u32 = 0;
        for i in 0..args.len {
            let aid = a.list(args)[i as usize];
            if a.at_const(aid).kind == NodeKind::NODE_LIFETIME {
                if named < nlt {
                    self.bc_uni_firstkey(ow, u, m, aid, tn, named, first);
                    named += 1;
                }
            } else {
                c += self.bc_uni_first(ow, u, m, ext, aid, depth + 1, first);
            }
        }
        if named < nlt {
            self.bc_uni_firstkey(ow, u, m, NODE_NONE, tn, named, first);
        }
        return c + nlt;
    }

    fn bc_uni_firstkey(
        self: &Self,
        ow: &bfx::Owner,
        u: &mut UniSt,
        m: ModuleId,
        lt: NodeId,
        at: NodeId,
        slot: u32,
        first: &mut u64,
    ) {
        if *first != 0 {
            return;
        }
        let k0 = u.keys.len();
        self.bc_uni_ltkey(ow, u, m, lt, at, slot, 0);
        *first = u.keys[k0];
        u.keys.truncate(k0);
    }

    fn bc_uni_call_keys(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        term: &ir::Terminator,
        rel: &mut u64,
    ) bool {
        u.ka.truncate(0);
        u.kof.truncate(0);
        *rel = 0;
        let c = term.callee;
        if c.node == NODE_NONE {
            return self.bc_uni_fn_keys(u, body, term);
        }
        let cm = c.module;
        let ca = self.mod_ast_ref(cm);
        let fnn = *ca.at_const(c.node);
        if fnn.kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let ps = ca.ext(c.node).function.params;
        let rets = ca.ext(c.node).function.returns;
        let mut ext = ca.container_of(c.node);
        if ext != NODE_NONE && ca.at_const(ext).kind != NodeKind::NODE_EXTEND && ca.at_const(ext).kind != NodeKind::NODE_INTERFACE {
            ext = NODE_NONE;
        }
        *rel = ow.callee_rel(c);
        let mut etok: u64 = 0;
        let mut inputs: u32 = 0;
        for i in 0..ps.len {
            let pid = ca.list(ps)[i as usize];
            let mut first: u64 = 0;
            let cnt = self.bc_uni_first(ow, u, cm, ext, ca.slot_type_node(pid), 0, &mut first);
            if i == 0 && cnt != 0 && tc::span_is(
                self.mod_src(cm),
                ca.at_const(ca.at_const(pid).as_data.parameter.name).as_data.name.text,
                "self",
            ) {
                etok = first;
                inputs = 1;
                break;
            }
            if cnt != 0 {
                etok = first;
            }
            inputs += cnt;
        }
        if inputs != 1 {
            etok = 0;
        }
        for j in 0..term.args_len {
            u.kof.push(u.ka.len() as u32);
            let oi = body.oper_arg((term.args_start + j) as usize);
            if j >= ps.len || oi == ir::IR_NONE {
                continue;
            }
            let op = body.operand(oi);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                continue;
            }
            let k0 = u.keys.len();
            let qty = body.place(op.data).ty;
            if !self.bc_uni_arg_keys(ow, u, cm, ext, ca.slot_type_node(ca.list(ps)[j as usize]), qty) || u.keys.len() - k0 != 2 * self.bc_uni_len(
                qty,
                0,
            ) as usize {
                u.keys.truncate(k0);
                return false;
            }
            for i in k0..u.keys.len() {
                u.ka.push(u.keys[i]);
            }
            u.keys.truncate(k0);
        }
        for d in 0..term.dests_len {
            u.kof.push(u.ka.len() as u32);
            if d >= rets.len {
                continue;
            }
            let dty = body.place(body.dest_arg((term.dests_start + d) as usize)).ty;
            let k0 = u.keys.len();
            if !self.bc_uni_walk(ow, u, cm, ext, ca.slot_type_node(ca.list(rets)[d as usize]), dty, 0, 0) || u.keys.len() - k0 != 2 * self.bc_uni_len(
                dty,
                0,
            ) as usize {
                u.keys.truncate(k0);
                return false;
            }
            for i in 0..(u.keys.len() - k0) / 2 {
                let mut key = u.keys[k0 + 2 * i];
                if key >> 63 == 0 && (key & UK_EL) != 0 {
                    if etok == 0 {
                        u.keys.truncate(k0);
                        return false;
                    }
                    key = etok;
                }
                u.ka.push(key);
                u.ka.push(u.keys[k0 + 2 * i + 1]);
            }
            u.keys.truncate(k0);
        }
        u.kof.push(u.ka.len() as u32);
        for i in 0..u.ka.len() / 2 {
            if u.ka[2 * i] == UK_OPQ {
                return false;
            }
        }
        return true;
    }

    fn bc_uni_fn_keys(self: &Self, u: &mut UniSt, body: &ir::CoreBody, term: &ir::Terminator) bool {
        if term.a == ir::IR_NONE {
            return false;
        }
        let fo = body.operand(term.a);
        if fo.kind != ir::OP_COPY && fo.kind != ir::OP_MOVE {
            return false;
        }
        let a = self.ast_ref();
        let mut fy = *self.type_at(body.place(fo.data).ty);
        if fy.kind == TypeKind::TYPE_DYN && a.dyn_fn_sig(&fy) != TYPE_NONE {
            fy = *self.type_at(a.dyn_fn_sig(&fy));
        }
        if !fy.fn_sig() || self.bc_uni_wide(&fy) {
            return false;
        }
        let it = *a.instance(fy.as_data.fnp.sig);
        let nres = it.module as u32;
        let npar = it.decl;
        let ncls = a.sig_lt_len(&fy);
        let mut nrpos: u32 = 0;
        for r in 0..nres {
            if !self.bc_uni_fn_walk(u, &fy, a.sig_at(&fy, true, r), false, &mut nrpos, ncls, false) {
                return false;
            }
        }
        let mut npos = nrpos;
        for p in 0..npar {
            if !self.bc_uni_fn_walk(u, &fy, a.sig_at(&fy, false, p), false, &mut npos, ncls, false) {
                return false;
            }
        }
        let single = ncls == 0 && npos - nrpos == 1;
        let mut kp = nrpos;
        for j in 0..term.args_len {
            u.kof.push(u.ka.len() as u32);
            if j >= npar {
                continue;
            }
            let pt = a.sig_at(&fy, false, j);
            let k0 = u.keys.len();
            let oi = body.oper_arg((term.args_start + j) as usize);
            let ok = self.bc_uni_fn_walk(u, &fy, pt, true, &mut kp, ncls, single);
            let mut lq: usize = 0;
            if oi != ir::IR_NONE && (body.operand(oi).kind == ir::OP_COPY || body.operand(oi).kind == ir::OP_MOVE) {
                lq = self.bc_uni_len(body.place(body.operand(oi).data).ty, 0) as usize;
            }
            if !ok || u.keys.len() - k0 != 2 * lq && lq != 0 {
                u.keys.truncate(k0);
                return false;
            }
            if lq != 0 {
                for i in k0..u.keys.len() {
                    u.ka.push(u.keys[i]);
                }
            }
            u.keys.truncate(k0);
        }
        kp = 0;
        for d in 0..term.dests_len {
            u.kof.push(u.ka.len() as u32);
            if d >= nres {
                continue;
            }
            let k0 = u.keys.len();
            let dty = body.place(body.dest_arg((term.dests_start + d) as usize)).ty;
            if !self.bc_uni_fn_walk(u, &fy, a.sig_at(&fy, true, d), true, &mut kp, ncls, single) || u.keys.len() - k0 != 2 * self.bc_uni_len(
                dty,
                0,
            ) as usize {
                u.keys.truncate(k0);
                return false;
            }
            for i in k0..u.keys.len() {
                u.ka.push(u.keys[i]);
            }
            u.keys.truncate(k0);
        }
        u.kof.push(u.ka.len() as u32);
        return true;
    }

    fn bc_uni_sig_walk(self: &Self, u: &mut UniSt, sg: &mut UniSig, ty: TypeId, behind: bool, emit: bool, depth: i32) bool {
        if ty == TYPE_NONE {
            return true;
        }
        if depth > 16 {
            return false;
        }
        let y = *self.type_at(ty);
        let bf = ast::pick(behind, UA_BEHIND, 0u64);
        // Safety: `sg.fy` points to the live signature `Ty` borrowed by the caller's walk.
        let fy = unsafe &*sg.fy;
        if y.kind == TypeKind::TYPE_REFERENCE {
            if !self.bc_uni_sig_pos(u, sg, fy, emit, bf) {
                return false;
            }
            return self.bc_uni_sig_walk(u, sg, y.as_data.elem, true, emit, depth + 1);
        }
        if y.kind == TypeKind::TYPE_POINTER {
            return self.bc_uni_sig_walk(u, sg, y.as_data.elem, true, false, depth + 1);
        }
        if y.arr_like() {
            return self.bc_uni_sig_walk(u, sg, y.as_data.arr.elem, behind, emit, depth + 1);
        }
        if y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_DYN || y.fn_sig() {
            return false;
        }
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if self.bc_uni_decl(ty, &mut d, &mut nargs) {
            for _k in 0..self.mod_ast_ref(d.module).lifetimes_of(d.node).len {
                if !self.bc_uni_sig_pos(u, sg, fy, emit, UA_BEHIND) {
                    return false;
                }
            }
            for i in 0..nargs {
                if !self.bc_uni_sig_walk(u, sg, self.bc_uni_arg(ty, i), true, emit, depth + 1) {
                    return false;
                }
            }
            return true;
        }
        if sg.gk != 0 && emit {
            sg.slot += self.bc_uni_len(ty, 0);
        } else if emit && self.bc_uni_len(ty, 0) == 1 {
            u.keys.push(UK_TY | ty as u64);
            u.keys.push(bf);
        }
        return true;
    }

    fn bc_uni_sig_pos(self: &Self, u: &mut UniSt, sg: &mut UniSig, fy: &Ty, emit: bool, bf: u64) bool {
        if sg.gk != 0 && emit {
            self.bc_uni_outer_key(u, sg.gk, sg.slot, fy, &mut sg.kpos, sg.k0, sg.vf);
            sg.slot += 1;
            return true;
        }
        if emit && !self.bc_uni_fn_key(u, fy, sg.kpos, sg.ncls, sg.single, bf) {
            return false;
        }
        sg.kpos += 1;
        return true;
    }

    fn bc_uni_fn_walk(
        self: &Self,
        u: &mut UniSt,
        fy: &Ty,
        ty: TypeId,
        emit: bool,
        kpos: &mut u32,
        ncls: u32,
        single: bool,
    ) bool {
        let mut sg = UniSig { fy: fy, kpos: *kpos, ncls: ncls, single: single };
        let ok = self.bc_uni_sig_walk(u, &mut sg, ty, false, emit, 0);
        *kpos = sg.kpos;
        return ok;
    }

    fn bc_uni_fn_key(self: &Self, u: &mut UniSt, fy: &Ty, k: u32, ncls: u32, single: bool, bf: u64) bool {
        let mut key = UK_EL | 1u64 << 40 | k as u64;
        if ncls == 0 {
            if single {
                key = UK_EL | 1u64 << 41;
            }
        } else {
            let c = self.ast_ref().sig_lt_class(fy, k);
            if c == LC_TOO_MANY {
                return false;
            }
            if c == LC_STATIC {
                key = UK_STATIC;
            } else if c >= LC_OUTER {
                key = UK_EL | 1u64 << 42 | (c - LC_OUTER) as u64;
            } else if c >= LC_GROUP {
                key = UK_EL | 1u64 << 41 | (c - LC_GROUP) as u64;
            }
        }
        u.keys.push(key);
        u.keys.push(bf);
        return true;
    }

    // Maps universal-region slots across a `TM_CALL` terminator by binding argument slots of `xl`
    // against callee signature keys (`bc_uni_call_keys`) and routing matching keys into callable
    // environments, return destinations, and mutable/interior-mutable reference arguments of `tl`.
    fn bc_uni_map_call(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        e: &bfx::SubsetAt,
        xl: u32,
        tor: u32,
        tl: u32,
        term: &ir::Terminator,
        pa: &mut Vector<u32>,
        pb: &mut Vector<u32>,
        pc: &mut Vector<u32>,
    ) bool {
        // Bind signature lifetime keys for every argument originating from `xl` (and `dyn Fn` callee).
        let mut rel: u64 = 0;
        if !self.bc_uni_call_keys(ow, u, body, term, &mut rel) {
            return false;
        }
        u.bind.truncate(0);
        let mut hit = false;
        for j in 0..term.args_len {
            let oi = body.oper_arg((term.args_start + j) as usize);
            if oi == ir::IR_NONE {
                continue;
            }
            let op = body.operand(oi);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || body.place(op.data).base != xl {
                continue;
            }
            hit = true;
            let ks = u.kof[j as usize] as usize;
            let ke = u.kof[j as usize + 1] as usize;
            if ks == ke {
                continue;
            }
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, e.from, op.data, pa) || ke - ks != 2 * pa.len() {
                return false;
            }
            for i in 0..pa.len() {
                if pa[i] < POS_STATIC {
                    u.bind.push(u.ka[ks + 2 * i]);
                    u.bind.push(u.ka[ks + 2 * i + 1]);
                    u.bind.push(pa[i]);
                }
            }
        }
        let mut fl = bfx::BF_NONE;
        let mut off: usize = 0;
        let mut fp: ir::PlaceId = ir::IR_NONE;
        if term.callee.node == NODE_NONE && term.a != ir::IR_NONE {
            let fo = body.operand(term.a);
            if fo.kind == ir::OP_COPY || fo.kind == ir::OP_MOVE {
                let fy = *self.type_at(body.place(fo.data).ty);
                if fy.fn_sig() || fy.kind == TypeKind::TYPE_DYN && self.ast_ref().dyn_fn_sig(&fy) != TYPE_NONE {
                    fl = body.place(fo.data).base;
                    fp = fo.data;
                    if !fy.fn_sig() {
                        off = 1;
                    }
                }
            }
        }
        if fl == xl && off == 1 {
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, e.from, fp, pa) || pa.len() == 0 {
                return false;
            }
            u.bind.push(UK_ANY);
            u.bind.push(0);
            u.bind.push(pa[0]);
            hit = true;
        }

        if !hit {
            return fl == xl;
        }
        // Route bound outer-lifetime keys into the callable environment, call destinations, or out-parameters.
        if fl == tl {
            pa.truncate(0);
            if !self.bc_uni_project(ow, u, body, tor, fp, pa) {
                return false;
            }
            let mut i: usize = 0;
            while i + 2 < u.bind.len() {
                let g = off + (u.bind[i] & 0xFFFFFFFFu64) as usize;
                let outer = (u.bind[i] & (UK_EL | 1u64 << 42)) == (UK_EL | 1u64 << 42) && u.bind[i] >> 63 == 0;
                if outer && g < pa.len() {
                    u.pair(u.bind[i + 2] as u32, pa[g]);
                }
                i += 3;
            }
            return true;
        }
        let mut reached = false;
        for d in 0..term.dests_len {
            let ks = u.kof[(term.args_len + d) as usize] as usize;
            let ke = u.kof[(term.args_len + d) as usize + 1] as usize;
            let dp = body.dest_arg((term.dests_start + d) as usize);
            let lv = self.bc_uni_len(body.place(dp).ty, 0) as usize;
            if ks == ke || lv == 0 {
                continue;
            }
            let nc = self.bc_uni_dest(ow, u, body, tor, tl, dp, pb, pc) as usize;
            if nc == 0 {
                continue;
            }
            if pb.len() != nc * lv || ke - ks != 2 * lv {
                return false;
            }
            reached = true;
            for i in 0..lv {
                for cnd in 0..nc {
                    self.bc_uni_take(ow, u, rel, u.ka[ks + 2 * i], u.ka[ks + 2 * i + 1], pb[cnd * lv + i]);
                }
            }
        }
        for j in 0..term.args_len {
            let ks = u.kof[j as usize] as usize;
            let ke = u.kof[j as usize + 1] as usize;
            let oi = body.oper_arg((term.args_start + j) as usize);
            if ks == ke || oi == ir::IR_NONE {
                continue;
            }
            let op = body.operand(oi);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                continue;
            }
            let q = op.data;
            let qty = body.place(q).ty;
            let qy = *self.type_at(qty);
            let mut nc: usize = 0;
            let mut skip: usize = 0;
            pb.truncate(0);
            if body.place(q).base == tl {
                if !self.bc_uni_project(ow, u, body, tor, q, pb) {
                    return false;
                }
                nc = 1;
            } else if qy.kind == TypeKind::TYPE_REFERENCE {
                pc.truncate(0);
                for i in 0..u.cnt[tor as usize] {
                    pc.push(u.base[tor as usize] + i);
                }
                nc = self.bc_uni_locate(ow, u, body.local(tl).ty, pc, 0, qy.as_data.elem, pb, 0) as usize;
                skip = 1;
            } else {
                if self.bc_uni_interior(ow, u, body, tor, tl, qty, ks, (ke - ks) / 2, rel, pa, pb, pc) {
                    reached = true;
                }
                continue;
            }
            if nc == 0 {
                continue;
            }
            reached = true;
            let lq = (ke - ks) / 2;
            let lw = lq - skip;
            if pb.len() != nc * lw {
                return false;
            }
            for i in skip..lq {
                let key = u.ka[ks + 2 * i];
                let aux = u.ka[ks + 2 * i + 1];
                let gen = key >> 63 == 0 && (key & UK_GEN) != 0;
                if (aux & UA_BEHIND) == 0 && !(gen && self.bc_uni_gen_open(
                    DefId { module: (key >> 32 & 0xFFFFFF) as ModuleId, node: (key & 0xFFFFFFFFu64) as NodeId },
                )) {
                    continue;
                }
                for cnd in 0..nc {
                    self.bc_uni_take(ow, u, rel, key, aux, pb[cnd * lw + i - skip]);
                }
            }
        }
        return reached;
    }

    fn bc_uni_interior(
        self: &Self,
        ow: &mut bfx::Owner,
        u: &mut UniSt,
        body: &ir::CoreBody,
        tor: u32,
        tl: u32,
        qty: TypeId,
        ks: usize,
        lq: usize,
        rel: u64,
        pa: &mut Vector<u32>,
        pb: &mut Vector<u32>,
        pc: &mut Vector<u32>,
    ) bool {
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(qty, &mut d, &mut nargs) || self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_STRUCT {
            return false;
        }
        pa.truncate(0);
        for i in 0..u.cnt[tor as usize] {
            pa.push(u.base[tor as usize] + i);
        }
        pc.truncate(0);
        self.bc_uni_subtrees(body.local(tl).ty, 0, pc, 0);
        let da = self.mod_ast_ref(d.module);
        let ms = da.ext(d.node).aggregate.members;
        let mut hit = false;
        for j in 0..ms.len {
            let fd = da.list(ms)[j as usize];
            if da.at_const(fd).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let fnode = *da.at_const(da.at_const(fd).as_data.field.ty);
            if !fnode.has_lt_slot() {
                continue;
            }
            let mut c: usize = 0;
            while c + 1 < pc.len() {
                let sty = pc[c];
                let sat = pc[c + 1] as usize;
                c += 2;
                pb.truncate(0);
                for i in 0..lq {
                    pb.push(i as u32);
                }
                if !self.bc_uni_field(ow, u, qty, fnode.as_data.indirect_type.ty, sty, pb, 0) {
                    continue;
                }
                hit = true;
                for i in 0..pb.len() {
                    if pb[i] < POS_STATIC && sat + i < pa.len() {
                        let ai = pb[i] as usize;
                        self.bc_uni_take(ow, u, rel, u.ka[ks + 2 * ai], u.ka[ks + 2 * ai + 1], pa[sat + i]);
                    }
                }
            }
        }
        return hit;
    }

    fn bc_uni_subtrees(self: &Self, c: TypeId, at: u32, out: &mut Vector<u32>, depth: i32) {
        let lc = self.bc_uni_len(c, 0);
        if depth > 4 || lc == 0 || lc > UNI_SLOTS_MAX {
            return;
        }
        out.push(c);
        out.push(at);
        let y = *self.type_at(c);
        if y.kind == TypeKind::TYPE_REFERENCE {
            self.bc_uni_subtrees(y.as_data.elem, at + 1, out, depth + 1);
            return;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            self.bc_uni_subtrees(y.as_data.arr.elem, at, out, depth + 1);
            return;
        }
        let mut d = DefId { module: 0, node: NODE_NONE };
        let mut nargs: u32 = 0;
        if !self.bc_uni_decl(c, &mut d, &mut nargs) {
            return;
        }
        let mut off = at + self.mod_ast_ref(d.module).lifetimes_of(d.node).len;
        for i in 0..nargs {
            let ai = self.bc_uni_arg(c, i);
            self.bc_uni_subtrees(ai, off, out, depth + 1);
            off += self.bc_uni_len(ai, 0);
        }
    }

    pub(package) fn bc_names_lt(self: &Self, m: ModuleId, tyn: NodeId, nm: tok::Span, depth: i32) bool {
        if tyn == NODE_NONE || depth > 6 {
            return false;
        }
        let a = self.mod_ast_ref(m);
        let n = *a.at_const(tyn);
        if n.kind == NodeKind::NODE_LIFETIME {
            return tc::spans_eq2(self.mod_src(m), self.tc_lt_name_in(m, tyn), self.mod_src(m), nm);
        }
        if n.has_lt_slot() {
            return self.bc_names_lt(m, n.as_data.indirect_type.lifetime, nm, depth + 1) || self.bc_names_lt(
                m,
                n.as_data.indirect_type.ty,
                nm,
                depth + 1,
            );
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.bc_names_lt(m, n.as_data.array_type.element, nm, depth + 1);
        }
        let args = if n.kind == NodeKind::NODE_TYPE_PATH {
            a.at_const(tyn).as_data.type_path.args
        } else if n.kind == NodeKind::NODE_TUPLE_TYPE {
            n.as_data.array_literal.elements
        } else {
            NodeList { start: 0, len: 0 }
        };
        for i in 0..args.len {
            if self.bc_names_lt(m, a.list(args)[i as usize], nm, depth + 1) {
                return true;
            }
        }
        return false;
    }

    pub(module) const fn bc_uni_site(self: &Self, f: &bfx::BodyFacts, point: u32, si: &mut u32) usize {
        let mut lo: usize = 0;
        let mut hi = f.block_base.len();
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            if f.block_base[mid] <= point {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        *si = (point - f.block_base[lo]) / 2;
        return lo;
    }

    fn bc_uni_named(self: &Self, u: &mut UniSt, nm: tok::Span) u32 {
        if tc::span_is(self.source, nm, "'static") {
            return 0;
        }
        for i in 1..u.names.len() {
            if tc::spans_eq2(self.source, u.names[i], self.source, nm) {
                return i as u32;
            }
        }
        if u.look {
            return UNI_NONE;
        }
        return u.fresh(nm);
    }

    fn bc_uni_region(self: &Self, u: &mut UniSt, lt: NodeId, elide: u32, at: NodeId, slot: u32) u32 {
        let mut r = elide;
        if lt != NODE_NONE {
            r = self.bc_uni_named(u, self.tc_lt_name(lt));
        } else if elide == UNI_NONE && u.look {
            r = UNI_NONE;
            let key = at as u64 << 8 | slot as u64;
            let mut i: usize = 0;
            while i + 1 < u.pos.len() {
                if u.pos[i] == key {
                    r = u.pos[i + 1] as u32;
                }
                i += 2;
            }
        } else if elide == UNI_NONE {
            r = u.fresh(tok::Span { start: 0, end: 0 });
            if r != UNI_NONE {
                u.pos.push(at as u64 << 8 | slot as u64);
                u.pos.push(r);
            }
        } else if elide == UNI_UNSOURCED {
            r = UNI_NONE;
        }
        if u.first == UNI_NONE {
            u.first = r;
        }
        return r;
    }

    fn bc_uni_type(self: &Self, u: &mut UniSt, tyn: NodeId, behind: bool, elide: u32, depth: i32) u64 {
        if tyn == NODE_NONE || depth > 6 {
            return 0;
        }
        let a = self.ast_ref();
        let n = *a.at_const(tyn);
        if n.kind == NodeKind::NODE_REFERENCE_TYPE || n.kind == NodeKind::NODE_SLICE_TYPE {
            let r = self.bc_uni_region(u, n.as_data.indirect_type.lifetime, elide, tyn, 0);
            let inner = self.bc_uni_type(u, n.as_data.indirect_type.ty, true, elide, depth + 1);
            if r == UNI_NONE {
                return inner;
            }
            for x in 0..u.names.len() {
                if (inner >> x as u64 & 1u64) != 0 {
                    u.ol.set(x, u.ol[x] | 1u64 << r as u64);
                }
            }
            u.mark(r, behind);
            return inner | 1u64 << r as u64;
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.bc_uni_type(u, n.as_data.array_type.element, behind, elide, depth + 1);
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let mut m: u64 = 0;
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                m = m | self.bc_uni_type(u, a.list(es)[i as usize], behind, elide, depth + 1);
            }
            return m;
        }
        if n.kind == NodeKind::NODE_DYN_TYPE {
            let fm = self.bc_uni_fn(u, n.as_data.indirect_type.ty, behind, depth);
            if n.as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_NONE {
                u.mark(0, behind);
                return 1u64 | fm;
            }
            let r = self.bc_uni_region(u, n.as_data.indirect_type.lifetime, elide, tyn, 0);
            if r == UNI_NONE {
                return fm;
            }
            u.mark(r, behind);
            u.mark(r, true);
            return 1u64 << r as u64 | fm;
        }
        if n.kind == NodeKind::NODE_FUNCTION_TYPE {
            return self.bc_uni_fn(u, tyn, behind, depth);
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return 0;
        }
        if self.tc_path_is_self(self.cur_module(), tyn) {
            let ext = self.enclosing(self.cur_module(), self.icx.current_fn, NodeKind::NODE_EXTEND);
            if ext == NODE_NONE {
                return 0;
            }
            return self.bc_uni_type(u, a.ext(ext).extend_def.target_type, behind, elide, depth + 1);
        }
        let d = a.path_def(tyn);
        if d.node == NODE_NONE {
            return 0;
        }
        if self.mod_ast_ref(d.module).at_const(d.node).kind == NodeKind::NODE_GENERIC_PARAM {
            if d.module != self.cur_module() {
                return 0;
            }
            let mut gm = self.bc_uni_bounds(u, a.ext(d.node).generic_param.bounds, behind, elide, depth);
            for w in 0..a.where_bounds.len() {
                let sc = a.where_scope(w, d.node, self.icx.current_fn);
                if sc == WHERE_OWN || sc == WHERE_IN {
                    let pred = a.where_bounds.at(w).pred;
                    gm = gm | self.bc_uni_bounds(
                        u,
                        a.at_const(pred).as_data.where_predicate.bounds,
                        behind,
                        elide,
                        depth,
                    );
                }
            }
            return gm;
        }
        let mut m: u64 = 0;
        let mut named: u32 = 0;
        let args = a.at_const(tyn).as_data.type_path.args;
        for i in 0..args.len {
            let aid = a.list(args)[i as usize];
            if a.at_const(aid).kind == NodeKind::NODE_LIFETIME {
                named += 1;
                let r = self.bc_uni_region(u, aid, elide, tyn, named - 1);
                if r != UNI_NONE {
                    u.mark(r, behind);
                    m = m | 1u64 << r as u64;
                }
            } else {
                m = m | self.bc_uni_type(u, aid, behind, elide, depth + 1);
            }
        }
        let nlt = self.mod_ast_ref(d.module).lifetimes_of(d.node).len;
        for k in named..nlt {
            let r = self.bc_uni_region(u, NODE_NONE, elide, tyn, k);
            if r != UNI_NONE {
                u.mark(r, behind);
                m = m | 1u64 << r as u64;
            }
        }
        return m;
    }

    fn bc_uni_fn(self: &Self, u: &mut UniSt, fnn: NodeId, behind: bool, depth: i32) u64 {
        let a = self.ast_ref();
        if fnn == NODE_NONE || depth > 6 || a.at_const(fnn).kind != NodeKind::NODE_FUNCTION_TYPE {
            return 0;
        }
        let mut out = Vector::<tok::Span>::new();
        let ft = a.at_const(fnn).as_fn_type();
        for i in 0..ft.params.len + ft.returns.len {
            let sl = if i < ft.params.len {
                a.list(ft.params)[i as usize]
            } else {
                a.list(ft.returns)[(i - ft.params.len) as usize]
            };
            self.tc_typenode_lifetimes(self.cur_module(), a.slot_type_node(sl), &mut out, 0);
        }
        let bound = a.lifetimes_of(fnn);
        let mut m: u64 = 0;
        for i in 0..out.len() {
            let sp = out[i];
            let mut own = false;
            for k in 0..bound.len {
                own = own || tc::spans_eq2(self.source, self.tc_lt_name(a.list(bound)[k as usize]), self.source, sp);
            }
            let r = self.bc_uni_named(u, sp);
            if own || r == UNI_NONE {
                continue;
            }
            u.mark(r, behind);
            u.mark(r, true);
            m = m | 1u64 << r as u64;
        }
        return m;
    }

    fn bc_uni_bounds(self: &Self, u: &mut UniSt, bs: NodeList, behind: bool, elide: u32, depth: i32) u64 {
        let a = self.ast_ref();
        let mut m: u64 = 0;
        for i in 0..bs.len {
            let b = a.list(bs)[i as usize];
            if a.at_const(b).kind == NodeKind::NODE_FUNCTION_TYPE {
                m = m | self.bc_uni_fn(u, b, behind, depth);
                continue;
            }
            if a.at_const(b).kind != NodeKind::NODE_TYPE_PATH {
                continue;
            }
            let args = a.at_const(b).as_data.type_path.args;
            for j in 0..args.len {
                let aid = a.list(args)[j as usize];
                if a.at_const(aid).kind == NodeKind::NODE_LIFETIME {
                    let r = self.bc_uni_region(u, aid, elide, b, j);
                    if r != UNI_NONE {
                        u.mark(r, behind);
                        m = m | 1u64 << r as u64;
                    }
                } else {
                    m = m | self.bc_uni_type(u, aid, behind, elide, depth + 1);
                }
            }
        }
        return m;
    }
}
