// CTFE package entrypoints (`interp_new`), constant/item folding and deferral, static capture,
// `TypeInfo` and `@custom_attr` reflection, proof/lint probes, and `const fn` effect scanning.
import ir::interp::core as *;
import ir::interp::calls as *;
import ir::interp::exec as *;
import ir::interp::vm as *;
import atomic;
import std::spec::seq as *;
import std::parallel::sync as psy;
import ast::ast as *;
import module::loader as loader;
import ir::core as ir;
import ir::ctfe_vm as vm;
import ir::lower as irl;
import ir::layout as lay;
import borrowck::facts as bcf;
import lexer::token as tok;
import lexer::token_type as *;
import utils::persist as *;
import typechecker::render as rnd;

// Pre-resolved `TypeInfo`, `MemberInfo`, `AttrInfo`, `str`, and `Slice` types used while synthesizing `type_info<T>()`.
struct TiCx {
    pub(package) tim: ModuleId,
    pub(package) strm: ModuleId,
    pub(package) strn: NodeId,
    pub(package) slm: ModuleId,
    pub(package) sln: NodeId,
    pub(package) sty: TypeId,
    pub(package) kty: TypeId,
    pub(package) mety: TypeId,
    pub(package) mkty: TypeId,
    pub(package) mty: TypeId,
    pub(package) mesz: u64,
    pub(package) aety: TypeId,
    pub(package) aty: TypeId,
    pub(package) aesz: u64,
}

// Saved demand-task error and budget snapshot restored across speculative or nested item evaluations.
struct DSave {
    pub(package) trap: str<'static>,
    pub(package) kind: u8,
    pub(package) steps: u32,
    pub(package) nframes: u8,
    pub(package) span: tok::Span,
    pub(package) tcf: bool,
    pub(package) done: Set<u64>,
}

pub(package) fn interp_new(pkg: *const loader::Package) Interp {
    return Interp {
        pkg: pkg,
        max_steps: IT_DEFAULT_STEPS,
        max_slots: IT_DEFAULT_SLOTS,
        objs: UnsafeCell::<Vector<IObj>>::new(Vector::<IObj>::new()),
        defer_base: -1,
        defer_task: DTask { kind: DT_ITEM, id: 0, m: 0, node: NODE_NONE },
        pun_slot: -1,
        trap_kind: IT_TRAP_NONE,
        lsvc: lay::Svc::new(pkg),
        ext_ver: u64::MAX,
        call_memo: CallMemo::new(),
        bc_tab: vm_dispatch_tab(),
        pa_bc_owner: DefId { module: 0, node: NODE_NONE },
        pa_bc_prog: None,
        cur_item: loader::ITEM_NONE,
        cur_fn: DefId { module: 0, node: NODE_NONE },
        edge_item: loader::ITEM_NONE,
        edge_last: u64::MAX,
        elock_sem: psy::Semaphore::new(0),
        elock_state: UnsafeCell::<u64>::new(0),
        wl_own: -1,
        top_span: tok::Span { start: 0, end: 0 },
        trap_span: tok::Span { start: 0, end: 0 },
        reads_last: u64::MAX,
        entry_site: loader::CE_SITE_NONE,
        unsup_rv: 0xFF,
        unsup_term: 0xFF,
        unsup_callee: DefId { module: 0, node: NODE_NONE },
        unsup_span: tok::Span { start: 0, end: 0 },
        pa_kind: PA_PLAIN,
        pa_owner: DefId { module: 0, node: NODE_NONE },
        pa_span: tok::Span { start: 0, end: 0 },
        pa_top: tok::Span { start: 0, end: 0 },
    };
}

/// Create the package's master evaluator with dynamic edge tracking and optional step/memory budget overrides (`0` = default).
pub(package) fn interp_master(pkg: *const loader::Package, steps: u32, mem: u64) Interp {
    let mut e = interp_new(pkg);
    e.dyn_rec = true;
    e.reads = unsafe (*pkg).ce_reads.get();
    e.vals = unsafe (*pkg).ce_vals.get();
    e.breads = unsafe (*pkg).ce_breads.get();
    e.build_steps = steps;
    e.build_mem = mem;
    return e;
}

extend Interp {
    /// Evaluate constant `cnode` in module `m`, resetting per-evaluation state while retaining callee and const memos.
    pub(package) fn eval_const_in(self: &mut Self, m: ModuleId, cnode: NodeId) IVal {
        self.eval_reset(m);
        self.entry_site = m as u32 | RD_VAL;
        self.subst.truncate(0);
        self.sub_base = 0;
        let mut lw = self.lowerer(m, cnode);
        let mut r = none();
        if lw.lower_const(cnode) {
            let args = Vector::<IVal>::new();
            r = self.run(&lw.body, &args);
        } else {
            self.failed = true;
        }
        self.val_note(m as u64 << 32 | cnode as u64, r, !self.failed && !self.deferred);
        return r;
    }

    pub(module) fn item_value(self: &mut Self, m: ModuleId, cnode: NodeId) IVal {
        return self.item_value_in(m, cnode, false);
    }

    fn item_value_in(self: &mut Self, m: ModuleId, cnode: NodeId, spec: bool) IVal {
        let key = m as u64 << 32 | cnode as u64;
        switch self.item_memo.get(&key) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
        switch self.item_aggs.get(&key) {
            Some(v) => {
                let fz = *v;
                return self.obj_thaw(fz);
            },
            None => {},
        }
        let a = self.p().module_ast_const(m);
        if a.at_const(cnode).kind == NodeKind::NODE_FUNCTION {
            return IVal { kind: IV_FN, tm: m, ty: TYPE_NONE, i: m as i64 << 32 | cnode as i64, f: 0.0 };
        }
        if a.at_const(cnode).kind == NodeKind::NODE_GENERIC_PARAM {
            let mut i2 = self.sub_base;
            while i2 < self.subst.len() {
                let sb2 = *self.subst.at(i2);
                if sb2.pmod == m && sb2.pnode == cnode {
                    let ya = self.p().module_ast_const(sb2.am);
                    if ya.type_valid(sb2.at) {
                        let yv = *ya.type_at(sb2.at);
                        if yv.kind == TypeKind::TYPE_CONST {
                            return iv_int(0, Ast::builtin(yv.cbt()), yv.as_data.value);
                        }
                    }
                    break;
                }
                i2 += 1;
            }
            return self.bail();
        }
        if a.at_const(cnode).kind == NodeKind::NODE_VARIANT {
            if a.at_const(cnode).as_data.variant.payload.len > 0 {
                return self.bail();
            }
            let mut vpos: i32 = 0;
            let ed = self.variant_enum(m, cnode, &mut vpos);
            if ed == NODE_NONE || self.user_free(m, ed) {
                return self.bail();
            }
            let mut tagv: i64 = -1;
            if !self.variant_value(DefId { module: m, node: cnode }, &mut tagv) {
                return self.bail();
            }
            return iv_int(m, TYPE_NONE, tagv);
        }
        if self.item_seen.len() != 0 {
            switch self.item_fail.get(&key) {
                Some(f) => {
                    let f2 = *f;
                    return self.item_replay(f2, false);
                },
                None => {},
            }
        }
        if self.item_objs.len() != 0 {
            switch self.item_objs.get(&key) {
                Some(v) => {
                    let c = self.obj_clone(*v, 0);
                    if c.kind != IV_NONE || self.failed {
                        return c;
                    }
                },
                None => {},
            }
        }
        switch self.item_dead.get(&key) {
            Some(f) => {
                let f2 = *f;
                return self.item_replay(f2, true);
            },
            None => {},
        }
        for i in 0..self.item_active.len() {
            if self.item_active[i] == key {
                return self.trap_none(IT_TRAP_CYCLE, "cyclic constant dependency");
            }
        }
        if a.at_const(cnode).kind != NodeKind::NODE_CONST {
            return self.bail();
        }
        let cd = a.at_const(cnode).as_const_def();
        if cd.value == NODE_NONE || cd.is_extern || cd.is_static_mut {
            return self.bail();
        }
        switch self.ememo.get(&(m as u64 << 32 | cd.value as u64)) {
            Some(v) => {
                if v.kind == IV_INT || v.kind == IV_BOOL || v.kind == IV_FLOAT {
                    let fv = *v;
                    self.item_memo.insert(key, fv);
                    return fv;
                }
            },
            None => {},
        }
        if self.defer_base < 0 {
            return self.item_defer(m, cnode, key, spec);
        }
        if self.defer_deep(DT_ITEM, key, m, cnode) {
            return self.bail();
        }
        return self.item_eval(m, cnode, key, spec);
    }

    fn item_defer(self: &mut Self, m: ModuleId, cnode: NodeId, key: u64, spec: bool) IVal {
        let mut ds = self.defer_enter();
        let mut r = none();
        loop {
            r = self.item_eval(m, cnode, key, spec);
            if !self.deferred {
                break;
            }
            if !self.defer_retry(&mut ds, dtask_id(DT_ITEM, key)) {
                self.it_trap(IT_TRAP_CYCLE, "cyclic constant dependency");
                r = none();
                break;
            }
        }
        self.defer_leave();
        return r;
    }

    fn defer_enter(self: &mut Self) DSave {
        self.defer_base = self.ndepth;
        self.defer_frozen_keep = self.item_frozen.len();
        return DSave {
            trap: self.trap,
            kind: self.trap_kind,
            steps: self.trap_steps,
            nframes: self.trap_nframes,
            span: self.trap_span,
            tcf: self.trap_in_constfn,
            done: Set::<u64>::new(),
        };
    }

    fn defer_retry(self: &mut Self, ds: &mut DSave, own: u64) bool {
        self.deferred = false;
        self.failed = false;
        self.trap = ds.trap;
        self.trap_kind = ds.kind;
        self.trap_steps = ds.steps;
        self.trap_nframes = ds.nframes;
        self.trap_span = ds.span;
        self.trap_in_constfn = ds.tcf;
        let mut work = Vector::<DTask>::new();
        work.push(self.defer_task);
        while work.len() != 0 {
            let t = work[work.len() - 1];
            if t.id == own || ds.done.contains(&t.id) {
                return false;
            }
            self.defer_settle(t);
            if self.deferred {
                self.deferred = false;
                let e = self.defer_task;
                for i in 0..work.len() {
                    if work[i].id == e.id {
                        return false;
                    }
                }
                work.push(e);
            } else {
                ds.done.insert(t.id);
                let _ = work.pop();
            }
        }
        return true;
    }

    fn defer_settle(self: &mut Self, t: DTask) {
        if t.kind == DT_ITEM {
            self.item_seen.insert(t.m as u64 << 32 | t.node as u64);
            self.item_speculate(t.m, t.node);
        } else if t.kind == DT_FOLD {
            let _ = self.eval_g(t.m, t.node);
        } else {
            let row = *self.lane_rows.at((t.id & 0xFFFFFFFF) as usize);
            let mut env = Vector::<irl::LSub>::new();
            for i in 0..row.en {
                env.push(self.lane_envs[(row.e0 + i) as usize]);
            }
            let mut out = Vector::<u64>::new();
            let _ = self.eval_lanes(t.m, t.node, &env, &mut out);
        }
    }

    const fn defer_deep(self: &mut Self, kind: u8, key: u64, m: ModuleId, node: NodeId) bool {
        if self.ndepth as i64 - self.defer_base < IT_DEFER_DEPTH as i64 {
            return false;
        }
        self.deferred = true;
        self.defer_task = DTask { kind: kind, id: dtask_id(kind, key), m: m, node: node };
        return true;
    }

    fn item_eval(self: &mut Self, m: ModuleId, cnode: NodeId, key: u64, spec: bool) IVal {
        let mk = self.rd_enter(key, true);
        let r = self.item_eval_run(m, cnode, key, spec);
        self.rd_leave(key, mk);
        return r;
    }

    fn item_eval_run(self: &mut Self, m: ModuleId, cnode: NodeId, key: u64, spec: bool) IVal {
        if self.item_active.len() == IT_ITEM_NEST {
            self.prefetch_items(m, cnode);
        }
        let own = self.trap.len() == 0;
        let tcf0 = self.trap_in_constfn;
        self.trap_in_constfn = false;
        let seen = self.visible_node(m, cnode);
        let u0 = self.item_unseen;
        self.item_unseen = false;
        let iso = self.iso_enter();
        self.item_active.push(key);
        self.ndepth += 1;
        let mut lw = self.lowerer(m, cnode);
        let mut r = none();
        if lw.lower_const(cnode) {
            let args = Vector::<IVal>::new();
            r = self.run(&lw.body, &args);
        } else {
            self.lower_refused(&lw);
            let _ = self.bail();
        }
        self.ndepth -= 1;
        let _ = self.item_active.pop();
        let ok = !self.failed && !self.deferred;
        let clean = seen && !self.item_unseen;
        self.item_unseen = u0 || !clean;
        if (clean || self.trap_kind == IT_TRAP_CYCLE) && self.failed && !self.deferred && own && self.trap.len() != 0 && self.trap_kind > IT_TRAP_BUDGET_DEPTH {
            let f = self.item_fail_of(true, true);
            self.item_dead.insert(key, f);
        }
        self.trap_in_constfn = self.trap_in_constfn || tcf0;
        self.val_note(key, r, ok && clean);
        let cache = clean || self.defer_base >= 0;
        let mut fz = none();
        if ok && cache && r.kind != IV_OBJ && r.kind != IV_PTR && r.kind != IV_NONE {
            self.item_memo.insert(key, r);
            if !clean {
                self.defer_ephem.push(key);
            }
        } else if ok && cache && r.kind == IV_OBJ {
            let n0 = self.item_frozen.len();
            fz = self.obj_freeze(r, 0);
            if fz.kind != IV_NONE {
                self.item_aggs.insert(key, fz);
                if !clean {
                    self.defer_ephem.push(key);
                } else if self.defer_base >= 0 {
                    self.defer_frozen_keep = self.item_frozen.len();
                }
            } else {
                self.item_frozen.truncate(n0);
            }
        }
        let keep = ok && fz.kind == IV_NONE && (r.kind == IV_OBJ || r.kind == IV_PTR);
        self.iso_leave(iso, keep, false);
        if keep && cache {
            self.item_objs.insert(key, r);
            if !clean {
                self.defer_ephem.push(key);
            }
        }
        if self.deferred {
            return self.bail();
        }
        if spec || !ok {
            return r;
        }
        if fz.kind != IV_NONE {
            return self.obj_thaw(fz);
        }
        return self.obj_clone(r, 0);
    }

    pub(module) fn assoc_value(self: &mut Self, b: &ir::CoreBody, c: &ir::Constant) IVal {
        let n = c.targ_len() as usize;
        if n > OBJ_ARGS {
            return self.bail();
        }
        let mut rpm: [ModuleId; OBJ_ARGS] = [[0] = 0];
        let mut rpn: [NodeId; OBJ_ARGS] = [[0] = NODE_NONE];
        let mut ram: [ModuleId; OBJ_ARGS] = [[0] = 0];
        let mut rat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
        for i in 0..n {
            let t0 = b.targ_pool[c.targ_start() as usize + i];
            let y0 = *self.p().module_ast_const(b.module).type_at(t0);
            if y0.kind == TypeKind::TYPE_GENERIC {
                rpm[i] = y0.module;
                rpn[i] = y0.as_data.decl;
            }
            let mut gm: ModuleId = 0;
            let mut gt = TYPE_NONE;
            if !self.rty(b.module, t0, &mut gm, &mut gt) {
                return self.bail();
            }
            if !self.p().module_ast_const(gm).type_concrete(gt) || self.ty_no_const(gm, gt, 0) {
                return self.bail();
            }
            ram[i] = gm;
            rat[i] = gt;
        }
        return self.inst_value(c.item.module, c.item.node, &rpm[0], &rpn[0], &ram[0], &rat[0], n);
    }

    fn inst_value(
        self: &mut Self,
        m: ModuleId,
        cnode: NodeId,
        pm: *const ModuleId,
        pn: *const NodeId,
        am: *const ModuleId,
        at: *const TypeId,
        n: usize,
    ) IVal {
        let mut ext = NODE_NONE;
        let ca = self.p().module_ast_const(m);
        if ca.at_const(cnode).kind != NodeKind::NODE_CONST {
            return self.bail();
        }
        let mut binds = Vector::<ISub>::new();
        if self.container_of(m, cnode, &mut ext) == 1 {
            if !self.bind_extend(&mut binds, m, ext, n as u8, am, at) {
                return self.bail();
            }
        } else if ca.at_const(cnode).as_const_def().is_local {
            for i in 0..n {
                if unsafe pn[i] == NODE_NONE || !self.subst_add(
                    &mut binds,
                    unsafe pm[i],
                    unsafe pn[i],
                    unsafe am[i],
                    unsafe at[i],
                ) {
                    return self.bail();
                }
            }
        } else {
            return self.bail();
        }
        if self.inst_n >= IT_ITEM_MAX_NEST {
            return self.trap_none(IT_TRAP_BUDGET_DEPTH, "constant evaluation nests too deeply");
        }
        let mut lw = self.lowerer(m, cnode);
        for i in 0..binds.len() {
            let sb = *binds.at(i);
            lw.env.push(irl::LSub { pm: sb.pmod, pnode: sb.pnode, am: sb.am, at: sb.at });
        }
        if !lw.lower_const(cnode) {
            self.lower_refused(&lw);
            return self.bail();
        }
        self.item_active.push(m as u64 << 32 | cnode as u64);
        let sb0 = self.subst.len();
        for i in 0..binds.len() {
            self.subst.push(*binds.at(i));
        }
        let prev_base = self.sub_base;
        self.sub_base = sb0;
        let args = Vector::<IVal>::new();
        let l0 = self.lvl;
        self.lvl = 0;
        self.inst_n += 1;
        self.ndepth += 1;
        let r = self.run(&lw.body, &args);
        self.ndepth -= 1;
        self.inst_n -= 1;
        self.lvl = l0;
        self.sub_base = prev_base;
        self.subst.truncate(sb0);
        let _ = self.item_active.pop();
        return r;
    }

    /// Evaluate generic constant `(m, cnode)` under `n` concrete generic bindings `(pm, pn) -> (am, at)`.
    pub(package) fn eval_const_inst(
        self: &mut Self,
        m: ModuleId,
        cnode: NodeId,
        pm: *const ModuleId,
        pn: *const NodeId,
        am: *const ModuleId,
        at: *const TypeId,
        n: usize,
    ) IVal {
        self.eval_reset(m);
        self.subst.truncate(0);
        self.sub_base = 0;
        return self.inst_value(m, cnode, pm, pn, am, at, n);
    }

    pub(module) fn item_cell(self: &mut Self, it: DefId) u32 {
        let key = it.module as u64 << 32 | it.node as u64;
        let nd = self.p().module_ast_const(it.module).at_const(it.node);
        let is_const = nd.kind == NodeKind::NODE_CONST;
        let is_static = is_const && nd.as_const_def().is_static_mut;
        switch self.item_cells.get(&key) {
            Some(c) => {
                let op = self.obj_ptr(*c);
                if op != null && unsafe (*op).item != 0 && unsafe (*op).dm == it.module && unsafe (*op).dn == it.node {
                    return *c;
                }
            },
            None => {},
        }
        let mut v = none();
        if !is_static {
            v = self.item_value(it.module, it.node);
            if self.failed || self.deferred {
                return 0;
            }
        }
        let cell = self.obj_static(1);
        if cell == 0 {
            return 0;
        }
        self.store(cell, 0, v);
        if is_const {
            self.obj_mut(cell).item = pick(is_static, 2u8, 1u8);
            self.obj_mut(cell).dm = it.module;
            self.obj_mut(cell).dn = it.node;
            self.item_cells.insert(key, cell);
        }
        return cell;
    }

    fn prefetch_items(self: &mut Self, m: ModuleId, cnode: NodeId) {
        let key = m as u64 << 32 | cnode as u64;
        self.item_seen.insert(key);
        self.item_active.push(key);
        let mut work = Vector::<u64>::new();
        let mut ready = Vector::<bool>::new();
        self.item_deps(m, cnode, &mut work, &mut ready);
        while work.len() != 0 && !self.deferred {
            let k = work[work.len() - 1];
            let dm = (k >> 32) as ModuleId;
            let dn = (k & 0xFFFFFFFF) as NodeId;
            if ready[ready.len() - 1] {
                let _ = work.pop();
                let _ = ready.pop();
                self.item_speculate(dm, dn);
            } else {
                ready.set(ready.len() - 1, true);
                self.item_deps(dm, dn, &mut work, &mut ready);
            }
        }
        let _ = self.item_active.pop();
    }

    fn item_deps(self: &mut Self, m: ModuleId, cnode: NodeId, work: &mut Vector<u64>, ready: &mut Vector<bool>) {
        let mut lw = self.lowerer(m, cnode);
        if !lw.lower_const(cnode) {
            return;
        }
        let b = &lw.body;
        for i in 0..b.locals_len() {
            let ld = b.local(i as u32);
            if ld.storage == ir::LS_STATIC_REF {
                self.item_queue(ld.item, work, ready);
            }
        }
        for i in 0..b.consts_len() {
            let c = b.constant(i as u32);
            if c.kind == ir::CK_ITEM && c.targ_len() == 0 {
                self.item_queue(c.item, work, ready);
            }
        }
    }

    fn item_queue(self: &mut Self, d: DefId, work: &mut Vector<u64>, ready: &mut Vector<bool>) {
        let nd = self.p().module_ast_const(d.module).at_const(d.node);
        if nd.kind != NodeKind::NODE_CONST || nd.as_data.const_def.value == NODE_NONE || nd.as_const_def().is_extern || nd.as_const_def().is_static_mut {
            return;
        }
        let key = d.module as u64 << 32 | d.node as u64;
        if self.item_memo.contains_key(&key) || self.item_aggs.contains_key(&key) || self.item_dead.contains_key(&key) || self.item_seen.contains(
            &key,
        ) {
            return;
        }
        self.item_seen.insert(key);
        work.push(key);
        ready.push(false);
    }

    fn item_speculate(self: &mut Self, m: ModuleId, cnode: NodeId) {
        let key = m as u64 << 32 | cnode as u64;
        let trap0 = self.trap;
        let kind0 = self.trap_kind;
        let tsteps0 = self.trap_steps;
        let tn0 = self.trap_nframes;
        let tspan0 = self.trap_span;
        let tcf0 = self.trap_in_constfn;
        self.trap_in_constfn = false;
        let _ = self.item_value_in(m, cnode, true);
        let own = trap0.len() == 0 && self.trap.len() != 0;
        if self.failed && !self.deferred {
            let f = self.item_fail_of(own, false);
            self.item_fail.insert(key, f);
        }
        self.failed = false;
        self.trap = trap0;
        self.trap_kind = kind0;
        self.trap_steps = tsteps0;
        self.trap_nframes = tn0;
        self.trap_span = tspan0;
        self.trap_in_constfn = tcf0;
    }

    fn item_fail_of(self: &mut Self, own: bool, dead: bool) ItemFail {
        let frames = if dead {
            &mut self.item_dead_frames
        } else {
            &mut self.item_fail_frames
        };
        let fstart = frames.len() as u32;
        let mut dsteps: u32 = 0;
        if own {
            dsteps = self.trap_steps;
            for i in self.nframes..self.trap_nframes as u32 {
                frames.push(self.trap_stack[i as usize]);
            }
        }
        return ItemFail {
            trap: self.trap,
            kind: self.trap_kind,
            own: own,
            in_constfn: self.trap_in_constfn,
            steps: dsteps,
            fstart: fstart,
            flen: frames.len() as u32 - fstart,
        };
    }

    const fn item_replay(self: &mut Self, f: ItemFail, dead: bool) IVal {
        if f.own && self.trap.len() == 0 {
            self.trap = f.trap;
            self.trap_kind = f.kind;
            self.trap_steps = f.steps;
            self.trap_span = self.top_span;
            let mut n = self.nframes;
            for i in 0..n {
                self.trap_stack[i as usize] = self.fstack[i as usize];
            }
            let frames = if dead {
                &self.item_dead_frames
            } else {
                &self.item_fail_frames
            };
            for i in 0..f.flen {
                if n < IT_MAX_FRAMES {
                    self.trap_stack[n as usize] = *frames.at((f.fstart + i) as usize);
                    n += 1;
                }
            }
            self.trap_nframes = n as u8;
            self.trap_depth = self.item_active.len() as u32 + 1;
        }
        if f.in_constfn {
            self.trap_in_constfn = true;
        }
        return self.bail();
    }

    pub(module) fn variant_value(self: &mut Self, vd: DefId, out: &mut i64) bool {
        if vd.node == NODE_NONE {
            return false;
        }
        let mut pos: i32 = 0;
        let nid = self.variant_enum(vd.module, vd.node, &mut pos);
        if nid == NODE_NONE {
            return false;
        }
        let a = self.p().module_ast_const(vd.module);
        let ms = a.ext(nid).aggregate.members;
        let mut cur: i64 = 0 - 1;
        for k in 0..ms.len {
            let mid = a.list(ms)[k as usize];
            if !self.discr(vd.module, mid, cur, &mut cur) {
                return false;
            }
            if mid == vd.node {
                *out = cur;
                return true;
            }
        }
        return false;
    }

    fn variant_ordinal(self: &mut Self, m: ModuleId, dn: NodeId, tag: i64) i64 {
        let a = self.p().module_ast_const(m);
        let ms = a.ext(dn).aggregate.members;
        let mut cur: i64 = 0 - 1;
        for k in 0..ms.len {
            if !self.discr(m, a.list(ms)[k as usize], cur, &mut cur) {
                return -1;
            }
            if cur == tag {
                return k;
            }
        }
        return -1;
    }

    /// Evaluate enum variant `vid`'s discriminant (`prev + 1` if implicit) into `out`; returns false if an explicit value fails to fold.
    pub(package) fn discr(self: &mut Self, m: ModuleId, vid: NodeId, prev: i64, out: &mut i64) bool {
        let vv = self.p().module_ast_const(m).at_const(vid).as_data.variant.value;
        if vv == NODE_NONE {
            *out = prev + 1;
            return true;
        }
        let v = self.eval(m, vv);
        *out = v.i;
        return v.kind == IV_INT;
    }

    pub(package) const fn static_at(self: &Self, i: u32) &StaticObj {
        return self.statics.at(i as usize);
    }

    pub(package) const fn c_zero(self: &Self, v: IVal) bool {
        return v.kind == IV_UNIT && v.ty != TYPE_NONE && self.p().module_ast_const(v.tm).type_at(v.ty).kind == TypeKind::TYPE_OPAQUE;
    }

    @cold
    fn cap_fail(self: &mut Self, base: u32, kind: u8, msg: str<'static>) StaticRes {
        self.statics.truncate(base as usize);
        self.it_trap(kind, msg);
        return StaticRes { ok: false, root: 0 };
    }

    fn cap_unsup(self: &mut Self, base: u32) StaticRes {
        return self.cap_fail(base, IT_TRAP_UNSUPPORTED, "constant value cannot be materialized as static data");
    }

    pub(package) fn cell_of(self: &mut Self, v: IVal, tm: ModuleId, ty: TypeId) IVal {
        let c = self.obj_new(1);
        if c == 0 {
            return none();
        }
        self.obj_mut(c).slots.set(0, v);
        return IVal { kind: IV_OBJ, tm: tm, ty: ty, i: c, f: 0.0 };
    }

    fn cap_target(self: &mut Self, sv: IVal, off: &mut u32, promo: &mut Map<u64, u32>) u32 {
        let c = pv_obj(sv);
        *off = pv_off(sv);
        let op = self.obj_ptr(c);
        if op == null || unsafe (*op).frame == 0 || (*off) as usize >= unsafe (*op).slots.len() {
            return c;
        }
        let t = unsafe (*op).slots[(*off) as usize];
        let key = c as u64 << 32 | (*off) as u64;
        *off = 0;
        if t.kind == IV_OBJ {
            return t.i as u32;
        }
        switch promo.get(&key) {
            Some(p) => {
                return *p;
            },
            None => {},
        }
        let cell = self.obj_new(1);
        if cell != 0 {
            self.obj_mut(cell).slots.set(0, t);
            promo.insert(key, cell);
        }
        return cell;
    }

    /// Serialize abstract value `rootv` into a self-contained `StaticRes` object graph (`items` anchors
    /// pointers into referenced static items without re-serializing their contents).
    ///
    /// Runs DFS object discovery (enforcing `IT_STATIC_MAX_SLOTS` and single-parent embedding), emits
    /// `StaticObj` slots and `SRel` pointer/function relocations, and assigns standalone ordinals and owners.
    pub(package) fn capture(self: &mut Self, rootv: IVal, items: bool) StaticRes {
        // Phase 1: validate root object handle, initialize `CapEntry` table, and seed static-item anchors.
        let bad = StaticRes { ok: false, root: 0 };
        let base = self.statics.len() as u32;
        let nobj = self.objs_live;
        let rid = rootv.i as u32;
        if rootv.kind != IV_OBJ || rid == 0 || rid as usize > nobj {
            return bad;
        }
        let mut ents = Vector::<CapEntry>::with_capacity(nobj + 1);
        cap_grow(&mut ents, nobj);
        let mut promo = Map::<u64, u32>::new();
        if items {
            let mut walk = Vector::<u32>::new();
            for cell in 1..nobj + 1 {
                if self.obj_ref(cell as u32).item == 0 {
                    continue;
                }
                ents[cell].alias = cell as u32;
                walk.push(cell as u32);
                while walk.len() != 0 {
                    let o = walk[walk.len() - 1];
                    walk.truncate(walk.len() - 1);
                    for k in 0..self.obj_ref(o).slots.len() {
                        let sv = self.obj_ref(o).slots[k];
                        if sv.kind == IV_OBJ && sv.i > 0 && sv.i as usize <= nobj && ents[sv.i as usize].alias == 0 {
                            ents[sv.i as usize].alias = cell as u32;
                            walk.push(sv.i as u32);
                        }
                    }
                }
            }
        }
        ents[rid as usize].hintm = rootv.tm;
        ents[rid as usize].hintt = rootv.ty;
        let mut order = Vector::<u32>::new();
        let mut stack = Vector::<u32>::new();
        stack.push(rid);
        // Phase 2: DFS walk reachable `IObj` graph, recording embedding parents, promoting aliased values, and enforcing slot cap.
        let mut total: u64 = 0;
        while stack.len() != 0 {
            let oid = stack[stack.len() - 1];
            stack.truncate(stack.len() - 1);
            if ents[oid as usize].map != 0 {
                continue;
            }
            if !self.obj_valid(oid) {
                return self.cap_unsup(base);
            }
            if self.obj_ref(oid).dead != 0 {
                return self.cap_fail(base, IT_TRAP_UB_USE_AFTER_FREE, "constant points at freed compile-time memory");
            }
            let sl = self.obj_ref(oid).slots.len() as u32;
            let anchor = ents[oid as usize].alias != 0;
            if !anchor {
                total += sl;
            }
            if total > IT_STATIC_MAX_SLOTS {
                return self.cap_fail(base, IT_TRAP_TOO_LARGE, "constant is too large to materialize as static data");
            }
            ents[oid as usize].map = base + order.len() as u32 + 1;
            order.push(oid);
            let mut k = sl;
            while k > 0 {
                k -= 1;
                let mut sv = self.obj_ref(oid).slots[k as usize];
                if anchor {
                    if sv.kind == IV_OBJ {
                        ents[sv.i as usize].embp = oid;
                        ents[sv.i as usize].embs = k;
                        stack.push(sv.i as u32);
                    }
                    continue;
                }
                if sv.kind == IV_STR {
                    sv = self.str_materialize(sv.tm, sv);
                    if self.failed || sv.kind != IV_OBJ {
                        return self.cap_unsup(base);
                    }
                    self.obj_mut(oid).slots.set(k as usize, sv);
                }
                cap_grow(&mut ents, self.objs_live);
                if sv.kind == IV_OBJ {
                    let c = sv.i as u32;
                    if c == 0 || c as usize > self.objs_live {
                        return self.cap_unsup(base);
                    }
                    ents[c as usize].embp = oid;
                    ents[c as usize].embs = k;
                    if sv.ty != TYPE_NONE {
                        ents[c as usize].hintm = sv.tm;
                        ents[c as usize].hintt = sv.ty;
                    }
                    stack.push(c);
                } else if sv.kind == IV_PTR && pv_obj(sv) != 0 {
                    let mut toff: u32 = 0;
                    let c = self.cap_target(sv, &mut toff, &mut promo);
                    if c == 0 || c as usize > self.objs_live || self.obj_ref(c).frame != 0 {
                        return self.cap_unsup(base);
                    }
                    cap_grow(&mut ents, self.objs_live);
                    if sv.ty != TYPE_NONE && ents[c as usize].hintt == TYPE_NONE {
                        let a = self.p().module_ast_const(sv.tm);
                        let y = *a.type_at(sv.ty);
                        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
                            ents[c as usize].hintm = sv.tm;
                            ents[c as usize].hintt = y.as_data.elem;
                        }
                    } else if sv.ty == TYPE_NONE && ents[c as usize].hintt == TYPE_NONE {
                        let vo_dn = self.obj_ref(oid).dn;
                        let vo_nargs = self.obj_ref(oid).nargs;
                        let vo_dm = self.obj_ref(oid).dm;
                        if vo_dn != NODE_NONE && vo_nargs != 0 && self.decl_view(vo_dm, vo_dn).p == k as i32 {
                            ents[c as usize].hintm = self.obj_ref(oid).am[0];
                            ents[c as usize].hintt = self.obj_ref(oid).at[0];
                        }
                    }
                    stack.push(pick(ents[c as usize].alias != 0, ents[c as usize].alias, c));
                }
            }
        }
        // Phase 3: materialize one `StaticObj` per discovered `IObj` with typed `SSlot`s and `SRel` relocations.
        let count = order.len();
        for idx in 0..count {
            let oid = order[idx];
            let sl = self.obj_ref(oid).slots.len() as u32;
            let e = ents[oid as usize];
            let standalone = e.embp == 0;
            let mut g = StaticObj { uactive: -1, shape: SS_CELL, parent: S_NO_PARENT, dn: NODE_NONE };
            if !standalone {
                g.parent = ents[e.embp as usize].map - 1;
                g.pslot = e.embs;
            }
            let op = self.obj_ref(oid);
            if e.alias != 0 {
                if op.item != 0 {
                    g.im = op.dm;
                    g.inode = op.dn;
                } else if op.is_enum != 0 || op.dn != NODE_NONE && op.clos == 0 {
                    g.shape = pick(op.is_enum != 0, SS_ENUM, SS_STRUCT);
                    g.dm = op.dm;
                    g.dn = op.dn;
                    g.etm = e.hintm;
                    g.ety = e.hintt;
                } else {
                    g.shape = SS_ARRAY;
                    g.n = sl;
                    if e.hintt != TYPE_NONE {
                        let y = *self.p().module_ast_const(e.hintm).type_at(e.hintt);
                        if y.kind == TypeKind::TYPE_ARRAY {
                            g.etm = e.hintm;
                            g.ety = y.as_data.arr.elem;
                        }
                    }
                    self.st_vec(&mut g, op);
                }
            } else if op.heap != 0 {
                g.shape = SS_HEAP;
                g.etm = op.em;
                g.ety = op.et;
                g.n = sl;
                if g.ety == TYPE_NONE {
                    return self.cap_fail(
                        base,
                        IT_TRAP_UNSUPPORTED,
                        "constant points at an untyped compile-time heap block",
                    );
                }
            } else if op.dn != NODE_NONE && op.clos == 0 && op.item == 0 {
                g.shape = pick(op.is_enum != 0, SS_ENUM, SS_STRUCT);
                g.uactive = op.uactive;
                g.dm = op.dm;
                g.dn = op.dn;
                g.etm = e.hintm;
                g.ety = e.hintt;
                g.nargs = op.nargs;
                g.am = op.am;
                g.at = op.at;
                let ga = self.p().module_ast_const(g.dm);
                let gens = ga.ext(g.dn).aggregate.generics.len;
                if standalone && gens != 0 && g.nargs == 0 {
                    return self.cap_unsup(base);
                }
            } else if op.heap == 0 && op.et != TYPE_NONE {
                self.st_vec(&mut g, op);
            } else if op.clos == 0 {
                let mut isarr = false;
                if e.hintt != TYPE_NONE {
                    let ha = self.p().module_ast_const(e.hintm);
                    let y = *ha.type_at(e.hintt);
                    if y.kind == TypeKind::TYPE_ARRAY {
                        isarr = true;
                        g.shape = SS_ARRAY;
                        g.etm = e.hintm;
                        g.ety = y.as_data.arr.elem;
                        g.n = sl;
                    }
                }
                if !isarr {
                    if sl == 0 || e.hintt == TYPE_NONE {
                        return self.cap_unsup(base);
                    }
                    g.shape = SS_CELL;
                    g.etm = e.hintm;
                    g.ety = e.hintt;
                    if sl != 1 {
                        g.shape = SS_ARRAY;
                        g.n = sl;
                    }
                }
            } else {
                return self.cap_unsup(base);
            }
            self.statics.push(g);
        }
        // Phase 4: assign standalone object ordinals, link embedded owners, and populate `groupn`.
        let mut nstand: u32 = 0;
        for idx in 0..count {
            let gi = base as usize + idx;
            if self.statics[gi].parent == S_NO_PARENT && self.statics[gi].inode == NODE_NONE {
                self.statics[gi].ord = nstand;
                nstand += 1;
            }
        }
        for idx in 0..count {
            let gi = base as usize + idx;
            let mut cur = gi as u32;
            let mut guard: usize = 0;
            while self.statics[cur as usize].parent != S_NO_PARENT && guard <= count {
                cur = self.statics[cur as usize].parent;
                guard += 1;
            }
            self.statics[gi].owner = cur;
        }
        self.statics[base as usize].groupn = count as u32;
        for idx in 0..count {
            let oid = order[idx];
            let gi = base as usize + idx;
            let shape = self.statics[gi].shape;
            let sl = self.obj_ref(oid).slots.len() as u32;
            let mut sslots = Vector::<SSlot>::new();
            let mut srels = Vector::<SRel>::new();
            let uact = self.statics[gi].uactive;
            if ents[oid as usize].alias != 0 {
                for _ in 0..sl {
                    sslots.push(SSlot { kind: SK_ZERO, tm: 0, ty: TYPE_NONE, i: 0 });
                }
                if shape == SS_ENUM {
                    let tag = self.obj_ref(oid).slots[0].i;
                    sslots[0].i = self.variant_ordinal(self.statics[gi].dm, self.statics[gi].dn, tag);
                }
                self.statics[gi].slots = sslots;
                continue;
            }
            for k in 0..sl {
                let sv = self.obj_ref(oid).slots[k as usize];
                let mut sk = SSlot { kind: SK_ZERO, tm: 0, ty: TYPE_NONE, i: 0 };
                if uact >= 0 && k as i32 != uact {
                    sslots.push(sk);
                    continue;
                }
                if sv.kind == IV_INT || sv.kind == IV_BOOL {
                    sk.kind = pick(sv.kind == IV_BOOL, SK_BOOL, SK_INT);
                    sk.tm = sv.tm;
                    sk.ty = sv.ty;
                    sk.i = sv.i;
                    if shape == SS_ENUM && k == 0 {
                        let gdm = self.statics[gi].dm;
                        let gdn = self.statics[gi].dn;
                        sk.i = self.variant_ordinal(gdm, gdn, sv.i);
                        if sk.i < 0 {
                            return self.cap_unsup(base);
                        }
                    }
                } else if sv.kind == IV_FLOAT {
                    if !it_isfinite(sv.f) {
                        return self.cap_fail(base, IT_TRAP_UNSUPPORTED, "constant contains a non-finite float");
                    }
                    sk.kind = SK_FLOAT;
                    sk.tm = sv.tm;
                    sk.ty = sv.ty;
                    sk.i = f64_bits(sv.f) as i64;
                } else if sv.kind == IV_NONE || sv.kind == IV_UNIT {
                    if (shape == SS_STRUCT || shape == SS_CELL) && !self.c_zero(sv) {
                        return self.cap_unsup(base);
                    }
                } else if sv.kind == IV_PTR {
                    if pv_obj(sv) == 0 {
                        sk.kind = SK_NULL;
                    } else {
                        let mut toff: u32 = 0;
                        let tgt = ents[self.cap_target(sv, &mut toff, &mut promo) as usize].map;
                        if tgt == 0 {
                            return self.cap_unsup(base);
                        }
                        let ti = tgt - 1;
                        let tshape = self.statics[ti as usize].shape;
                        let tlen = self.obj_ref(order[(ti - base) as usize]).slots.len() as u32;
                        let past_end = toff == tlen && (tshape == SS_HEAP || tshape == SS_ARRAY);
                        if toff > tlen || toff == tlen && !past_end || toff != 0 && (tshape == SS_ENUM || tshape == SS_CELL) {
                            return self.cap_unsup(base);
                        }
                        sk.kind = SK_REL;
                        let rk = pick(toff == 0, SREL_STATIC, SREL_INTERIOR);
                        srels.push(SRel { slot: k, kind: rk, target: ti, toff: toff, fm: 0, fnode: NODE_NONE });
                    }
                } else if sv.kind == IV_FN {
                    let fm2 = (sv.i >> 32) as ModuleId;
                    let fnid = (sv.i & 0xFFFFFFFF) as NodeId;
                    let fa = self.p().module_ast_const(fm2);
                    let mut fn_ok = fa.at_const(fnid).kind == NodeKind::NODE_FUNCTION;
                    if fn_ok {
                        let fd = fa.ext(fnid).function;
                        fn_ok = fd.generics.len == 0 && (fd.body != NODE_NONE || fd.is_extern());
                    }
                    if !fn_ok {
                        return self.cap_fail(
                            base,
                            IT_TRAP_UNSUPPORTED,
                            "constant contains a function value with no C symbol",
                        );
                    }
                    sk.kind = SK_REL;
                    srels.push(SRel { slot: k, kind: SREL_FN, target: 0, toff: 0, fm: fm2, fnode: fnid });
                } else if sv.kind == IV_OBJ {
                    sk.kind = SK_AGG;
                    sk.i = ents[sv.i as usize].map - 1;
                } else {
                    return self.cap_unsup(base);
                }
                sslots.push(sk);
            }
            self.statics[gi].slots = sslots;
            self.statics[gi].rels = srels;
        }
        return StaticRes { ok: true, root: base };
    }

    /// Probe non-generic function `(m, fn_id)` for unconditional UB or `const fn` panic; returns the
    /// trapping statement span or an empty span (parameter reads end the probe silently).
    pub(package) fn lint_body(self: &mut Self, m: ModuleId, fn_id: NodeId) tok::Span {
        let zero = tok::Span { start: 0, end: 0 };
        if self.in_run != 0 || self.ev_depth != 0 || self.nframes != 0 {
            return zero;
        }
        let a = self.p().module_ast_const(m);
        if a.nodes.len() == 0 || a.at_const(fn_id).kind != NodeKind::NODE_FUNCTION {
            return zero;
        }
        let fd = a.ext(fn_id).function;
        if fd.body == NODE_NONE || fd.is_extern() || fd.generics.len != 0 {
            return zero;
        }
        {
            let mut cont = NODE_NONE;
            if self.container_of(m, fn_id, &mut cont) != 0 && a.at_const(cont).kind == NodeKind::NODE_EXTEND && a.ext(
                cont,
            ).extend_def.generics.len != 0 {
                return zero;
            }
        }
        if fd.params.len == 0 && self.ran0.contains(&(m as u64 << 32 | fn_id as u64)) {
            return zero;
        }
        self.probe_reset(m);
        let binds = Vector::<ISub>::new();
        let bidx = self.body_of(m, fn_id, &binds, false);
        if bidx < 0 {
            self.failed = false;
            return zero;
        }
        self.lint_on = true;
        let bb = self.body_at(bidx);
        let args = Vector::<IVal>::new();
        let steps0 = self.max_steps;
        self.max_steps = steps0.min(IT_PROBE_STEPS);
        let _ = self.run(unsafe &*bb, &args);
        self.max_steps = steps0;
        self.lint_on = false;
        self.failed = false;
        if (it_trap_is_ub(self.trap_kind) || self.trap_kind == IT_TRAP_PANIC && self.trap_in_constfn) && self.trap_span.end > self.trap_span.start {
            return self.trap_span;
        }
        return zero;
    }

    fn probe_reset(self: &mut Self, m: ModuleId) {
        self.eval_reset(m);
        self.subst.truncate(0);
        self.sub_base = 0;
        let zero = tok::Span { start: 0, end: 0 };
        self.top_span = zero;
        self.trap_span = zero;
    }

    pub(package) fn prove_run(self: &mut Self, b: &ir::CoreBody, args: &Vector<IVal>, refs: u64, steps: u32) u8 {
        self.eng_enter();
        self.probe_reset(b.module);
        self.ffi = false;
        self.pa_set = false;
        self.pa_on = true;
        self.max_steps = steps;
        self.pa_refs.clear();
        let can_bc = b.locals_len() > 0 && b.locals_len() <= VM_MAX_LOCALS && b.blocks_len() != 0;
        let mut k = PR_TRAP;
        if can_bc {
            let bptr = b as *const ir::CoreBody;
            if self.pa_bc_body != bptr || self.pa_bc_owner.module != b.owner.module || self.pa_bc_owner.node != b.owner.node {
                self.pa_bc_body = bptr;
                self.pa_bc_owner = b.owner;
                self.pa_bc_prog = Some(Box::new(self.bc_compile(b, true)));
            }
            let pp: *mut vm::BcProg = switch &mut self.pa_bc_prog {
                Some(bx) => bx.deref_mut(),
                None => null,
            };
            let mut ran = false;
            if refs == 0 {
                let _ = self.bc_run(b, pp, args);
                ran = true;
            } else {
                let mut av = replace(&mut self.pa_args, Vector::<IVal>::new());
                av.clear();
                for i in 0..args.len() {
                    let v = *args.at(i);
                    if i < 64 && (refs >> i as u64 & 1) != 0 {
                        let id = self.obj_new(1);
                        if id == 0 {
                            break;
                        }
                        self.store(id, 0, v);
                        self.pa_refs.push(id);
                        av.push(iv_ptr(b.module, b.local((b.returns as usize + i) as u32).ty, id, 0));
                    } else {
                        av.push(v);
                    }
                }
                if av.len() == args.len() {
                    let _ = self.bc_run(b, pp, &av);
                    ran = true;
                }
                self.pa_args = av;
            }
            if !ran {
                self.pa_on = false;
                self.failed = false;
                self.eng_leave();
                return PR_TRAP;
            }
            if !self.failed {
                self.pa_on = false;
                self.eng_leave();
                return PR_OK;
            }
            if self.pa_set && self.pa_depth == 1 && self.pa_kind == CT_REQUIRES {
                self.pa_on = false;
                self.failed = false;
                self.eng_leave();
                return PR_ASSERT;
            }
            self.probe_reset(b.module);
            self.ffi = false;
            self.pa_set = false;
            self.pa_on = true;
            self.max_steps = steps;
            self.pa_refs.clear();
        }
        let mut av = replace(&mut self.pa_args, Vector::<IVal>::new());
        av.clear();
        for i in 0..args.len() {
            let v = *args.at(i);
            if i < 64 && (refs >> i as u64 & 1) != 0 {
                let id = self.obj_new(1);
                if id == 0 {
                    break;
                }
                self.store(id, 0, v);
                self.pa_refs.push(id);
                av.push(iv_ptr(b.module, b.local((b.returns as usize + i) as u32).ty, id, 0));
            } else {
                av.push(v);
            }
        }
        if av.len() == args.len() {
            self.lint_on = true;
            let _ = self.run_interp(b, &av);
            self.lint_on = false;
            k = if !self.failed {
                PR_OK
            } else if self.pa_set {
                PR_ASSERT
            } else if self.trap_kind != IT_TRAP_NONE && self.trap_kind != IT_TRAP_UNSUPPORTED {
                PR_TRAP
            } else {
                PR_REFUSED
            };
        }
        self.pa_args = av;
        self.pa_on = false;
        self.failed = false;
        self.eng_leave();
        return k;
    }

    pub(package) fn refused_text(self: &mut Self, out: &mut String) {
        if self.trap_kind == IT_TRAP_UNSUPPORTED && self.trap.len() != 0 {
            out.push_str(self.trap);
        } else if self.unsup_ticks == self.ticks && (self.unsup_rv != ir::IR_NONE as u8 || self.unsup_term != ir::IR_NONE as u8) {
            self.unsup_text(out);
        }
    }

    /// Execute zero-arg non-generic function `(m, fn_id)` as a CTFE test, returning `IT_TRAP_*`.
    pub(package) fn probe_test(self: &mut Self, m: ModuleId, fn_id: NodeId) u8 {
        self.eng_enter();
        self.probe_reset(m);
        self.ffi = false;
        let binds = Vector::<ISub>::new();
        let bidx = self.body_of(m, fn_id, &binds, false);
        let mut k = IT_TRAP_UNSUPPORTED;
        if bidx >= 0 {
            self.lint_on = true;
            let bb = self.body_at(bidx);
            let args = Vector::<IVal>::new();
            let _ = self.run(unsafe &*bb, &args);
            self.lint_on = false;
            k = self.trap_kind;
            if self.failed && k == IT_TRAP_NONE {
                k = IT_TRAP_UNSUPPORTED;
            }
        }
        self.failed = false;
        self.eng_leave();
        return k;
    }

    const fn fx_slot(self: &Self, m: ModuleId, id: NodeId, deep: bool) u8 {
        let tbl = if deep {
            &self.fxd
        } else {
            &self.fx
        };
        let row = fx_row(m, id);
        if row >= tbl.len() {
            return FX_UNKNOWN;
        }
        let inner = tbl.at(row);
        let k = (id & NODE_BODY_MASK) as usize;
        if k >= inner.len() {
            return FX_UNKNOWN;
        }
        return inner[k];
    }

    fn fx_set(self: &mut Self, m: ModuleId, id: NodeId, v: u8, deep: bool) {
        let tbl = if deep {
            &mut self.fxd
        } else {
            &mut self.fx
        };
        let row = fx_row(m, id);
        while tbl.len() <= row {
            tbl.push(Vector::<u8>::new());
        }
        let inner = &mut tbl[row];
        let k = (id & NODE_BODY_MASK) as usize;
        while inner.len() <= k {
            inner.push(FX_UNKNOWN);
        }
        inner.set(k, v);
    }

    @cold
    fn fx_disq(self: &mut Self, m: ModuleId, owner: NodeId, site: NodeId, why: str<'static>, deep: bool) u8 {
        let key = m as u64 << 32 | owner as u64;
        if !deep && !self.fx_no.contains_key(&key) {
            self.fx_no.insert(key, FxNo { site: site, why: why });
        }
        return FX_NO;
    }

    fn fx_get_in(self: &mut Self, m: ModuleId, fn_id: NodeId, deep: bool) u8 {
        let cur = self.fx_slot(m, fn_id, deep);
        if cur != FX_UNKNOWN {
            return cur;
        }
        if self.fx_depth >= 128 {
            return FX_MAYBE;
        }
        self.fx_set(m, fn_id, FX_ONSTACK, deep);
        self.fx_depth += 1;
        let v = self.fx_scan_fn(m, fn_id, deep);
        self.fx_depth -= 1;
        self.fx_set(m, fn_id, v, deep);
        return v;
    }

    /// Re-scan `(m, fn_id)` after typechecking, overwriting any pre-typecheck effect memo verdict.
    pub(package) fn fn_recheck(self: &mut Self, m: ModuleId, fn_id: NodeId) u8 {
        self.eng_enter();
        let r = self.fn_recheck_g(m, fn_id);
        self.eng_leave();
        return r;
    }

    fn fn_recheck_g(self: &mut Self, m: ModuleId, fn_id: NodeId) u8 {
        self.fx_set(m, fn_id, FX_ONSTACK, false);
        self.fx_depth += 1;
        let v = self.fx_scan_fn(m, fn_id, false);
        self.fx_depth -= 1;
        self.fx_set(m, fn_id, v, false);
        return v;
    }

    pub(package) fn fn_const_suggest(self: &mut Self, m: ModuleId, fn_id: NodeId) bool {
        return self.fx_get_in(m, fn_id, true) == FX_YES;
    }

    pub(package) const fn fx_no_reason(self: &Self, m: ModuleId, fn_id: NodeId) *const FxNo {
        switch self.fx_no.get(&(m as u64 << 32 | fn_id as u64)) {
            Some(r) => {
                return r;
            },
            None => {},
        }
        return null;
    }

    fn fx_scan_fn(self: &mut Self, m: ModuleId, fn_id: NodeId, deep: bool) u8 {
        if !deep {
            let _ = self.fx_no.remove(&(m as u64 << 32 | fn_id as u64));
        }
        let a = self.p().module_ast_const(m);
        if a.nodes.len() == 0 || a.at_const(fn_id).kind != NodeKind::NODE_FUNCTION {
            return FX_MAYBE;
        }
        let fd = a.ext(fn_id).function;
        if fd.is_intrinsic() {
            switch a.attr_ref(fn_id, AttrKind::ATTR_INTRINSIC) {
                Some(at) => {
                    let src = self.p().source_of(m as usize);
                    let k = ir::simd_intrinsic(src.slice(at.str_span.start as usize, at.str_span.end as usize));
                    let c = (k & 255) as u8;
                    if k >> 8 == ir::SI_SIMD && c >= ir::SIMD_APPROX_MIN && c <= ir::SIMD_APPROX_SWIZZLE {
                        return self.fx_disq(m, fn_id, fn_id, "calls a std::simd::approx operation", deep);
                    }
                },
                None => {},
            }
        }
        if fd.body == NODE_NONE {
            return FX_MAYBE;
        }
        if !self.body_avail(m, fd.body) {
            return FX_MAYBE;
        }
        if fd.is_variadic() {
            return self.fx_disq(m, fn_id, fn_id, "is variadic", deep);
        }
        return self.fx_scan_stmts(m, fn_id, fd.body, 0, deep);
    }

    fn fx_scan_stmts(self: &mut Self, m: ModuleId, owner: NodeId, block: NodeId, depth: u32, deep: bool) u8 {
        let a = self.p().module_ast_const(m);
        if depth > 64 || a.at_const(block).kind != NodeKind::NODE_BLOCK {
            return FX_MAYBE;
        }
        let stmts = a.at_const(block).as_data.block.statements;
        let mut acc = FX_YES;
        for i in 0..stmts.len {
            let sid = a.list(stmts)[i as usize];
            let k = a.at_const(sid).kind;
            let mut st = FX_YES;
            if k == NodeKind::NODE_EXPRESSION_STATEMENT {
                st = self.fx_scan_expr(m, owner, a.at_const(sid).as_data.single.value, depth + 1, deep);
            } else if k == NodeKind::NODE_LET {
                let v = a.at_const(sid).as_data.let_stmt.value;
                if v != NODE_NONE {
                    st = self.fx_scan_expr(m, owner, v, depth + 1, deep);
                }
            } else if k == NodeKind::NODE_RETURN {
                let values = a.at_const(sid).as_data.return_stmt.values;
                if deep && values.len > 8 {
                    return fx_meet(acc, FX_MAYBE);
                }
                for j in 0..values.len {
                    st = fx_meet(st, self.fx_scan_expr(m, owner, a.list(values)[j as usize], depth + 1, deep));
                }
                return fx_meet(acc, st);
            } else if k == NodeKind::NODE_BLOCK {
                st = self.fx_scan_stmts(m, owner, sid, depth + 1, deep);
            } else if k == NodeKind::NODE_STATIC_ASSERT {
                continue;
            } else if deep && (k == NodeKind::NODE_IF || k == NodeKind::NODE_MATCH) {
                st = self.fx_scan_expr(m, owner, sid, depth + 1, true);
            } else if k == NodeKind::NODE_ASM {
                return FX_NO;
            } else if deep && k == NodeKind::NODE_DEFER {
                st = self.fx_scan_body(m, owner, a.at_const(sid).as_data.single.value, depth + 1);
            } else if deep && (k == NodeKind::NODE_WHILE || k == NodeKind::NODE_FOR || k == NodeKind::NODE_INLINE_FOR) {
                st = self.fx_scan_loop(m, owner, sid, depth + 1);
            } else if deep && (k == NodeKind::NODE_BREAK || k == NodeKind::NODE_CONTINUE) {
                return fx_meet(acc, self.fx_scan_expr(m, owner, a.at_const(sid).as_data.flow.value, depth + 1, true));
            } else {
                return fx_meet(acc, FX_MAYBE);
            }
            acc = fx_meet(acc, st);
            if acc == FX_NO {
                return FX_NO;
            }
        }
        return acc;
    }

    fn fx_scan_body(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, depth: u32) u8 {
        if id == NODE_NONE {
            return FX_YES;
        }
        if self.p().module_ast_const(m).at_const(id).kind == NodeKind::NODE_BLOCK {
            return self.fx_scan_stmts(m, owner, id, depth, true);
        }
        return self.fx_scan_expr(m, owner, id, depth, true);
    }

    fn fx_scan_loop(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, depth: u32) u8 {
        let a = self.p().module_ast_const(m);
        let n = a.at_const(id);
        if n.kind == NodeKind::NODE_WHILE {
            let c = self.fx_scan_expr(m, owner, n.as_data.while_stmt.condition, depth + 1, true);
            if c == FX_NO {
                return FX_NO;
            }
            return fx_meet(c, self.fx_scan_body(m, owner, n.as_data.while_stmt.body, depth + 1));
        }
        let d = a.ext_for(id);
        let mut acc = self.fx_scan_expr(m, owner, d.iterable, depth + 1, true);
        if acc == FX_NO {
            return FX_NO;
        }
        if a.at_const(d.iterable).kind != NodeKind::NODE_RANGE {
            switch a.call_info_of(id) {
                Some(ci) => {
                    let nd = DefId { module: irl::ci_module(ci), node: irl::ci_decl(ci) };
                    acc = self.fx_scan_callee(m, owner, id, nd, acc, true);
                    if acc == FX_NO {
                        return FX_NO;
                    }
                },
                None => {
                    let t = self.tof(m, a, d.iterable);
                    if t == TYPE_NONE || a.type_at(t).kind != TypeKind::TYPE_ARRAY && a.type_at(t).kind != TypeKind::TYPE_SLICE {
                        return FX_MAYBE;
                    }
                },
            }
        }
        return fx_meet(acc, self.fx_scan_body(m, owner, d.body, depth + 1));
    }

    fn fx_scan_match(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, depth: u32) u8 {
        let a = self.p().module_ast_const(m);
        let mut acc = self.fx_scan_expr(m, owner, a.at_const(id).as_data.match_expr.value, depth + 1, true);
        let arms = a.at_const(id).as_data.match_expr.arms;
        for i in 0..arms.len {
            if acc != FX_YES {
                return acc;
            }
            let arm = a.at_const(a.list(arms)[i as usize]).as_data.match_arm;
            acc = fx_meet(acc, self.fx_scan_pat(m, arm.pattern, depth + 1));
            if arm.guard != NODE_NONE {
                acc = fx_meet(acc, self.fx_scan_expr(m, owner, arm.guard, depth + 1, true));
            }
            acc = fx_meet(acc, self.fx_scan_body(m, owner, arm.body, depth + 1));
        }
        return acc;
    }

    fn fx_pat_lit_ok(self: &Self, m: ModuleId, vn: NodeId) bool {
        let a = self.p().module_ast_const(m);
        let mut b = BuiltinType::BT_COUNT;
        let _ = self.bt_of(m, self.tof(m, a, vn), &mut b);
        return b != BuiltinType::BT_COUNT && (bt_signed(b) || bt_unsigned(b) || b == BuiltinType::BT_BOOL);
    }

    fn fx_scan_pat(self: &mut Self, m: ModuleId, pid: NodeId, depth: u32) u8 {
        if depth > 64 {
            return FX_MAYBE;
        }
        let a = self.p().module_ast_const(m);
        let n = a.at_const(pid);
        switch n.kind {
            NODE_PATTERN_WILDCARD => {
                return FX_YES;
            },
            NODE_PATTERN_LITERAL => {
                if self.fx_pat_lit_ok(m, n.as_data.single.value) {
                    return FX_YES;
                }
            },
            NODE_PATTERN_RANGE => {
                let sn = n.as_data.pattern_range.start;
                let en = n.as_data.pattern_range.end;
                let mut ok = true;
                if sn != NODE_NONE {
                    ok = self.fx_scan_pat(m, sn, depth + 1) == FX_YES;
                }
                if ok && en != NODE_NONE {
                    ok = self.fx_scan_pat(m, en, depth + 1) == FX_YES;
                }
                if ok {
                    return FX_YES;
                }
            },
            NODE_PATTERN_FIELD => {
                let children = n.as_data.pattern.children;
                if n.as_data.pattern.name == NODE_NONE || children.len != 1 {
                    return FX_MAYBE;
                }
                let child = a.list(children)[0];
                if a.at_const(child).kind == NodeKind::NODE_IDENTIFIER {
                    return FX_YES;
                }
                return self.fx_scan_pat(m, child, depth + 1);
            },
            NODE_PATTERN_SLICE | NODE_PATTERN_REST => {
                return FX_MAYBE;
            },
            NODE_PATTERN_NAME | NODE_PATTERN_OR | NODE_PATTERN_TUPLE | NODE_PATTERN_STRUCT => {
                if n.kind == NodeKind::NODE_PATTERN_TUPLE || n.kind == NodeKind::NODE_PATTERN_STRUCT {
                    let pname = n.as_data.pattern.name;
                    if pname == NODE_NONE {
                        if n.kind == NodeKind::NODE_PATTERN_STRUCT || n.as_data.pattern.children.len != 1 {
                            return FX_MAYBE;
                        }
                    } else {
                        let d = a.resolution_def(pname);
                        if d.node == NODE_NONE || self.p().module_ast_const(d.module).at_const(d.node).kind != NodeKind::NODE_VARIANT {
                            return FX_MAYBE;
                        }
                        if n.kind == NodeKind::NODE_PATTERN_STRUCT && !unsafe self.p().module_ast_const(d.module).at_const(
                            d.node,
                        ).as_data.variant.struct_payload {
                            return FX_MAYBE;
                        }
                    }
                }
                let children = n.as_data.pattern.children;
                for i in 0..children.len {
                    if self.fx_scan_pat(m, a.list(children)[i as usize], depth + 1) != FX_YES {
                        return FX_MAYBE;
                    }
                }
                return FX_YES;
            },
            _ => {},
        }
        return FX_MAYBE;
    }

    fn fx_scan_expr(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, depth: u32, deep: bool) u8 {
        if id == NODE_NONE {
            return FX_YES;
        }
        if depth > 64 {
            return FX_MAYBE;
        }
        let a = self.p().module_ast_const(m);
        if self.ty_no_const(m, self.tof(m, a, id), 0) {
            return self.fx_disq(m, owner, id, "uses a '@no_const' type", deep);
        }
        let n = a.at_const(id);
        switch n.kind {
            NODE_LITERAL | NODE_SIZEOF | NODE_ALIGNOF => {
                return FX_YES;
            },
            NODE_IDENTIFIER => {
                let d = a.resolution_def(id);
                if d.node != NODE_NONE && self.p().module_ast_const(d.module).at_const(d.node).kind == NodeKind::NODE_CONST && unsafe self.p().module_ast_const(
                    d.module,
                ).at_const(d.node).as_data.const_def.is_static_mut {
                    return self.fx_disq(m, owner, id, "accesses a 'static mut'", deep);
                }
                return FX_YES;
            },
            NODE_MEMBER => {
                if n.as_member().path {
                    let d = a.resolution_def(id);
                    if d.node != NODE_NONE && self.p().module_ast_const(d.module).at_const(d.node).kind == NodeKind::NODE_CONST && unsafe self.p().module_ast_const(
                        d.module,
                    ).at_const(d.node).as_data.const_def.is_static_mut {
                        return self.fx_disq(m, owner, id, "accesses a 'static mut'", deep);
                    }
                    return FX_YES;
                }
                return self.fx_scan_expr(m, owner, n.as_data.member.object, depth + 1, deep);
            },
            NODE_UNARY => {
                let operand = n.as_data.unary.operand;
                if a.at_const(operand).kind == NodeKind::NODE_BLOCK {
                    return self.fx_scan_stmts(m, owner, operand, depth + 1, deep);
                }
                return self.fx_scan_expr(m, owner, operand, depth + 1, deep);
            },
            NODE_BINARY | NODE_ASSIGNMENT => {
                let l = self.fx_scan_expr(m, owner, n.as_data.binary.left, depth + 1, deep);
                if l == FX_NO {
                    return FX_NO;
                }
                return fx_meet(l, self.fx_scan_expr(m, owner, n.as_data.binary.right, depth + 1, deep));
            },
            NODE_CAST => {
                return self.fx_scan_expr(m, owner, n.as_data.cast.expression, depth + 1, deep);
            },
            NODE_INDEX => {
                let o = self.fx_scan_expr(m, owner, n.as_data.index.object, depth + 1, deep);
                if o == FX_NO {
                    return FX_NO;
                }
                return fx_meet(o, self.fx_scan_expr(m, owner, n.as_data.index.index, depth + 1, deep));
            },
            NODE_STRUCT_INITIALIZER => {
                let tn = n.as_data.struct_initializer.ty;
                let mut vd = a.resolution_def(tn);
                if vd.node == NODE_NONE {
                    vd = DefId { module: m, node: a.resolution(tn) };
                }
                if vd.node != NODE_NONE && self.has_attr(vd.module, vd.node, AttrKind::ATTR_NO_CONST) {
                    return self.fx_disq(m, owner, id, "constructs a '@no_const' value", deep);
                }
                let fields = n.as_data.struct_initializer.fields;
                let mut acc = FX_YES;
                for i in 0..fields.len {
                    let fid = a.list(fields)[i as usize];
                    if a.at_const(fid).kind == NodeKind::NODE_FIELD_INITIALIZER {
                        acc = fx_meet(
                            acc,
                            self.fx_scan_expr(
                                m,
                                owner,
                                a.at_const(fid).as_data.field_initializer.value,
                                depth + 1,
                                deep,
                            ),
                        );
                    }
                    if acc == FX_NO {
                        return FX_NO;
                    }
                }
                if n.as_data.struct_initializer.base != NODE_NONE {
                    acc = fx_meet(acc, self.fx_scan_expr(m, owner, n.as_data.struct_initializer.base, depth + 1, deep));
                }
                return acc;
            },
            NODE_ARRAY_LITERAL | NODE_TUPLE => {
                let elements = n.as_data.array_literal.elements;
                let mut acc = FX_YES;
                for i in 0..elements.len {
                    acc = fx_meet(acc, self.fx_scan_expr(m, owner, a.list(elements)[i as usize], depth + 1, deep));
                    if acc == FX_NO {
                        return FX_NO;
                    }
                }
                return acc;
            },
            NODE_RANGE => {
                let st = self.fx_scan_expr(m, owner, n.as_data.pattern_range.start, depth + 1, deep);
                if st == FX_NO {
                    return FX_NO;
                }
                return fx_meet(st, self.fx_scan_expr(m, owner, n.as_data.pattern_range.end, depth + 1, deep));
            },
            NODE_BLOCK => {
                return self.fx_scan_stmts(m, owner, id, depth + 1, deep);
            },
            NODE_CALL => {
                return self.fx_scan_call(m, owner, id, depth, deep);
            },
            NODE_IF => {
                if deep {
                    let c = self.fx_scan_expr(m, owner, n.as_data.if_stmt.condition, depth + 1, true);
                    if c == FX_NO {
                        return FX_NO;
                    }
                    let t = fx_meet(c, self.fx_scan_body(m, owner, n.as_data.if_stmt.then_branch, depth + 1));
                    if t == FX_NO {
                        return FX_NO;
                    }
                    return fx_meet(t, self.fx_scan_body(m, owner, n.as_data.if_stmt.else_branch, depth + 1));
                }
            },
            NODE_MATCH => {
                if deep {
                    return self.fx_scan_match(m, owner, id, depth);
                }
            },
            _ => {},
        }
        return FX_MAYBE;
    }

    const fn bits_name(self: &Self, fm: ModuleId, nm: tok::Span) bool {
        return self.span_is(fm, nm, "sc_ctz64") || self.span_is(fm, nm, "sc_clz64") || self.span_is(
            fm,
            nm,
            "sc_popcount64",
        );
    }

    const fn wrap_name(self: &Self, fm: ModuleId, nm: tok::Span) bool {
        for n in [
            "sc_wadd64",
            "sc_wsub64",
            "sc_wmul64",
            "sc_wshl64",
            "sc_wshr64",
            "sc_wsar64",
            "sc_mulo_u64",
            "sc_mulo_i64",
        ] {
            if self.span_is(fm, nm, n) {
                return true;
            }
        }
        return false;
    }

    const fn intercept_name(self: &Self, fm: ModuleId, nm: tok::Span) bool {
        if self.span_is(fm, nm, "malloc") || self.span_is(fm, nm, "sc_lk_malloc_idx") || self.span_is(fm, nm, "realloc") || self.span_is(
            fm,
            nm,
            "free",
        ) || self.span_is(fm, nm, "sc_lk_free_sized") || self.span_is(fm, nm, "memset") || self.span_is(
            fm,
            nm,
            "memcpy",
        ) || self.span_is(fm, nm, "memmove") || self.span_is(fm, nm, "memcmp") || self.span_is(fm, nm, "abort") || self.span_is(
            fm,
            nm,
            "__sc_panic_str",
        ) || self.span_is(fm, nm, "__sc_panic_str2") || self.span_is(fm, nm, "__sc_panic") || self.span_is(
            fm,
            nm,
            "sc_int_overflow",
        ) || self.span_is(fm, nm, "sc_int_div_zero") || self.span_is(fm, nm, "sc_int_div_overflow") || self.span_is(
            fm,
            nm,
            "sc_has_i128",
        ) || self.span_is(fm, nm, "sc_has_f16") || self.bits_name(fm, nm) || self.wrap_name(fm, nm) {
            return true;
        }
        let mut f32suf = false;
        let name = self.libm_name(fm, nm, &mut f32suf);
        if name.len() == 0 {
            return false;
        }
        if name == "fma" {
            return true;
        }
        return libm1(name, 0.0).ok || libm2(name, 0.0, 0.0).ok;
    }

    fn fx_scan_call(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, depth: u32, deep: bool) u8 {
        let a = self.p().module_ast_const(m);
        let mut callee = a.at_const(id).as_data.call.callee;
        if a.at_const(callee).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            callee = a.at_const(callee).as_data.specialization.expression;
        }
        let ck = a.at_const(callee).kind;
        let call_args = a.at_const(id).as_data.call.args;
        let mut acc = FX_YES;
        for i in 0..call_args.len {
            acc = fx_meet(acc, self.fx_scan_expr(m, owner, a.list(call_args)[i as usize], depth + 1, deep));
            if acc == FX_NO {
                return FX_NO;
            }
        }
        if deep && call_args.len > 7 {
            acc = FX_MAYBE;
        }
        let mut is_path = ck == NodeKind::NODE_IDENTIFIER;
        if ck == NodeKind::NODE_MEMBER && a.at_const(callee).as_member().path {
            is_path = true;
        }
        if !is_path {
            if ck != NodeKind::NODE_MEMBER {
                return FX_MAYBE;
            }
            let o = self.fx_scan_expr(m, owner, a.at_const(callee).as_data.member.object, depth + 1, deep);
            if o == FX_NO {
                return FX_NO;
            }
            acc = fx_meet(acc, o);
            if !deep {
                return FX_MAYBE;
            }
        }
        let mut fd = a.resolution_def(callee);
        if fd.node == NODE_NONE && ck == NodeKind::NODE_MEMBER {
            fd = a.resolution_def(a.at_const(callee).as_data.member.member);
        }
        if fd.node == NODE_NONE && ck == NodeKind::NODE_IDENTIFIER {
            fd = DefId { module: m, node: a.resolution(callee) };
        }
        if fd.node == NODE_NONE {
            return FX_MAYBE;
        }
        return self.fx_scan_callee(m, owner, id, fd, acc, deep);
    }

    fn fx_scan_callee(self: &mut Self, m: ModuleId, owner: NodeId, id: NodeId, fd: DefId, acc: u8, deep: bool) u8 {
        let fa = self.p().module_ast_const(fd.module);
        let dk = fa.at_const(fd.node).kind;
        if dk == NodeKind::NODE_VARIANT {
            if deep {
                let mut vp: i32 = 0;
                let ed = self.variant_enum(fd.module, fd.node, &mut vp);
                if vp < 0 || !self.p().module_ast_const(fd.module).enum_has_payload(ed) || self.user_free(fd.module, ed) {
                    return fx_meet(acc, FX_MAYBE);
                }
            }
            return acc;
        }
        if dk != NodeKind::NODE_FUNCTION {
            return FX_MAYBE;
        }
        let cfd = fa.ext(fd.node).function;
        if cfd.is_extern() && cfd.body == NODE_NONE {
            let nm = fa.at_const(cfd.name).as_data.name.text;
            if self.intercept_name(fd.module, nm) {
                return acc;
            }
            return self.fx_disq(m, owner, id, "calls an extern function", deep);
        }
        if cfd.is_variadic() {
            return self.fx_disq(m, owner, id, "calls a variadic function", deep);
        }
        if cfd.body == NODE_NONE {
            return FX_MAYBE;
        }
        if deep {
            let mut cont2 = NODE_NONE;
            if self.container_of(fd.module, fd.node, &mut cont2) == 2 {
                return fx_meet(acc, FX_MAYBE);
            }
            if fa.build_gated(fd.node) {
                return fx_meet(acc, FX_MAYBE);
            }
        }
        let cv = self.fx_get_in(fd.module, fd.node, deep);
        if cv == FX_NO {
            return self.fx_disq(m, owner, id, "calls a function that cannot be evaluated at compile time", deep);
        }
        if cv == FX_ONSTACK {
            if deep {
                return fx_meet(acc, FX_MAYBE);
            }
            return acc;
        }
        return fx_meet(acc, cv);
    }

    pub(package) fn eval(self: &mut Self, m: ModuleId, id: NodeId) IVal {
        self.eng_enter();
        let r = self.eval_g(m, id);
        self.eng_leave();
        return r;
    }

    /// Return true only when the current thread is already inside a fold (preventing same-thread state clobber
    /// without making cross-task folds depend on thread scheduling).
    pub(package) fn folding_self(self: &Self) bool {
        if self.elock_on && unsafe atomic::load_usize(&self.elock_owner, 0) != Interp::etok() {
            return false;
        }
        return self.in_run != 0 || self.ev_depth != 0;
    }

    /// Suppress fold-error recording during speculative `const fn` call folding (serialized under engine lock).
    pub(package) fn pause_folds(self: &mut Self) {
        self.eng_enter();
        self.record_pause += 1;
        self.eng_leave();
    }

    pub(package) fn resume_folds(self: &mut Self) {
        self.eng_enter();
        self.record_pause -= 1;
        self.eng_leave();
    }

    /// Evaluate `(m, id)` into up to `FOLD_LEAVES` scalar/string leaves (cached across lowering passes).
    pub(package) fn eval_leaves(
        self: &mut Self,
        m: ModuleId,
        id: NodeId,
        out: &mut Vector<Leaf>,
        bytes: &mut Vector<u8>,
    ) bool {
        self.eng_enter();
        let key = m as u64 << 32 | id as u64;
        if self.fold_memo.contains_key(&key) {
            self.note_deps(key);
        }
        switch self.fold_memo.get(&key) {
            Some(i) => {
                let ok = *i >= 0;
                if ok {
                    let r = self.fold_rows.at((*i) as usize);
                    out.extend_copy(&r.leaves);
                    bytes.extend_copy(&r.bytes);
                }
                self.eng_leave();
                return ok;
            },
            None => {},
        }
        self.eval_reset(m);
        let ik = self.init_of(key);
        let mk = self.rd_enter(key, ik != u64::MAX);
        self.ev_depth += 1;
        self.ndepth += 1;
        let v = self.run_root(m, id);
        self.ndepth -= 1;
        self.ev_depth -= 1;
        self.val_note(ik, v, !self.failed && v.kind != IV_NONE);
        self.rd_leave(key, mk);
        let mut r = FoldRow { leaves: Vector::<Leaf>::new(), bytes: Vector::<u8>::new() };
        let ok = !self.failed && !self.deferred && self.flatten(v, 0, &mut r);
        self.failed = false;
        if ok {
            out.extend_copy(&r.leaves);
            bytes.extend_copy(&r.bytes);
            self.fold_memo.insert(key, self.fold_rows.len() as i64);
            self.fold_rows.push(r);
        } else if !self.deferred {
            self.fold_memo.insert(key, -1);
        }
        self.eng_leave();
        return ok;
    }

    fn cache_fold(self: &mut Self, m: ModuleId, id: NodeId, key: u64, v: IVal) {
        if self.item_unseen || self.used_has_probe || self.fold_memo.contains_key(&key) {
            return;
        }
        let a = self.p().module_ast_const(m);
        if !a.valid(id) || a.at_const(id).kind != NodeKind::NODE_CALL || !self.visible_node(m, id) {
            return;
        }
        let mut r = FoldRow { leaves: Vector::<Leaf>::new(), bytes: Vector::<u8>::new() };
        if self.flatten(v, 0, &mut r) {
            self.fold_memo.insert(key, self.fold_rows.len() as i64);
            self.fold_rows.push(r);
        }
    }

    pub(package) fn variant_of(self: &mut Self, m: ModuleId, dn: NodeId, tag: i64) i64 {
        self.eng_enter();
        let r = self.variant_ordinal(m, dn, tag);
        self.failed = false;
        self.eng_leave();
        return r;
    }

    fn flatten(self: &mut Self, v: IVal, depth: u32, r: &mut FoldRow) bool {
        if r.leaves.len() >= FOLD_LEAVES || depth > 16 {
            return false;
        }
        if v.uninit != 0 && (v.kind == IV_INT || v.kind == IV_BOOL || v.kind == IV_FLOAT || v.kind == IV_STR) {
            r.leaves.push(Leaf { kind: LF_UNINIT, v: 0 });
            return true;
        }
        if v.kind == IV_INT || v.kind == IV_BOOL {
            r.leaves.push(Leaf { kind: pick(v.kind == IV_INT, LF_INT, LF_BOOL), v: v.i });
            return true;
        }
        if v.kind == IV_FLOAT {
            let b = if v.f != v.f && v.i >> 32 == 1 {
                let w = v.i as u64 & 0xFFFFFFFF;
                w >> 31 << 63 | 0x7FFu64 << 52 | (w & 0x7FFFFF) << 29
            } else {
                v.f.to_bits()
            };
            r.leaves.push(Leaf { kind: LF_FLOAT, v: b as i64 });
            return true;
        }
        if v.kind != IV_STR && v.kind != IV_OBJ {
            return false;
        }
        let op = self.obj_ptr(v.i as u32);
        if v.kind == IV_STR || op != null && unsafe (*op).dn != NODE_NONE && self.decl_view(
            unsafe (*op).dm,
            unsafe (*op).dn,
        ).kind == 1 {
            let at = r.bytes.len();
            if !self.str_bytes(v, &mut r.bytes) {
                return false;
            }
            r.leaves.push(Leaf { kind: LF_BYTES, v: at as i64 << 32 | (r.bytes.len() - at) as i64 });
            return true;
        }
        if op == null {
            return false;
        }
        let o = unsafe &*op;
        if o.dead != 0 || o.is_enum != 0 || o.heap != 0 || o.clos != 0 || o.item != 0 || o.frame != 0 || o.uactive >= 0 {
            return false;
        }
        for k in 0..o.slots.len() {
            if !self.flatten(*unsafe (*op).slots.at(k), depth + 1, r) {
                return false;
            }
        }
        return true;
    }

    fn run_root(self: &mut Self, m: ModuleId, id: NodeId) IVal {
        let mut lw = self.lowerer(m, id);
        lw.f.unchecked_view = !self.visible_node(m, id);
        let ok = if self.p().module_ast_const(m).at_const(id).kind == NodeKind::NODE_CONST {
            lw.lower_const(id)
        } else {
            lw.lower_expr_root(id)
        };
        if !ok {
            self.lower_refused(&lw);
            return none();
        }
        let args = Vector::<IVal>::new();
        return self.run(&lw.body, &args);
    }

    fn eval_g(self: &mut Self, m: ModuleId, id: NodeId) IVal {
        if id == NODE_NONE {
            return none();
        }
        let key = m as u64 << 32 | id as u64;
        self.note_deps(key);
        let mut memo_kind: u8 = IV_NONE;
        let mut memo_hit = false;
        let mut memo_v = none();
        switch self.ememo.get(&key) {
            Some(v) => {
                memo_hit = true;
                memo_kind = v.kind;
                memo_v = *v;
            },
            None => {},
        }
        if memo_hit {
            if memo_kind == EV_EVALUATING {
                self.it_trap(IT_TRAP_CYCLE, "cyclic constant dependency");
                self.failed = false;
                return none();
            }
            if memo_kind == EV_AGG_OK {
                return none();
            }
            return memo_v;
        }
        let top = self.ev_depth == 0 && self.in_run == 0;
        if top {
            self.eval_reset(m);
            return self.eval_g_run(m, id, key, true);
        }
        if self.fold_fail.contains(&key) || self.defer_base >= 0 && self.defer_deep(DT_FOLD, key, m, id) {
            return none();
        }
        if self.defer_base >= 0 {
            return self.eval_g_run(m, id, key, false);
        }
        let mut ds = self.defer_enter();
        let failed0 = self.failed;
        let mut v = none();
        loop {
            v = self.eval_g_run(m, id, key, false);
            if !self.deferred {
                break;
            }
            if !self.defer_retry(&mut ds, dtask_id(DT_FOLD, key)) {
                self.trap = ds.trap;
                self.trap_kind = ds.kind;
                self.trap_nframes = ds.nframes;
                self.failed = failed0;
                v = none();
                break;
            }
        }
        self.defer_leave();
        return v;
    }

    fn eval_g_run(self: &mut Self, m: ModuleId, id: NodeId, key: u64, top: bool) IVal {
        let mk = self.rd_enter(key, self.init_of(key) != u64::MAX);
        let v = self.eval_g_fold(m, id, key, top);
        self.rd_leave(key, mk);
        return v;
    }

    fn eval_g_fold(self: &mut Self, m: ModuleId, id: NodeId, key: u64, top: bool) IVal {
        let failed0 = self.failed;
        self.ememo.insert(key, IVal { kind: EV_EVALUATING, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 });
        let mut iso = Option::<Iso>::None;
        if !top {
            iso = Some(self.iso_enter());
        }
        self.ev_depth += 1;
        self.ndepth += 1;
        let v = self.run_root(m, id);
        self.ndepth -= 1;
        self.ev_depth -= 1;
        self.val_note(self.init_of(key), v, !self.failed && v.kind != IV_NONE);
        switch iso {
            Some(s) => {
                self.iso_leave(s, false, true);
            },
            None => {},
        }
        if top && self.record_folds && self.record_pause == 0 && v.kind == IV_NONE && (it_trap_is_ub(self.trap_kind) || self.trap_in_constfn) {
            self.record_fold_err(m, id);
        }
        let scalar = !self.deferred && (v.kind == IV_INT || v.kind == IV_BOOL || v.kind == IV_FLOAT);
        let agg = !scalar && !self.failed && !self.deferred && (v.kind == IV_OBJ || v.kind == IV_PTR || v.kind == IV_FN || v.kind == IV_STR || v.kind == IV_UNIT);
        if top && (scalar || agg) {
            if self.keep_view == null {
                self.whole.insert(key);
            }
            self.cache_fold(m, id, key, v);
        }
        if scalar {
            self.ememo.insert(key, v);
        } else if agg {
            self.ememo.insert(key, IVal { kind: EV_AGG_OK, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 });
        } else {
            let _ = self.ememo.remove(&key);
            if !top && !self.deferred {
                self.fold_fail.insert(key);
            }
        }
        if !top {
            self.failed = failed0;
        } else {
            self.failed = false;
        }
        if scalar {
            return v;
        }
        return none();
    }

    /// Evaluate a SIMD lane-index list `(m, id)` under substitution `env` into `out` (cached under engine lock).
    pub(package) fn eval_lanes(self: &mut Self, m: ModuleId, id: NodeId, env: &Vector<irl::LSub>, out: &mut Vector<u64>) u8 {
        self.eng_enter();
        let mut key = plain_key(m, id);
        for i in 0..env.len() {
            let e = env.at(i);
            key = (key ^ (e.pm as u64 << 32 | e.pnode as u64)).wrapping_mul(1099511628211u64);
            key = (key ^ (e.am as u64 << 32 | e.at as u64)).wrapping_mul(1099511628211u64);
        }
        let row = self.lane_row(key, m, id, env);
        let lr = *self.lane_rows.at(row as usize);
        let rk = m as u64 << 32 | id as u64;
        if lr.ok {
            self.note_deps(rk);
            for k in 0..lr.vn {
                out.push(self.lane_pool[(lr.v0 + k) as usize]);
            }
            self.eng_leave();
            return 0;
        }
        let n0 = out.len();
        let mk = self.rd_enter(rk, false);
        let st = self.eval_lanes_at(m, id, env, out, row);
        self.rd_leave(rk, mk);
        if st == 0 && !self.deferred {
            let v0 = self.lane_pool.len() as u32;
            for k in n0..out.len() {
                self.lane_pool.push(out[k]);
            }
            let r = self.lane_rows.index_mut(row as usize);
            r.v0 = v0;
            r.vn = (out.len() - n0) as u32;
            r.ok = true;
        }
        self.eng_leave();
        return st;
    }

    pub(package) fn lane_row(self: &mut Self, h: u64, m: ModuleId, id: NodeId, env: &Vector<irl::LSub>) u32 {
        switch self.lane_memo.get(&h) {
            Some(v) => {
                let r = *self.lane_rows.at((*v) as usize);
                let mut same = r.m == m && r.id == id && r.en as usize == env.len();
                let mut i: usize = 0;
                while same && i < env.len() {
                    let a = self.lane_envs[r.e0 as usize + i];
                    let b = *env.at(i);
                    same = a.pm == b.pm && a.pnode == b.pnode && a.am == b.am && a.at == b.at;
                    i += 1;
                }
                if same {
                    return *v;
                }
            },
            None => {},
        }
        let row = self.lane_rows.len() as u32;
        self.lane_rows.push(
            LaneRow { m: m, id: id, e0: self.lane_envs.len() as u32, en: env.len() as u32, v0: 0, vn: 0, ok: false },
        );
        for i in 0..env.len() {
            self.lane_envs.push(*env.at(i));
        }
        self.lane_memo.insert(h, row);
        return row;
    }

    fn eval_lanes_at(self: &mut Self, m: ModuleId, id: NodeId, env: &Vector<irl::LSub>, out: &mut Vector<u64>, key: u64) u8 {
        if self.ev_depth == 0 && self.in_run == 0 {
            return self.eval_lanes_run(m, id, env, out);
        }
        switch self.lane_fail.get(&key) {
            Some(st) => {
                return *st;
            },
            None => {},
        }
        if self.defer_base >= 0 {
            if self.defer_deep(DT_LANES, key, m, id) {
                return 1;
            }
            return self.lane_run(m, id, env, out, key);
        }
        let mut ds = self.defer_enter();
        let failed0 = self.failed;
        let n0 = out.len();
        let mut st: u8 = 1;
        loop {
            out.truncate(n0);
            st = self.lane_run(m, id, env, out, key);
            if !self.deferred {
                break;
            }
            if !self.defer_retry(&mut ds, dtask_id(DT_LANES, key)) {
                self.trap = ds.trap;
                self.trap_kind = ds.kind;
                self.trap_nframes = ds.nframes;
                self.failed = failed0;
                out.truncate(n0);
                st = 1;
                break;
            }
        }
        self.defer_leave();
        return st;
    }

    fn lane_run(self: &mut Self, m: ModuleId, id: NodeId, env: &Vector<irl::LSub>, out: &mut Vector<u64>, key: u64) u8 {
        self.ndepth += 1;
        let st = self.eval_lanes_run(m, id, env, out);
        self.ndepth -= 1;
        if st != 0 && !self.deferred {
            self.lane_fail.insert(key, st);
        }
        return st;
    }

    fn eval_lanes_run(self: &mut Self, m: ModuleId, id: NodeId, env: &Vector<irl::LSub>, out: &mut Vector<u64>) u8 {
        let top = self.ev_depth == 0 && self.in_run == 0;
        if top {
            self.eval_reset(m);
        }
        let failed0 = self.failed;
        let sb0 = self.subst.len();
        let mut lw = self.lowerer(m, id);
        lw.f.unchecked_view = !self.visible_node(m, id);
        for i in 0..env.len() {
            let e = *env.at(i);
            let mut am = e.am;
            let mut at = e.at;
            let mut hops = 0;
            while hops < 16 && self.p().module_ast_const(am).type_at(at).kind == TypeKind::TYPE_GENERIC {
                let y = *self.p().module_ast_const(am).type_at(at);
                let mut j = env.len();
                while j > 0 && !(env.at(j - 1).pm == y.module && env.at(j - 1).pnode == y.as_data.decl) {
                    j -= 1;
                }
                if j == 0 {
                    break;
                }
                am = env.at(j - 1).am;
                at = env.at(j - 1).at;
                hops += 1;
            }
            self.subst.push(ISub { pmod: e.pm, pnode: e.pnode, am: am, at: at });
            lw.env.push(e);
        }
        let prev_base = self.sub_base;
        self.sub_base = sb0;
        self.ev_depth += 1;
        let mut st: u8 = 1;
        let mut iso = Option::<Iso>::None;
        if !top {
            iso = Some(self.iso_enter());
        }
        if lw.lower_expr_root(id) {
            let args = Vector::<IVal>::new();
            let v = self.run(&lw.body, &args);

            let oid = v.i as u32;
            if v.kind == IV_OBJ && self.obj_valid(oid) {
                st = 0;
                let olen = self.obj_ref(oid).slots.len();
                for k in 0..olen {
                    let x = self.obj_ref(oid).slots[k];
                    if x.kind != IV_INT {
                        st = 1;
                    }
                    out.push(x.i as u64);
                }
            } else if self.trap.len() != 0 {
                st = 2;
            }
        }
        switch iso {
            Some(s) => {
                self.iso_leave(s, false, true);
            },
            None => {},
        }
        self.ev_depth -= 1;
        self.sub_base = prev_base;
        self.subst.truncate(sb0);
        self.failed = !top && failed0;
        return st;
    }

    pub(package) fn eval_list(self: &mut Self, m: ModuleId, id: NodeId, out: &mut Vector<u64>) u8 {
        let env = Vector::<irl::LSub>::new();
        return self.eval_lanes(m, id, &env, out);
    }

    /// Unmemoized evaluation of `id` under explicit generic bindings (used for per-instance `static_assert`s).
    pub(package) fn eval_typed(
        self: &mut Self,
        m: ModuleId,
        id: NodeId,
        pmod: ModuleId,
        params: *const NodeId,
        am2: *const ModuleId,
        at2: *const TypeId,
        n: u8,
    ) IVal {
        if id == NODE_NONE || self.ev_depth != 0 || self.in_run != 0 {
            return none();
        }
        self.eval_reset(m);
        let sb0 = self.subst.len();
        for i in 0..n {
            self.subst.push(
                ISub {
                    pmod: pmod,
                    pnode: unsafe params[i as usize],
                    am: unsafe am2[i as usize],
                    at: unsafe at2[i as usize],
                },
            );
        }
        let prev_base = self.sub_base;
        self.sub_base = sb0;
        let mut lw = self.lowerer(m, id);
        lw.f.unchecked_view = !self.visible_node(m, id);
        for i in 0..n {
            let sb = *self.subst.at(sb0 + i as usize);
            lw.env.push(irl::LSub { pm: sb.pmod, pnode: sb.pnode, am: sb.am, at: sb.at });
        }
        let mut v = none();
        self.ev_depth += 1;
        if lw.lower_expr_root(id) {
            let args = Vector::<IVal>::new();
            v = self.run(&lw.body, &args);
        } else {
            self.lower_refused(&lw);
        }
        self.ev_depth -= 1;
        self.sub_base = prev_base;
        self.subst.truncate(sb0);
        self.failed = false;
        if v.kind == IV_INT || v.kind == IV_BOOL || v.kind == IV_FLOAT {
            return v;
        }
        return none();
    }

    pub(package) const fn variant_count_of(self: &Self, dm: ModuleId, dn: NodeId) u32 {
        let a = self.p().module_ast_const(dm);
        let ms = a.ext(dn).aggregate.members;
        let mut n: u32 = 0;
        for i in 0..ms.len {
            if a.at_const(a.list(ms)[i as usize]).kind == NodeKind::NODE_VARIANT {
                n += 1;
            }
        }
        return n;
    }

    /// Return the `TypeTag` variant ordinal pinned by `std/core.spc`, or `-1` if untaggable.
    pub(package) const fn ti_tag(
        self: &Self,
        tm: ModuleId,
        tt: TypeId,
        strm: ModuleId,
        strn: NodeId,
        slm: ModuleId,
        sln: NodeId,
    ) i64 {
        let a0 = self.p().module_ast_const(tm);
        let y = *a0.type_at(tt);
        if y.kind == TypeKind::TYPE_BUILTIN {
            switch y.builtin() {
                BT_VOID => {
                    return 0;
                },
                BT_BOOL => {
                    return 1;
                },
                BT_I8 | BT_I16 | BT_I32 | BT_I64 | BT_ISIZE => {
                    return 2;
                },
                BT_CHAR | BT_U8 | BT_U16 | BT_U32 | BT_U64 | BT_USIZE => {
                    return 3;
                },
                BT_F32 | BT_F64 => {
                    return 4;
                },
                BT_C32 | BT_C64 => {
                    return 5;
                },
                BT_VALIST => {
                    return 17;
                },
                _ => {
                    return 0 - 1;
                },
            }
        }
        if y.kind == TypeKind::TYPE_POINTER {
            return 6;
        }
        if y.kind == TypeKind::TYPE_REFERENCE {
            return 7;
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            return 8;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return 9;
        }
        if y.kind == TypeKind::TYPE_DYN {
            return 16;
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
            return 17;
        }
        if y.is_vec() {
            return pick(y.kind == TypeKind::TYPE_SIMD, 18i64, 19i64);
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_INSTANCE {
            let mut dm = y.module;
            let mut dn = y.as_data.decl;
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *a0.instance(y.as_data.inst);
                dm = it.module;
                dn = it.decl;
                if dm == slm && dn == sln {
                    return 10;
                }
                let da = self.p().module_ast_const(dm);
                let tnm = da.at_const(da.ext_name(dn)).as_data.name.text;
                if dm == slm && self.span_is(dm, tnm, "SliceMut") {
                    return 10;
                }
                let tname = self.src_of(dm).slice(tnm.start as usize, tnm.end as usize);
                if self.p().modules[dm as usize].prelude && tname.starts_with("Tuple") && tname.len() > 5 && tname.byte_at(
                    5,
                ) >= b'1' && tname.byte_at(5) <= b'9' {
                    return 12;
                }
            }
            if dm == strm && dn == strn {
                return 11;
            }
            let d = self.p().module_ast_const(dm).at_const(dn);
            if d.kind == NodeKind::NODE_ENUM {
                return 15;
            }
            if d.kind != NodeKind::NODE_STRUCT {
                return 0 - 1;
            }
            if self.p().module_ast_const(dm).ext_agg(dn).is_union {
                return 14;
            }
            if self.p().module_ast_const(dm).ext_agg(dn).is_tuple {
                return 12;
            }
            return 13;
        }
        return 0 - 1;
    }

    /// Queue a `static_assert` condition for `flush_asserts`; `strict` reports failure if still unevaluable.
    pub(package) fn defer_assert(self: &mut Self, m: ModuleId, cond: NodeId, strict: bool) {
        self.eng_enter();
        self.pending.push(strict as u64 << 63 | m as u64 << 32 | cond as u64);
        self.eng_leave();
    }

    pub(package) fn defer_inst_assert(self: &mut Self, r: InstAssert) {
        self.eng_enter();
        self.inst_asserts.push(r);
        self.eng_leave();
    }

    pub(package) fn defer_const(self: &mut Self, m: ModuleId, decl: NodeId, strict: bool) {
        self.eng_enter();
        self.pending_consts.push(m as u64 << 32 | decl as u64);
        self.pending_strict.push(strict);
        self.eng_leave();
    }

    pub(package) const fn pending_module(self: &Self, k: usize) ModuleId {
        return (self.pending[k] >> 32 & 0xFFFFu64) as ModuleId;
    }

    /// Re-evaluate all deferred `static_assert`s once all modules are typed and report traps or strict failures.
    pub(package) fn flush_asserts(
        self: &mut Self,
        err: fn(*mut void, ModuleId, NodeId, *const char) void,
        ctx: *mut void,
    ) {
        for i in 0..self.pending.len() {
            let pk = self.pending[i];
            let m = self.pending_module(i);
            let cond = (pk & 0xFFFFFFFFu64) as NodeId;
            let v = self.eval(m, cond);
            if v.kind == IV_BOOL && v.i == 0 {
                err(ctx, m, cond, null);
            } else if v.kind == IV_NONE && self.trap.len() != 0 {
                let _ = self.trap_detail();
                err(ctx, m, cond, self.dbuf.cstr());
            } else if v.kind == IV_NONE && pk >> 63 != 0 {
                err(ctx, m, cond, "the condition does not fold to a constant".ptr() as *const char);
            }
        }
        self.pending.clear();
    }

    pub(package) fn folded_agg(self: &Self, m: ModuleId, id: NodeId) bool {
        return switch self.ememo.get(&(m as u64 << 32 | id as u64)) {
            Some(v) => v.kind == EV_AGG_OK,
            None => false,
        };
    }

    /// Re-evaluate all deferred constant initializers once all modules are typed and report failures.
    pub(package) fn flush_consts(
        self: &mut Self,
        err: fn(*mut void, ModuleId, NodeId, *const char) void,
        ctx: *mut void,
    ) {
        for i in 0..self.pending_consts.len() {
            let pk = self.pending_consts[i];
            let m = (pk >> 32) as ModuleId;
            let decl = (pk & 0xFFFFFFFFu64) as NodeId;
            let value = self.p().module_ast_const(m).at_const(decl).as_data.const_def.value;
            let v = self.eval(m, value);
            if v.kind != IV_NONE {
                continue;
            }
            if self.trap.len() == 0 && self.eval_static(m, value).ok {
                continue;
            }
            if self.trap.len() != 0 {
                let _ = self.trap_detail();
                err(ctx, m, decl, self.dbuf.cstr());
            } else if self.pending_strict[i] {
                err(ctx, m, decl, "the initializer does not fold to a constant".ptr() as *const char);
            }
        }
        self.pending_consts.clear();
        self.pending_strict.clear();
    }

    pub(package) fn eval_type_info_export(self: &mut Self, m: ModuleId, rty: TypeId, am: ModuleId, at: TypeId) StaticRes {
        let bad = StaticRes { ok: false, root: 0 };
        if self.ev_depth != 0 || self.in_run != 0 || self.nframes != 0 {
            return bad;
        }
        let tih = self.p().prelude_lookup("TypeInfo", true);
        if tih.node == NODE_NONE {
            return bad;
        }
        self.eval_reset(m);
        self.ev_depth += 1;
        let v = self.type_info_decl(m, tih.mid, tih.node, rty, am, at);
        self.ev_depth -= 1;
        if self.failed || v.kind != IV_OBJ {
            self.failed = false;
            return bad;
        }
        let r = self.capture(v, false);
        self.failed = false;
        return r;
    }

    /// Extract scalar and slice-length fields of `TypeInfo` for `(am, at)` without serializing static `.rodata`.
    pub(package) fn eval_type_info_summary(self: &mut Self, m: ModuleId, am: ModuleId, at: TypeId, out: &mut TiSummary) bool {
        if self.ev_depth != 0 || self.in_run != 0 || self.nframes != 0 {
            return false;
        }
        let tih = self.p().prelude_lookup("TypeInfo", true);
        if tih.node == NODE_NONE {
            return false;
        }
        let a9 = unsafe &mut *self.p().module_ast_ptr(am);
        let rty = a9.intern_type(Ty { kind: TYPE_STRUCT, module: tih.mid, as_data: TyAs { decl: tih.node } });
        self.eval_reset(m);
        self.ev_depth += 1;
        let v = self.type_info_decl(m, tih.mid, tih.node, rty, am, at);
        self.ev_depth -= 1;
        if self.failed || v.kind != IV_OBJ {
            self.failed = false;
            return false;
        }
        let oid = v.i as u32;
        let op = self.obj_ptr(oid);
        if op == null {
            self.failed = false;
            return false;
        }
        let i_name = self.ti_findf(tih.mid, tih.node, "name");
        let i_qname = self.ti_findf(tih.mid, tih.node, "qualified_name");
        let i_kind = self.ti_findf(tih.mid, tih.node, "kind");
        let i_elem = self.ti_findf(tih.mid, tih.node, "elem");
        let i_size = self.ti_findf(tih.mid, tih.node, "size");
        let i_align = self.ti_findf(tih.mid, tih.node, "align");
        let i_len = self.ti_findf(tih.mid, tih.node, "len");
        let i_fields = self.ti_findf(tih.mid, tih.node, "fields");
        let i_vars = self.ti_findf(tih.mid, tih.node, "variants");
        let i_meta = self.ti_findf(tih.mid, tih.node, "meta");
        let i_meths = self.ti_findf(tih.mid, tih.node, "methods");
        let i_attrs = self.ti_findf(tih.mid, tih.node, "attrs");
        if i_name < 0 || i_qname < 0 || i_kind < 0 || i_elem < 0 || i_size < 0 || i_align < 0 || i_len < 0 || i_fields < 0 || i_vars < 0 {
            self.failed = false;
            return false;
        }
        let slots = unsafe &(*op).slots;
        let mut bs = Vector::<u8>::new();
        if !self.str_bytes(*slots.at(i_name as usize), &mut bs) {
            self.failed = false;
            return false;
        }
        out.name.clear();
        for bi in 0..bs.len() {
            out.name.push_byte(bs[bi]);
        }
        bs.truncate(0);
        if !self.str_bytes(*slots.at(i_qname as usize), &mut bs) {
            self.failed = false;
            return false;
        }
        out.qname.clear();
        for bi in 0..bs.len() {
            out.qname.push_byte(bs[bi]);
        }
        out.kind = slots.at(i_kind as usize).i as u64;
        out.elem = slots.at(i_elem as usize).i as u64;
        out.size = slots.at(i_size as usize).i as u64;
        out.align = slots.at(i_align as usize).i as u64;
        out.len = slots.at(i_len as usize).i as u64;
        let sl_len = |idx: i32| {
            if idx < 0 || idx as usize >= slots.len() {
                return 0u64;
            }
            let sv = *slots.at(idx as usize);
            if sv.kind != IV_OBJ {
                return 0u64;
            }
            let sp = self.obj_ptr(sv.i as u32);
            if sp == null || unsafe (*sp).slots.len() < 2 {
                return 0u64;
            }
            return (unsafe (*sp).slots.at(1).i) as u64;
        };
        out.nfields = sl_len(i_fields);
        out.nvariants = sl_len(i_vars);
        out.nmeta = sl_len(i_meta);
        out.nmethods = sl_len(i_meths);
        out.nattrs = sl_len(i_attrs);
        self.failed = false;
        return true;
    }

    /// Evaluate a custom-attribute reflection query (`mode`: 0 `Option<A>`, 1 `Slice<A>`, 2 `AnnotatedItem<A>`,
    /// 3 `AnnotatedFn<A, F>`) into static emission data.
    pub(package) fn eval_custom_attr_export(
        self: &mut Self,
        m: ModuleId,
        rty: TypeId,
        target: DefId,
        am: ModuleId,
        at: TypeId,
        mode: u8,
    ) StaticRes {
        let bad = StaticRes { ok: false, root: 0 };
        if self.ev_depth != 0 || self.in_run != 0 || self.nframes != 0 {
            return bad;
        }
        self.eval_reset(m);
        self.ev_depth += 1;
        let v = self.custom_attr_val(m, rty, target, am, at, mode);
        self.ev_depth -= 1;
        if self.failed || v.kind != IV_OBJ {
            self.failed = false;
            return bad;
        }
        let r = self.capture(v, false);
        self.failed = false;
        return r;
    }

    fn collect_annotated_entries(self: &Self, am: ModuleId, at: TypeId, fns_only: bool) Vector<AnnEntry> {
        let mut out = Vector::<AnnEntry>::new();
        let nm = self.p().modules.len();
        for mi in 0..nm {
            if !self.p().modules[mi].has_ast {
                continue;
            }
            let dm = mi as ModuleId;
            let da = self.p().module_ast_const(dm);
            for ci in 0..da.custom_attrs.len() {
                let ca = *da.custom_attrs.at(ci);
                if da.container_of(ca.owner) != NODE_NONE || self.p().is_gen_synth(dm, ca.owner) {
                    continue;
                }
                let ok = da.at_const(ca.owner).kind;
                let mut ik: i64 = -1;
                if ok == NodeKind::NODE_STRUCT {
                    ik = pick(da.ext_agg(ca.owner).is_union, 2i64, 0i64);
                } else if ok == NodeKind::NODE_ENUM {
                    ik = 1;
                } else if ok == NodeKind::NODE_INTERFACE {
                    ik = 3;
                } else if ok == NodeKind::NODE_FUNCTION {
                    ik = 4;
                } else if ok == NodeKind::NODE_CONST {
                    ik = pick(ca.owner_kind == ATTR_OK_STATIC, 6i64, 5i64);
                } else {
                    continue;
                }
                if fns_only {
                    if ik != 4 {
                        continue;
                    }
                    let fd = da.ext(ca.owner).function;
                    if fd.generics.len != 0 || fd.body == NODE_NONE && !fd.is_extern() {
                        continue;
                    }
                }
                let ety = da.type_of(ca.expr);
                if ety == TYPE_NONE || !rnd::same_concrete_type(self.p(), dm, ety, am, at) {
                    continue;
                }
                out.push(
                    AnnEntry {
                        module: dm,
                        owner: ca.owner,
                        expr: ca.expr,
                        owner_ty: ca.owner_ty,
                        span_start: da.at_const(ca.owner).span.start,
                        ca_idx: ci as u32,
                        item_kind: ik,
                    },
                );
            }
        }
        sort_ann_entries(self.p(), &mut out);
        return out;
    }

    // Evaluate a compile-time custom-attribute reflection query (`mode`: 0 = single `attr`, 1 = `attrs` slice,
    // 2 = package-wide `annotated<A>()`, 3 = package-wide `annotated_fns<A>()`) into a materialized CTFE `IObj`.
    pub(module) fn custom_attr_val(
        self: &mut Self,
        m: ModuleId,
        rty: TypeId,
        target: DefId,
        am: ModuleId,
        at: TypeId,
        mode: u8,
    ) IVal {
        // Phase 1: handle package-wide `annotated<A>()` / `annotated_fns<A>()` scans across all modules.
        if mode == 2 || mode == 3 {
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            if !self.rty(m, rty, &mut rm, &mut rt) {
                return none();
            }
            let rma = self.p().module_ast_const(rm);
            let ry = *rma.type_at(rt);
            if ry.kind != TypeKind::TYPE_INSTANCE {
                return none();
            }
            let rit = *rma.instance(ry.as_data.inst);
            if rit.n < 1 {
                return none();
            }
            let elem_ty = rit.args[0];
            let ey = *rma.type_at(elem_ty);
            if ey.kind != TypeKind::TYPE_INSTANCE {
                return none();
            }
            let eit = *rma.instance(ey.as_data.inst);
            let dm_decl = eit.module;
            let dn_decl = eit.decl;
            let decl_a = self.p().module_ast_const(dm_decl);
            let mut str_ty = TYPE_NONE;
            let mut kind_ty = TYPE_NONE;
            let mut opt_ti_ty = TYPE_NONE;
            let dms = decl_a.ext(dn_decl).aggregate.members;
            for i in 0..dms.len {
                let fid = decl_a.list(dms)[i as usize];
                if decl_a.at_const(fid).kind != NodeKind::NODE_FIELD {
                    continue;
                }
                let fnm = decl_a.at_const(decl_a.at_const(fid).as_data.field.name).as_data.name.text;
                let fty = self.tof(dm_decl, decl_a, decl_a.at_const(fid).as_data.field.ty);
                if self.span_is(dm_decl, fnm, "module") {
                    str_ty = fty;
                } else if self.span_is(dm_decl, fnm, "kind") {
                    kind_ty = fty;
                } else if self.span_is(dm_decl, fnm, "type_info") {
                    opt_ti_ty = fty;
                }
            }
            if str_ty == TYPE_NONE {
                return none();
            }
            let ys = *decl_a.type_at(str_ty);
            if ys.kind != TypeKind::TYPE_STRUCT {
                return none();
            }
            let strm = ys.module;
            let strn = ys.as_data.decl;
            let i_attr = self.ti_findf(dm_decl, dn_decl, "attr");
            let i_mod = self.ti_findf(dm_decl, dn_decl, "module");
            let i_name = self.ti_findf(dm_decl, dn_decl, "name");
            if i_attr < 0 || i_mod < 0 || i_name < 0 {
                return none();
            }
            let mut i_kind: i32 = -1;
            let mut i_ti: i32 = -1;
            let mut i_func: i32 = -1;
            let mut opt_m: ModuleId = 0;
            let mut opt_n = NODE_NONE;
            let mut ti_ty = TYPE_NONE;
            let mut tim: ModuleId = 0;
            let mut tin = NODE_NONE;
            let mut fm_arg: ModuleId = 0;
            let mut ft_arg = TYPE_NONE;
            if mode == 2 {
                i_kind = self.ti_findf(dm_decl, dn_decl, "kind");
                i_ti = self.ti_findf(dm_decl, dn_decl, "type_info");
                if i_kind < 0 || i_ti < 0 || kind_ty == TYPE_NONE || opt_ti_ty == TYPE_NONE {
                    return none();
                }
                let yo = *decl_a.type_at(opt_ti_ty);
                if yo.kind != TypeKind::TYPE_INSTANCE {
                    return none();
                }
                let oit = *decl_a.instance(yo.as_data.inst);
                opt_m = oit.module;
                opt_n = oit.decl;
                ti_ty = oit.args[0];
                let yti = *decl_a.type_at(ti_ty);
                if yti.kind != TypeKind::TYPE_STRUCT {
                    return none();
                }
                tim = yti.module;
                tin = yti.as_data.decl;
            } else {
                i_func = self.ti_findf(dm_decl, dn_decl, "func");
                if i_func < 0 || eit.n < 2 {
                    return none();
                }
                if !self.rty(rm, eit.args[1], &mut fm_arg, &mut ft_arg) {
                    return none();
                }
            }
            let entries = self.collect_annotated_entries(am, at, mode == 3);
            let mut vals = Vector::<IVal>::new();
            let nf = self.field_count(dm_decl, dn_decl);
            for ei in 0..entries.len() {
                let e = *entries.at(ei);
                let aval = self.run_root(e.module, e.expr);
                if self.failed || aval.kind == IV_NONE {
                    return none();
                }
                let mod_v = self.ti_str(strm, strn, dm_decl, str_ty, &self.p().modules[e.module as usize].path);
                if mod_v.kind != IV_OBJ {
                    return none();
                }
                let inm = ann_item_name(self.p(), e.module, e.owner);
                let nm_v = self.ti_str(strm, strn, dm_decl, str_ty, inm);
                if nm_v.kind != IV_OBJ {
                    return none();
                }
                let o = self.obj_decl(nf, dm_decl, dn_decl);
                if o == 0 {
                    return none();
                }
                if mode == 2 {
                    self.obj_mut(o).nargs = 1;
                    self.obj_mut(o).am[0] = am;
                    self.obj_mut(o).at[0] = at;
                    let mut ti_opt = none();
                    if e.owner_ty != TYPE_NONE {
                        let tiv = self.type_info_decl(dm_decl, tim, tin, ti_ty, e.module, e.owner_ty);
                        if tiv.kind != IV_OBJ {
                            return none();
                        }
                        let oo = self.obj_decl(2, opt_m, opt_n);
                        if oo == 0 {
                            return none();
                        }
                        self.obj_mut(oo).is_enum = 1;
                        self.obj_mut(oo).nargs = 1;
                        self.obj_mut(oo).am[0] = dm_decl;
                        self.obj_mut(oo).at[0] = ti_ty;
                        self.obj_mut(oo).slots.set(0, iv_int(0, TYPE_NONE, 0));
                        self.obj_mut(oo).slots.set(1, tiv);
                        ti_opt = IVal { kind: IV_OBJ, tm: dm_decl, ty: opt_ti_ty, i: oo, f: 0.0 };
                    } else {
                        let oo = self.obj_decl(1, opt_m, opt_n);
                        if oo == 0 {
                            return none();
                        }
                        self.obj_mut(oo).is_enum = 1;
                        self.obj_mut(oo).nargs = 1;
                        self.obj_mut(oo).am[0] = dm_decl;
                        self.obj_mut(oo).at[0] = ti_ty;
                        self.obj_mut(oo).slots.set(0, iv_int(0, TYPE_NONE, 1));
                        ti_opt = IVal { kind: IV_OBJ, tm: dm_decl, ty: opt_ti_ty, i: oo, f: 0.0 };
                    }
                    self.obj_mut(o).slots.set(i_attr as usize, aval);
                    self.obj_mut(o).slots.set(i_mod as usize, mod_v);
                    self.obj_mut(o).slots.set(i_name as usize, nm_v);
                    self.obj_mut(o).slots.set(i_kind as usize, iv_int(dm_decl, kind_ty, e.item_kind));
                    self.obj_mut(o).slots.set(i_ti as usize, ti_opt);
                } else {
                    self.obj_mut(o).nargs = 2;
                    self.obj_mut(o).am[0] = am;
                    self.obj_mut(o).at[0] = at;
                    self.obj_mut(o).am[1] = fm_arg;
                    self.obj_mut(o).at[1] = ft_arg;
                    let fv = IVal {
                        kind: IV_FN,
                        tm: e.module,
                        ty: TYPE_NONE,
                        i: e.module as i64 << 32 | e.owner as i64,
                        f: 0.0,
                    };
                    self.obj_mut(o).slots.set(i_attr as usize, aval);
                    self.obj_mut(o).slots.set(i_mod as usize, mod_v);
                    self.obj_mut(o).slots.set(i_name as usize, nm_v);
                    self.obj_mut(o).slots.set(i_func as usize, fv);
                }
                vals.push(IVal { kind: IV_OBJ, tm: rm, ty: elem_ty, i: o, f: 0.0 });
            }
            let elay = self.lsvc.layout(rm, elem_ty);
            if !elay.ok {
                return none();
            }
            let n = vals.len() as u32;
            let blk = self.ti_block(rm, elem_ty, elay.size, &vals);
            if blk == 0 && n != 0 {
                return none();
            }
            return self.slice_view(m, rty, blk, 0, n);
        }
        // Phase 2: collect matching `@custom_attr` expressions on `target` and evaluate them into a single value or slice.
        let is_slice = mode != 0;
        let mut exprs = Vector::<NodeId>::new();
        if target.node != NODE_NONE && target.module as usize < self.p().modules.len() && self.p().modules[target.module as usize].has_ast {
            let da = self.p().module_ast_const(target.module);
            for i in 0..da.custom_attrs.len() {
                let ca = *da.custom_attrs.at(i);
                if ca.owner != target.node {
                    continue;
                }
                let ety = da.type_of(ca.expr);
                if ety != TYPE_NONE && rnd::same_concrete_type(self.p(), target.module, ety, am, at) {
                    exprs.push(ca.expr);
                    if !is_slice {
                        break;
                    }
                }
            }
        }
        if !is_slice {
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            if !self.rty(m, rty, &mut rm, &mut rt) {
                return none();
            }
            let y = *self.p().module_ast_const(rm).type_at(rt);
            if y.kind != TypeKind::TYPE_INSTANCE {
                return none();
            }
            let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
            let om = it.module;
            let on = it.decl;
            if exprs.len() == 0 {
                let o = self.obj_decl(1, om, on);
                if o == 0 {
                    return none();
                }
                self.obj_mut(o).is_enum = 1;
                self.obj_mut(o).nargs = 1;
                self.obj_mut(o).am[0] = am;
                self.obj_mut(o).at[0] = at;
                self.obj_mut(o).slots.set(0, iv_int(0, TYPE_NONE, 1));
                return IVal { kind: IV_OBJ, tm: m, ty: rty, i: o, f: 0.0 };
            }
            let val = self.run_root(target.module, exprs[0]);
            if self.failed || val.kind == IV_NONE {
                return none();
            }
            let o = self.obj_decl(2, om, on);
            if o == 0 {
                return none();
            }
            self.obj_mut(o).is_enum = 1;
            self.obj_mut(o).nargs = 1;
            self.obj_mut(o).am[0] = am;
            self.obj_mut(o).at[0] = at;
            self.obj_mut(o).slots.set(0, iv_int(0, TYPE_NONE, 0));
            self.obj_mut(o).slots.set(1, val);
            return IVal { kind: IV_OBJ, tm: m, ty: rty, i: o, f: 0.0 };
        }
        let mut vals = Vector::<IVal>::new();
        for i in 0..exprs.len() {
            let val = self.run_root(target.module, exprs[i]);
            if self.failed || val.kind == IV_NONE {
                return none();
            }
            vals.push(val);
        }
        let alay = self.lsvc.layout(am, at);
        if !alay.ok {
            return none();
        }
        let n = vals.len() as u32;
        let blk = self.ti_block(am, at, alay.size, &vals);
        if blk == 0 && n != 0 {
            return none();
        }
        return self.slice_view(m, rty, blk, 0, n);
    }

    pub(package) fn eval_static(self: &mut Self, m: ModuleId, id: NodeId) StaticRes {
        self.eng_enter();
        let r = self.eval_static_g(m, id);
        self.eng_leave();
        return r;
    }

    fn eval_static_g(self: &mut Self, m: ModuleId, id: NodeId) StaticRes {
        let bad = StaticRes { ok: false, root: 0 };
        if id == NODE_NONE || self.ev_depth != 0 || self.in_run != 0 {
            return bad;
        }
        let key = m as u64 << 32 | id as u64;
        self.note_deps(key);
        switch self.sref.get(&key) {
            Some(v) => {
                if *v < 0 {
                    return bad;
                }
                return StaticRes { ok: true, root: (*v - 1) as u32 };
            },
            None => {},
        }
        switch self.ememo.get(&key) {
            Some(v) => {
                if v.kind != EV_AGG_OK {
                    return bad;
                }
            },
            None => {},
        }
        self.eval_reset(m);
        self.ememo.insert(key, IVal { kind: EV_EVALUATING, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 });
        self.ev_depth += 1;
        let mk = self.rd_enter(key, self.init_of(key) != u64::MAX);
        let mut v = self.run_root(m, id);
        self.rd_leave(key, mk);
        self.val_note(self.init_of(key), v, !self.failed && v.kind != IV_NONE);
        self.ev_depth -= 1;
        if !self.failed && v.kind != IV_NONE {
            if self.keep_view == null {
                self.whole.insert(key);
            }
            self.cache_fold(m, id, key, v);
        }
        let scalar = v.kind == IV_INT || v.kind == IV_BOOL || v.kind == IV_FLOAT;
        if scalar {
            self.ememo.insert(key, v);
        } else if !self.failed && v.kind != IV_NONE {
            self.ememo.insert(key, IVal { kind: EV_AGG_OK, tm: 0, ty: TYPE_NONE, i: 0, f: 0.0 });
        } else {
            let _ = self.ememo.remove(&key);
        }
        if v.kind == IV_STR {
            let sv2 = self.str_materialize(v.tm, v);
            if !self.failed && sv2.kind == IV_OBJ {
                v = sv2;
            } else {
                self.failed = false;
            }
        } else if v.kind == IV_PTR && pv_obj(v) != 0 && !self.failed || self.c_zero(v) {
            v = self.cell_of(v, v.tm, v.ty);
        }
        if v.kind != IV_OBJ {
            if self.record_folds && self.record_pause == 0 && v.kind == IV_NONE && (it_trap_is_ub(self.trap_kind) || self.trap_in_constfn) {
                self.record_fold_err(m, id);
            }
            if self.trap.len() != 0 {
                self.sref.insert(key, 0 - 1);
            }
            self.failed = false;
            return bad;
        }
        let r = self.capture(v, false);
        self.failed = false;
        if !r.ok {
            self.sref.insert(key, 0 - 1);
            return bad;
        }
        self.sref.insert(key, r.root as i64 + 1);
        return r;
    }

    fn ti_str(self: &mut Self, sm: ModuleId, sn: NodeId, stym: ModuleId, sty: TypeId, bytes: str) IVal {
        return self.make_str_val(sm, sn, stym, sty, bytes.ptr(), bytes.len() as u32, false, false);
    }

    fn ti_block(self: &mut Self, tim: ModuleId, ety: TypeId, esz: u64, objs: &Vector<IVal>) u32 {
        let n = objs.len() as u32;
        if n == 0 {
            return 0;
        }
        let blk = self.obj_new(n);
        if blk == 0 {
            return 0;
        }
        let bo = self.obj_mut(blk);
        bo.heap = 1;
        bo.bytes = n as u64 * esz;
        bo.em = tim;
        bo.et = ety;
        bo.esz = esz;
        for k in 0..n {
            bo.slots.set(k as usize, *objs.at(k as usize));
        }
        return blk;
    }

    const fn ti_env_ty(
        self: &Self,
        m0: ModuleId,
        t0: TypeId,
        env: *const lay::LayoutEnv,
        om: &mut ModuleId,
        ot: &mut TypeId,
    ) bool {
        let mut m = m0;
        let mut t = t0;
        for _ in 0..8 {
            if t == TYPE_NONE {
                return false;
            }
            let y = self.p().module_ast_const(m).type_at(t);
            if y.kind != TypeKind::TYPE_GENERIC {
                *om = m;
                *ot = t;
                return true;
            }
            let ymod = y.module;
            let ydecl = y.as_data.decl;
            let mut e = env;
            let mut found = false;
            while e != null && !found {
                let er = unsafe &*e;
                for i in 0..er.n {
                    if er.pmod == ymod && er.params[i as usize] == ydecl {
                        m = er.argm;
                        t = er.args[i as usize];
                        found = true;
                        break;
                    }
                }
                e = er.parent;
            }
            if !found {
                return false;
            }
        }
        return false;
    }

    fn ti_member(self: &mut Self, cx: &TiCx, ety: TypeId, name: str, off: u64, size: u64, tag: i64, aux: u64) IVal {
        let ye = *self.p().module_ast_const(cx.tim).type_at(ety);
        if ye.kind != TypeKind::TYPE_STRUCT {
            return none();
        }
        let em = ye.module;
        let en = ye.as_data.decl;
        let nmv = self.ti_str(cx.strm, cx.strn, cx.tim, cx.sty, name);
        if nmv.kind != IV_OBJ {
            return none();
        }
        let o = self.obj_decl(self.field_count(em, en), em, en);
        if o == 0 {
            return none();
        }
        let i_name = self.ti_findf(em, en, "name");
        if i_name < 0 {
            return none();
        }
        self.obj_mut(o).slots.set(i_name as usize, nmv);
        let i_tag = self.ti_findf(em, en, "tag");
        if i_tag >= 0 {
            let i_pl = self.ti_findf(em, en, "payload");
            if i_pl < 0 {
                return none();
            }
            self.obj_mut(o).slots.set(i_tag as usize, iv_int(0, Ast::builtin(BuiltinType::BT_I32), tag));
            self.obj_mut(o).slots.set(i_pl as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), aux as i64));
        } else {
            let i_off = self.ti_findf(em, en, "offset");
            let i_size = self.ti_findf(em, en, "size");
            let i_kind = self.ti_findf(em, en, "kind");
            if i_off < 0 || i_size < 0 || i_kind < 0 {
                return none();
            }
            self.obj_mut(o).slots.set(i_off as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), off as i64));
            self.obj_mut(o).slots.set(i_size as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), size as i64));
            self.obj_mut(o).slots.set(i_kind as usize, iv_int(cx.tim, cx.kty, aux as i64));
        }
        return IVal { kind: IV_OBJ, tm: cx.tim, ty: ety, i: o, f: 0.0 };
    }

    fn ti_method(self: &mut Self, cx: &TiCx, mm: ModuleId, mid: NodeId, hty: TypeId) IVal {
        let yh = *self.p().module_ast_const(cx.tim).type_at(hty);
        if yh.kind != TypeKind::TYPE_STRUCT {
            return none();
        }
        let em = yh.module;
        let en = yh.as_data.decl;
        let fa2 = self.p().module_ast_const(mm);
        let fd = fa2.ext(mid).function;
        let sp = fa2.at_const(fd.name).as_data.name.text;
        let src2 = self.src_of(mm);
        let nmv = self.ti_str(cx.strm, cx.strn, cx.tim, cx.sty, src2.slice(sp.start as usize, sp.end as usize));
        if nmv.kind != IV_OBJ {
            return none();
        }
        let mut ar = fd.params.len as i64;
        if fd.params.len > 0 {
            let p0 = fa2.at_const(fa2.list(fd.params)[0]).as_data.parameter.name;
            if self.span_is(mm, fa2.at_const(p0).as_data.name.text, "self") {
                ar -= 1;
            }
        }
        let mut rtag: i64 = 0;
        if fd.returns.len == 1 {
            let r0 = self.tof(mm, fa2, fa2.list(fd.returns)[0]);
            if r0 != TYPE_NONE {
                let t2 = self.ti_tag(mm, r0, cx.strm, cx.strn, cx.slm, cx.sln);
                if t2 > 0 {
                    rtag = t2;
                }
            }
        }
        let o = self.obj_decl(self.field_count(em, en), em, en);
        if o == 0 {
            return none();
        }
        let i_name = self.ti_findf(em, en, "name");
        let i_ar = self.ti_findf(em, en, "arity");
        let i_pub = self.ti_findf(em, en, "is_pub");
        let i_ret = self.ti_findf(em, en, "ret");
        if i_name < 0 || i_ar < 0 || i_pub < 0 || i_ret < 0 {
            return none();
        }
        self.obj_mut(o).slots.set(i_name as usize, nmv);
        self.obj_mut(o).slots.set(i_ar as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), ar));
        self.obj_mut(o).slots.set(i_pub as usize, iv_bool(0, Ast::builtin(BuiltinType::BT_BOOL), fd.vis == VIS_PUB));
        self.obj_mut(o).slots.set(i_ret as usize, iv_int(cx.tim, cx.kty, rtag));
        return IVal { kind: IV_OBJ, tm: cx.tim, ty: hty, i: o, f: 0.0 };
    }

    fn ti_meta_slice(self: &mut Self, cx: &TiCx, dm: ModuleId, own: NodeId) IVal {
        let ym = *self.p().module_ast_const(cx.tim).type_at(cx.mety);
        let mem = ym.module;
        let men = ym.as_data.decl;
        let i_name = self.ti_findf(mem, men, "name");
        let i_kind = self.ti_findf(mem, men, "kind");
        let i_b = self.ti_findf(mem, men, "b");
        let i_i = self.ti_findf(mem, men, "i");
        let i_s = self.ti_findf(mem, men, "s");
        if i_name < 0 || i_kind < 0 || i_b < 0 || i_i < 0 || i_s < 0 {
            return none();
        }
        let mut objs = Vector::<IVal>::new();
        let src = self.src_of(dm);
        let da = self.p().module_ast_const(dm);
        let nmetas = if own != NODE_NONE {
            da.metas.len()
        } else {
            0 as usize
        };
        for i in 0..nmetas {
            let ma = *da.metas.at(i);
            if ma.owner != own {
                continue;
            }
            let o = self.obj_decl(self.field_count(mem, men), mem, men);
            if o == 0 {
                return none();
            }
            let nmv = self.ti_str(
                cx.strm,
                cx.strn,
                cx.tim,
                cx.sty,
                src.slice(ma.key.start as usize, ma.key.end as usize),
            );
            let sbytes = if ma.vkind == 2 {
                src.slice(ma.vspan.start as usize, ma.vspan.end as usize)
            } else {
                ""
            };
            let sv = self.ti_str(cx.strm, cx.strn, cx.tim, cx.sty, sbytes);
            if nmv.kind != IV_OBJ || sv.kind != IV_OBJ {
                return none();
            }
            self.obj_mut(o).slots.set(i_name as usize, nmv);
            self.obj_mut(o).slots.set(i_kind as usize, iv_int(cx.tim, cx.mkty, ma.vkind));
            let mut bv: i64 = 0;
            if ma.vkind == 0 {
                bv = ma.ival;
            }
            let mut iv2: i64 = 0;
            if ma.vkind == 1 {
                iv2 = ma.ival;
            }
            self.obj_mut(o).slots.set(i_b as usize, iv_bool(0, Ast::builtin(BuiltinType::BT_BOOL), bv != 0));
            self.obj_mut(o).slots.set(i_i as usize, iv_int(0, Ast::builtin(BuiltinType::BT_I64), iv2));
            self.obj_mut(o).slots.set(i_s as usize, sv);
            objs.push(IVal { kind: IV_OBJ, tm: cx.tim, ty: cx.mety, i: o, f: 0.0 });
        }
        let n2 = objs.len() as u32;
        let blk = self.ti_block(cx.tim, cx.mety, cx.mesz, &objs);
        if blk == 0 && n2 != 0 {
            return none();
        }
        return self.slice_view(cx.tim, cx.mty, blk, 0, n2);
    }

    fn ti_attach_meta(self: &mut Self, cx: &TiCx, member: IVal, dm: ModuleId, own: NodeId) bool {
        let ms = self.ti_meta_slice(cx, dm, own);
        if ms.kind != IV_OBJ {
            return false;
        }
        let o = member.i as u32;
        let op = self.obj_ptr(o);
        if op == null {
            return false;
        }
        let i_m = self.ti_findf(unsafe (*op).dm, unsafe (*op).dn, "meta");
        if i_m < 0 {
            return false;
        }
        self.obj_mut(o).slots.set(i_m as usize, ms);
        return true;
    }

    fn ti_attr_slice(self: &mut Self, cx: &TiCx, dm: ModuleId, own: NodeId) IVal {
        let ya = *self.p().module_ast_const(cx.tim).type_at(cx.aety);
        let aem = ya.module;
        let aen = ya.as_data.decl;
        let i_tid = self.ti_findf(aem, aen, "type_id");
        let i_tnm = self.ti_findf(aem, aen, "type_name");
        let i_dat = self.ti_findf(aem, aen, "data");
        if i_tid < 0 || i_tnm < 0 || i_dat < 0 {
            return none();
        }
        let mut exprs = Vector::<NodeId>::new();
        let mut etys = Vector::<TypeId>::new();
        if own != NODE_NONE && dm as usize < self.p().modules.len() && self.p().modules[dm as usize].has_ast {
            let da = self.p().module_ast_const(dm);
            for i in 0..da.custom_attrs.len() {
                let ca = *da.custom_attrs.at(i);
                if ca.owner != own {
                    continue;
                }
                let ety = da.type_of(ca.expr);
                if ety == TYPE_NONE || ety == TYPE_ERROR {
                    continue;
                }
                exprs.push(ca.expr);
                etys.push(ety);
            }
        }
        let mut objs = Vector::<IVal>::new();
        for i in 0..exprs.len() {
            let ety = etys[i];
            let aval = self.run_root(dm, exprs[i]);
            if self.failed || aval.kind == IV_NONE {
                return none();
            }
            let alay = self.lsvc.layout(dm, ety);
            if !alay.ok {
                return none();
            }
            let mut dat_ptr = iv_ptr(0, TYPE_NONE, 0, 0);
            if alay.size > 0 {
                let mut single = Vector::<IVal>::new();
                single.push(aval);
                let ablk = self.ti_block(dm, ety, alay.size, &single);
                if ablk == 0 {
                    return none();
                }
                dat_ptr = iv_ptr(0, TYPE_NONE, ablk, 0);
            }
            let tid = rnd::canon_type_id(self.p(), dm, ety);
            let mut qn = String::new();
            rnd::render_qualified_name(self.p(), self.p().module_ast_const(dm), ety, &mut qn);
            let tnv = self.ti_str(cx.strm, cx.strn, cx.tim, cx.sty, &qn);
            if tnv.kind != IV_OBJ {
                return none();
            }
            let o = self.obj_decl(self.field_count(aem, aen), aem, aen);
            if o == 0 {
                return none();
            }
            self.obj_mut(o).slots.set(i_tid as usize, iv_int(0, Ast::builtin(BuiltinType::BT_U64), tid as i64));
            self.obj_mut(o).slots.set(i_tnm as usize, tnv);
            self.obj_mut(o).slots.set(i_dat as usize, dat_ptr);
            objs.push(IVal { kind: IV_OBJ, tm: cx.tim, ty: cx.aety, i: o, f: 0.0 });
        }
        let n2 = objs.len() as u32;
        let blk = self.ti_block(cx.tim, cx.aety, cx.aesz, &objs);
        if blk == 0 && n2 != 0 {
            return none();
        }
        return self.slice_view(cx.tim, cx.aty, blk, 0, n2);
    }

    fn ti_attach_attrs(self: &mut Self, cx: &TiCx, member: IVal, dm: ModuleId, own: NodeId) bool {
        let o = member.i as u32;
        let op = self.obj_ptr(o);
        if op == null {
            return false;
        }
        let i_a = self.ti_findf(unsafe (*op).dm, unsafe (*op).dn, "attrs");
        if i_a < 0 {
            return true;
        }
        let sl = self.ti_attr_slice(cx, dm, own);
        if sl.kind != IV_OBJ {
            return false;
        }
        self.obj_mut(o).slots.set(i_a as usize, sl);
        return true;
    }

    const fn nominal(self: &Self, m: ModuleId, t: TypeId) DefId {
        let a = self.p().module_ast_const(m);
        let y = *a.type_at(t);
        let mut it = TyInstance {};
        if a.targs_of(t, &mut it) {
            return DefId { module: it.module, node: it.decl };
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return DefId { module: y.module, node: y.as_data.decl };
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    // Synthesize the `TypeInfo` reflection `IObj` for concrete type `(tm, tt)` into `rty`.
    // Resolves `TypeInfo`/`FieldInfo`/`VariantInfo`/`MethodInfo`/`AttrInfo` field layouts, classifies the
    // type kind tag, builds member/variant/method/custom-attribute slices, and populates element/array metadata.
    pub(module) fn type_info_decl(
        self: &mut Self,
        m: ModuleId,
        tim: ModuleId,
        tin: NodeId,
        rty: TypeId,
        tm: ModuleId,
        tt: TypeId,
    ) IVal {
        // Phase 1: extract `TypeInfo` field types (`str`, `TypeKind`, `FieldInfo`, `VariantInfo`, `MethodInfo`, `AttrInfo`).
        let da = self.p().module_ast_const(tim);
        let mut sty = TYPE_NONE;
        let mut kty = TYPE_NONE;
        let mut flty = TYPE_NONE;
        let mut vrty = TYPE_NONE;
        let mut mty = TYPE_NONE;
        let mut mmty = TYPE_NONE;
        let mut aty = TYPE_NONE;
        let tims = da.ext(tin).aggregate.members;
        for i in 0..tims.len {
            let fid = da.list(tims)[i as usize];
            if da.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let fnm = da.at_const(da.at_const(fid).as_data.field.name).as_data.name.text;
            let fty = self.tof(tim, da, da.at_const(fid).as_data.field.ty);
            if self.span_is(tim, fnm, "name") {
                sty = fty;
            } else if self.span_is(tim, fnm, "kind") {
                kty = fty;
            } else if self.span_is(tim, fnm, "fields") {
                flty = fty;
            } else if self.span_is(tim, fnm, "variants") {
                vrty = fty;
            } else if self.span_is(tim, fnm, "meta") {
                mty = fty;
            } else if self.span_is(tim, fnm, "methods") {
                mmty = fty;
            } else if self.span_is(tim, fnm, "attrs") {
                aty = fty;
            }
        }
        if sty == TYPE_NONE || kty == TYPE_NONE || flty == TYPE_NONE || vrty == TYPE_NONE {
            return none();
        }
        let ys = *da.type_at(sty);
        if ys.kind != TypeKind::TYPE_STRUCT {
            return none();
        }
        let strm = ys.module;
        let strn = ys.as_data.decl;
        let yf = *da.type_at(flty);
        let yv = *da.type_at(vrty);
        if yf.kind != TypeKind::TYPE_INSTANCE || yv.kind != TypeKind::TYPE_INSTANCE {
            return none();
        }
        let fit = *da.instance(yf.as_data.inst);
        let vit = *da.instance(yv.as_data.inst);
        let slm = fit.module;
        let sln = fit.decl;
        let fity = fit.args[0];
        let vity = vit.args[0];
        let mut mety = TYPE_NONE;
        let mut mkty = TYPE_NONE;
        let mut mesz: u64 = 0;
        if mty != TYPE_NONE {
            let ym0 = *da.type_at(mty);
            if ym0.kind == TypeKind::TYPE_INSTANCE {
                let mit = *da.instance(ym0.as_data.inst);
                mety = mit.args[0];
                let ymm = *da.type_at(mety);
                if ymm.kind == TypeKind::TYPE_STRUCT {
                    let mem0 = ymm.module;
                    let men0 = ymm.as_data.decl;
                    let mma = self.p().module_ast_const(mem0);
                    let mms = mma.ext(men0).aggregate.members;
                    for q in 0..mms.len {
                        let mfid = mma.list(mms)[q as usize];
                        if mma.at_const(mfid).kind != NodeKind::NODE_FIELD {
                            continue;
                        }
                        if self.span_is(
                            mem0,
                            mma.at_const(mma.at_const(mfid).as_data.field.name).as_data.name.text,
                            "kind",
                        ) {
                            mkty = self.tof(mem0, mma, mma.at_const(mfid).as_data.field.ty);
                        }
                    }
                    let mlay = self.lsvc.layout_of(tim, mety, null, 0);
                    if mlay.ok {
                        mesz = mlay.size;
                    }
                }
            }
            if mety == TYPE_NONE || mkty == TYPE_NONE || mesz == 0 {
                mety = TYPE_NONE;
            }
        }
        let (aety, aesz) = self.ti_slice_elem(da, tim, aty);
        let cx = TiCx {
            tim: tim,
            strm: strm,
            strn: strn,
            slm: slm,
            sln: sln,
            sty: sty,
            kty: kty,
            mety: mety,
            mkty: mkty,
            mty: mty,
            mesz: mesz,
            aety: aety,
            aty: aty,
            aesz: aesz,
        };
        let (mhty, mhsz) = self.ti_slice_elem(da, tim, mmty);
        // Phase 2: classify `(tm, tt)` into `TypeKind` tag, compute size/align/name, and build struct/union fields (`tag` 12..14).
        let tag = self.ti_tag(tm, tt, strm, strn, slm, sln);
        if tag < 0 {
            return none();
        }
        let mut size: u64 = 0;
        let mut align: u64 = 1;
        if tag != 0 {
            let lay0 = self.lsvc.layout(tm, tt);
            if !lay0.ok {
                return none();
            }
            size = lay0.size;
            align = lay0.align;
        }
        let y = *self.p().module_ast_const(tm).type_at(tt);
        let yd = self.nominal(tm, tt);
        let mut nm = "";
        if y.kind == TypeKind::TYPE_BUILTIN {
            nm = bt_name(y.builtin());
        } else if yd.node != NODE_NONE {
            let na = self.p().module_ast_const(yd.module);
            let sp = na.at_const(na.ext_name(yd.node)).as_data.name.text;
            nm = self.src_of(yd.module).slice(sp.start as usize, sp.end as usize);
        }
        let mut nfields: u32 = 0;
        let mut fblock: u32 = 0;
        let mut nvars: u32 = 0;
        let mut vblock: u32 = 0;
        if tag == 12 || tag == 13 || tag == 14 {
            let dm2 = yd.module;
            let dn2 = yd.node;
            let mut envp: *const lay::LayoutEnv = null;
            let mut frame = lay::LayoutEnv { parent: null, pmod: 0, argm: tm, n: 0 };
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *self.p().module_ast_const(tm).instance(y.as_data.inst);
                frame = lay::inst_frame(self.p().module_ast_const(dm2), &it, tm, null);
                envp = &frame;
            }
            let fesz = self.lsvc.layout_of(tim, fity, null, 0);
            if !fesz.ok {
                return none();
            }
            let da2 = self.p().module_ast_const(dm2);
            let agg = da2.ext_agg(dn2);
            let is_tuple = agg.is_tuple;
            let fs = agg.members;
            let mut fobjs = Vector::<IVal>::new();
            let mut placed = Vector::<lay::MemberAt>::new();
            if !self.lsvc.decl_members(dm2, dn2, envp, &mut placed) {
                return none();
            }
            for i in 0..fs.len {
                let fid = da2.list(fs)[i as usize];
                if !is_tuple && da2.at_const(fid).kind != NodeKind::NODE_FIELD {
                    continue;
                }
                let ft = self.tof(dm2, da2, da2.member_type_node(fid, is_tuple));
                let fl = self.lsvc.layout_of(dm2, ft, envp, 1);
                if ft == TYPE_NONE || !fl.ok {
                    return none();
                }
                let mut off: u64 = 0;
                for k in 0..placed.len() {
                    if placed[k].pos == i {
                        off = placed[k].off;
                    }
                }
                let mut fname = "";
                let mut tbuf: [u8; 32] = [0; 32];
                if is_tuple {
                    fname = ti_tuple_name(&mut tbuf[0], fobjs.len() as u32);
                } else {
                    let sp = da2.at_const(da2.at_const(fid).as_data.field.name).as_data.name.text;
                    let src2 = self.src_of(dm2);
                    fname = src2.slice(sp.start as usize, sp.end as usize);
                }
                let mut frm: ModuleId = 0;
                let mut frt = TYPE_NONE;
                let mut ftag: i64 = 0;
                if self.ti_env_ty(dm2, ft, envp, &mut frm, &mut frt) {
                    ftag = self.ti_tag(frm, frt, strm, strn, slm, sln);
                    if ftag < 0 {
                        ftag = 0;
                    }
                }
                let fv = self.ti_member(&cx, fity, fname, off, fl.size, 0, ftag as u64);
                if !self.ti_push_entry(&cx, mety, fv, dm2, fid, &mut fobjs) {
                    return none();
                }
            }
            if !self.ti_finish_block(tim, fity, fesz.size, &fobjs, &mut nfields, &mut fblock) {
                return none();
            }
        }
        // Phase 3: build enum variants (`tag == 15`), method reflection table, element/array metadata, and final `TypeInfo` object.
        if tag == 15 {
            let dm2 = yd.module;
            let dn2 = yd.node;
            let vesz = self.lsvc.layout_of(tim, vity, null, 0);
            if !vesz.ok {
                return none();
            }
            let da2 = self.p().module_ast_const(dm2);
            let vs = da2.ext(dn2).aggregate.members;
            let mut vobjs = Vector::<IVal>::new();
            let mut vtag: i64 = 0 - 1;
            for i in 0..vs.len {
                let vid = da2.list(vs)[i as usize];
                if !self.discr(dm2, vid, vtag, &mut vtag) {
                    return none();
                }
                let sp = da2.at_const(da2.at_const(vid).as_data.variant.name).as_data.name.text;
                let src2 = self.src_of(dm2);
                let vv = self.ti_member(
                    &cx,
                    vity,
                    src2.slice(sp.start as usize, sp.end as usize),
                    0,
                    0,
                    vtag,
                    da2.at_const(vid).as_data.variant.payload.len,
                );
                if !self.ti_push_entry(&cx, mety, vv, dm2, vid, &mut vobjs) {
                    return none();
                }
            }
            if !self.ti_finish_block(tim, vity, vesz.size, &vobjs, &mut nvars, &mut vblock) {
                return none();
            }
        }
        let mut nmeths: u32 = 0;
        let mut hblock: u32 = 0;
        if mhty != TYPE_NONE {
            let dm3 = yd.module;
            let dn3 = yd.node;
            let bb2 = if y.kind == TypeKind::TYPE_BUILTIN {
                y.builtin()
            } else {
                BuiltinType::BT_COUNT
            };
            if dn3 != NODE_NONE || bb2 != BuiltinType::BT_COUNT {
                let mut hobjs = Vector::<IVal>::new();
                let nmods = self.p().modules.len();
                for q in 0..nmods {
                    let qm = q as ModuleId;
                    let qa = self.p().module_ast_const(qm);
                    if qa.nodes.len() == 0 {
                        continue;
                    }
                    let items = qa.at_const(qa.root).as_data.program.items;
                    for i3 in 0..items.len {
                        let iid = qa.list(items)[i3 as usize];
                        if qa.at_const(iid).kind == NodeKind::NODE_EXTEND && self.extend_matches_recv(
                            qm,
                            qa,
                            qa.ext(iid).extend_def.target_type,
                            dm3,
                            dn3,
                            bb2,
                        ) && !self.ti_collect_methods(&cx, qm, iid, mety, mhty, &mut hobjs) {
                            return none();
                        }
                    }
                }
                let mut own = bcf::Owner::new(self.pkg);
                let mut bl = Vector::<DefId>::new();
                self.rt_blanket_confs(&mut own, tm, tt, DefId { module: 0, node: NODE_NONE }, 0, &mut bl);
                for bi in 0..bl.len() {
                    if !self.ti_collect_methods(&cx, bl.at(bi).module, bl.at(bi).node, mety, mhty, &mut hobjs) {
                        return none();
                    }
                }
                if !self.ti_finish_block(tim, mhty, mhsz, &hobjs, &mut nmeths, &mut hblock) {
                    return none();
                }
            }
        }
        let mut etag: i64 = 0;
        let mut alen: u64 = 0;
        let mut ety2 = TYPE_NONE;
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            ety2 = y.as_data.elem;
        } else if y.arr_like() {
            ety2 = y.as_data.arr.elem;
            alen = self.arr_count(tm, &y, 0, NODE_NONE, 0, null, null).max(0) as u64;
        } else if tag == 10 && y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.p().module_ast_const(tm).instance(y.as_data.inst);
            if it.n > 0 {
                ety2 = it.args[0];
            }
        }
        if ety2 != TYPE_NONE {
            etag = self.ti_tag(tm, ety2, strm, strn, slm, sln);
            if etag < 0 {
                etag = 0;
            }
        }
        let fsl = self.slice_view(tim, flty, fblock, 0, nfields);
        let vsl = self.slice_view(tim, vrty, vblock, 0, nvars);
        let nmv = self.ti_str(strm, strn, tim, sty, nm);
        if fsl.kind != IV_OBJ || vsl.kind != IV_OBJ || nmv.kind != IV_OBJ {
            return none();
        }
        let to = self.obj_decl(self.field_count(tim, tin), tim, tin);
        if to == 0 {
            return none();
        }
        let i_name = self.ti_findf(tim, tin, "name");
        let i_kind = self.ti_findf(tim, tin, "kind");
        let i_size = self.ti_findf(tim, tin, "size");
        let i_align = self.ti_findf(tim, tin, "align");
        let i_elem = self.ti_findf(tim, tin, "elem");
        let i_len = self.ti_findf(tim, tin, "len");
        let i_fields = self.ti_findf(tim, tin, "fields");
        let i_vars = self.ti_findf(tim, tin, "variants");
        if i_name < 0 || i_kind < 0 || i_size < 0 || i_align < 0 || i_elem < 0 || i_len < 0 || i_fields < 0 || i_vars < 0 {
            return none();
        }
        self.obj_mut(to).slots.set(i_elem as usize, iv_int(tim, kty, etag));
        self.obj_mut(to).slots.set(i_len as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), alen as i64));
        self.obj_mut(to).slots.set(i_name as usize, nmv);
        let i_qual = self.ti_findf(tim, tin, "qualified_name");
        if i_qual >= 0 {
            let mut qn = String::new();
            rnd::render_qualified_name(self.p(), self.p().module_ast_const(tm), tt, &mut qn);
            let qv = self.ti_str(strm, strn, tim, sty, &qn);
            if qv.kind != IV_OBJ {
                return none();
            }
            self.obj_mut(to).slots.set(i_qual as usize, qv);
        }
        self.obj_mut(to).slots.set(i_kind as usize, iv_int(tim, kty, tag));
        self.obj_mut(to).slots.set(i_size as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), size as i64));
        self.obj_mut(to).slots.set(i_align as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), align as i64));
        self.obj_mut(to).slots.set(i_fields as usize, fsl);
        self.obj_mut(to).slots.set(i_vars as usize, vsl);
        if mety != TYPE_NONE {
            let tms = self.ti_meta_slice(&cx, yd.module, yd.node);
            let i_meta = self.ti_findf(tim, tin, "meta");
            if tms.kind != IV_OBJ || i_meta < 0 {
                return none();
            }
            self.obj_mut(to).slots.set(i_meta as usize, tms);
        }
        if mhty != TYPE_NONE {
            let hsl = self.slice_view(tim, mmty, hblock, 0, nmeths);
            let i_meth = self.ti_findf(tim, tin, "methods");
            if hsl.kind != IV_OBJ || i_meth < 0 {
                return none();
            }
            self.obj_mut(to).slots.set(i_meth as usize, hsl);
        }
        if aety != TYPE_NONE {
            let tas = self.ti_attr_slice(&cx, yd.module, yd.node);
            let i_attrs = self.ti_findf(tim, tin, "attrs");
            if tas.kind != IV_OBJ || i_attrs < 0 {
                return none();
            }
            self.obj_mut(to).slots.set(i_attrs as usize, tas);
        }
        return IVal { kind: IV_OBJ, tm: m, ty: rty, i: to, f: 0.0 };
    }

    fn ti_push_entry(self: &mut Self, cx: &TiCx, mety: TypeId, v: IVal, m: ModuleId, id: NodeId, out: &mut Vector<IVal>) bool {
        if v.kind != IV_OBJ || mety != TYPE_NONE && !self.ti_attach_meta(cx, v, m, id) {
            return false;
        }
        if cx.aety != TYPE_NONE && !self.ti_attach_attrs(cx, v, m, id) {
            return false;
        }
        out.push(v);
        return true;
    }

    fn ti_finish_block(
        self: &mut Self,
        tim: ModuleId,
        ety: TypeId,
        esz: u64,
        objs: &Vector<IVal>,
        n: &mut u32,
        blk: &mut u32,
    ) bool {
        *n = objs.len() as u32;
        *blk = self.ti_block(tim, ety, esz, objs);
        return *blk != 0 || *n == 0;
    }

    fn ti_collect_methods(
        self: &mut Self,
        cx: &TiCx,
        qm: ModuleId,
        ext: NodeId,
        mety: TypeId,
        mhty: TypeId,
        out: &mut Vector<IVal>,
    ) bool {
        let qa = self.p().module_ast_const(qm);
        let ms = qa.ext(ext).extend_def.items;
        for k in 0..ms.len {
            let mid = qa.list(ms)[k as usize];
            if qa.at_const(mid).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let hv = self.ti_method(cx, qm, mid, mhty);
            if !self.ti_push_entry(cx, mety, hv, qm, mid, out) {
                return false;
            }
        }
        return true;
    }
}

// Per-`IObj` capture tracking table used by `capture` to map live CTFE objects to `StaticObj` indices,
// record single-parent embedding (`embp`/`embs`), and deduplicate pointer aliases.
struct CapEntry {
    map: u32, // `StaticObj` index + 1 (`0` = unvisited)
    embp: u32, // embedding parent `IObj` id
    embs: u32, // embedding slot index in parent
    hintm: ModuleId,
    hintt: TypeId,
    alias: u32,
}

fn cap_grow(ents: &mut Vector<CapEntry>, n: usize) {
    while ents.len() <= n {
        ents.push(CapEntry { map: 0, embp: 0, embs: 0, hintm: 0, hintt: TYPE_NONE, alias: 0 });
    }
}

extend Interp {
    fn ti_slice_elem(self: &mut Self, da: &Ast, tim: ModuleId, sty: TypeId) (TypeId, u64) {
        if sty == TYPE_NONE {
            return TYPE_NONE, 0;
        }
        let y0 = *da.type_at(sty);
        if y0.kind != TypeKind::TYPE_INSTANCE {
            return TYPE_NONE, 0;
        }
        let ety = da.instance(y0.as_data.inst).args[0];
        if ety == TYPE_NONE || da.type_at(ety).kind != TypeKind::TYPE_STRUCT {
            return TYPE_NONE, 0;
        }
        let lay = self.lsvc.layout_of(tim, ety, null, 0);
        if !lay.ok || lay.size == 0 {
            return TYPE_NONE, 0;
        }
        return ety, lay.size;
    }
}

// Reflection record for one `@custom_attr`-annotated declaration collected by `annotated<A>()` / `annotated_fns<A>()`.
@derive(Copy)
struct AnnEntry {
    module: ModuleId,
    owner: NodeId,
    expr: NodeId,
    owner_ty: TypeId,
    span_start: u32,
    ca_idx: u32,
    item_kind: i64,
}

fn ann_item_name(p: &loader::Package, dm: ModuleId, owner: NodeId) str {
    let da = p.module_ast_const(dm);
    let n = da.at_const(owner);
    let nid = switch n.kind {
        NodeKind::NODE_STRUCT | NodeKind::NODE_ENUM | NodeKind::NODE_INTERFACE | NodeKind::NODE_FUNCTION => da.ext_name(
            owner,
        ),
        NodeKind::NODE_CONST => n.as_data.const_def.name,
        _ => NODE_NONE,
    };
    if nid == NODE_NONE {
        return "";
    }
    let sp = da.at_const(nid).as_data.name.text;
    return p.source_of(dm as usize).slice(sp.start as usize, sp.end as usize);
}

const fn ann_entry_lt(p: &loader::Package, a: &AnnEntry, b: &AnnEntry) bool {
    let pa = p.modules[a.module as usize].path.as_str();
    let pb = p.modules[b.module as usize].path.as_str();
    if pa != pb {
        return pa < pb;
    }
    if a.module != b.module {
        let fa = p.modules[a.module as usize].file.as_str();
        let fb = p.modules[b.module as usize].file.as_str();
        if fa != fb {
            return fa < fb;
        }
        return a.module < b.module;
    }
    if a.span_start != b.span_start {
        return a.span_start < b.span_start;
    }
    return a.ca_idx < b.ca_idx;
}

const fn sort_ann_entries(p: &loader::Package, v: &mut Vector<AnnEntry>) {
    let n = v.len();
    let mut gap = n / 2;
    while gap > 0 {
        for i in gap..n {
            let tmp = *v.at(i);
            let mut j = i;
            while j >= gap && ann_entry_lt(p, &tmp, v.at(j - gap)) {
                let prev = *v.at(j - gap);
                v.set(j, prev);
                j -= gap;
            }
            v.set(j, tmp);
        }
        gap /= 2;
    }
}
