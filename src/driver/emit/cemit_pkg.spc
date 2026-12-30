// Whole-package C/LIR emission orchestrator (`cemit_package`, `syntax_done`), static/const
// and LIR data rendering, macro/SIMD tables, and scoped C extern header checks.
import driver::emit::core as *;
import driver::emit::native as *;
import driver::emit::cemit_workers as *;
import driver::emit::cemit_asm as *;
import stdio;
import stdlib;
import std::platform::fs;
import driver::stats as bst;
import lexer::token as tok;
import ast::ast as *;
import ast::facts as facts;
import module::loader as loader;
import target::table as tgt;
import typechecker::typechecker as tc;
import typechecker::gen_struct as gs;
import ir::core as irc;
import ir::lower as irl;
import lir::ct as lct;
import ir::capture as cap;
import ir::inline as inl;
import ir::interp as iri;
import ir::layout as lay;
import ir::cpu_features as cf;
import emit::cemit as cbe;
import lir::lower as lw;
import lir::chash as ch;
import lir::hold as lhold;
import lir::ocache as oc;
import bindgen::ctarget as ct;
import emit::cflow as cfl;
import emit::probe as prb;
import emit::mangle as mbe;
import emit::simd_plan as sp;
import emit::tu as tbe;
import graph::instances as ig;
import utils::errors as diag;
import driver::tuc as tuc;
import driver::taskctl as tctl;
import driver::sched as sch;
import driver::ws_image as wsim;
import driver::util as *;
import driver::extc as *;
import driver::test as *;
import utils::diag_codes as dc;
import utils::par as par;
import build_system::ext as ext;

/// Emit the whole package into `o`: builds the instance graph, lowers/replays module seeds and
/// demanded generic instances, generates test wrappers when `testing`, and records `.tu_cache`
/// sections. `irkeep` (nullable) supplies borrowck's kept Core IR bodies.
pub(package) fn finalize_dyn_gen(p: &mut loader::Package, g: &ig::InstGraph) {
    p.dyn_gslots.clear();
    p.dyn_gdigest = 0;
    if g.dyn_gcalls.len() == 0 {
        return;
    }
    let mut slots = Vector::<loader::DynGenSlot>::with_capacity(g.dyn_gcalls.len());
    {
        let mut mg = mbe::Mangler::new(p);
        for i in 0..g.dyn_gcalls.len() {
            let gc = *g.dyn_gcalls.at(i);
            let mut stem = String::new();
            let dy = *p.module_ast_const(gc.method.module).type_at(gc.iface_ty);
            if !mg.dyn_stem(gc.method.module, &dy, &mut stem) {
                continue;
            }
            let mut sfx = String::new();
            let mut ok = true;
            let mut ts: [TypeId; 8] = [[0] = TYPE_NONE];
            for k in 0..gc.ntargs {
                if k > 0 {
                    sfx.push_str("__");
                }
                let mut t9 = gc.targs[k as usize].ty;
                if gc.targs[k as usize].has_val && t9 == TYPE_NONE {
                    // Safety: `module_ast_ptr` is valid for serial const-argument materialization.
                    t9 = unsafe (*p.module_ast_ptr(gc.method.module)).const_value(
                        gc.targs[k as usize].val,
                        gc.targs[k as usize].bt,
                    );
                }
                ts[k as usize] = t9;
                if t9 == TYPE_NONE || !mg.type_m(gc.method.module, t9, &mut sfx) {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            slots.push(
                loader::DynGenSlot {
                    iface_ty: gc.iface_ty,
                    iface_stem: stem,
                    method: gc.method,
                    targs: ts,
                    ntargs: gc.ntargs,
                    suffix: sfx,
                },
            );
        }
    }
    // Canonical deterministic sort: (iface_stem, method.module, method.node, suffix).
    let n = slots.len();
    for i in 1..n {
        let mut j = i;
        while j > 0 {
            let a = slots.at(j - 1);
            let b = slots.at(j);
            let gt = if a.iface_stem.as_str() != b.iface_stem.as_str() {
                a.iface_stem.as_str() > b.iface_stem.as_str()
            } else if a.method.module != b.method.module {
                a.method.module > b.method.module
            } else if a.method.node != b.method.node {
                a.method.node > b.method.node
            } else {
                a.suffix.as_str() > b.suffix.as_str()
            };
            if !gt {
                break;
            }
            slots.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut h: u64 = FNV_BASIS;
    for i in 0..n {
        if i > 0 {
            let prev = slots.at(i - 1);
            let cur = slots.at(i);
            if prev.iface_stem.as_str() == cur.iface_stem.as_str() && prev.method.module == cur.method.module && prev.method.node == cur.method.node && prev.suffix.as_str() == cur.suffix.as_str() {
                continue;
            }
        }
        let s = slots.at(i);
        h = fnv_cont(h, &s.iface_stem);
        h = (h ^ (s.method.module as u64 << 32 | s.method.node as u64)).wrapping_mul(0x100000001B3u64);
        h = fnv_cont(h, &s.suffix);
        p.dyn_gslots.push(
            loader::DynGenSlot {
                iface_ty: s.iface_ty,
                iface_stem: s.iface_stem.clone(),
                method: s.method,
                targs: s.targs,
                ntargs: s.ntargs,
                suffix: s.suffix.clone(),
            },
        );
    }
    if p.dyn_gslots.len() != 0 {
        p.dyn_gdigest = h;
    }
}

/// Build-driver metadata passed into `run_package_ws` so clean full builds save `.ws_image`.
pub(package) struct WsSaveCfg {
    pub(package) key: u64,
    pub(package) nonce: u64,
    pub(package) taken: i64,
    pub(package) std_dir: String,
    pub(package) std_id: u64,
    pub(package) bt_mt: i64,
    pub(package) bt_id: u64,
    pub(package) mod_co: Vector<wsim::WsCoInfo>,
    pub(package) mod_unique_lint: Vector<Vector<u64>>,
    pub(package) prove_blob: String,
    pub(package) prove_xmod: Set<u64>,
    pub(package) prove_base_k: Vector<u64>,
    pub(package) prove_std_ch: Map<u64, u64>,
    pub(package) prove_read_h: Map<u64, u64>,
}

pub(module) fn collect_mod_lint_refs(p: &loader::Package, m: usize, out: &mut Set<u64>) {
    if !p.modules[m].has_ast {
        return;
    }
    let nm = p.modules.len();
    let a = p.module_ast_const(m as ModuleId);
    let mrefs = a.method_refs_live();
    for i in 0..mrefs.len() {
        let r = *mrefs.at(i);
        let dm = r.callee.module as usize;
        if r.callee.node != NODE_NONE && !Ast::in_body(r.callee.node) && dm < nm && !p.modules[dm].prelude && !p.in_std(
            dm,
        ) {
            out.insert(r.callee.module as u64 << 32 | r.callee.node as u64);
        }
    }
    let an = a.nnodes();
    for k in 0..an {
        let d = a.resolution_def(a.nth_id(k));
        let dm = d.module as usize;
        if d.node != NODE_NONE && !Ast::in_body(d.node) && dm < nm && !p.modules[dm].prelude && !p.in_std(dm) {
            out.insert(d.module as u64 << 32 | d.node as u64);
        }
    }
}

pub(module) fn compute_unique_lint_refs(p: &loader::Package, out: &mut Vector<Vector<u64>>) {
    let n = p.modules.len();
    let mut per = Vector::<Vector<u64>>::with_capacity(n);
    let mut cnt = Map::<u64, u32>::new();
    for m in 0..n {
        let mut s = Set::<u64>::new();
        collect_mod_lint_refs(p, m, &mut s);
        let mut v = Vector::<u64>::with_capacity(s.len());
        for k in s.iter() {
            v.push(*k);
            let c = cnt.get(k).map(|x: &u32| *x).unwrap_or(0);
            cnt.insert(*k, c + 1);
        }
        v.sort();
        per.push(v);
    }
    out.truncate(0);
    out.reserve(n);
    for m in 0..n {
        let v = per.at(m);
        let mut u = Vector::<u64>::new();
        for j in 0..v.len() {
            let k = v[j];
            if cnt.get(&k).map(|x: &u32| *x).unwrap_or(0) == 1 {
                u.push(k);
            }
        }
        out.push(u);
    }
}

pub(module) fn collect_cem_ext(
    cem: &cbe::CEmit,
    d0: usize,
    f0: usize,
    s0: usize,
    g0: usize,
    y0: usize,
    t0: usize,
    c0: usize,
    out: &mut Vector<u64>,
) {
    for i in d0..cem.demand.len() {
        out.push(wsim::ext_key(wsim::EXT_DEMAND, fnv(&cem.demand.at(i).sym)));
    }
    for i in f0..cem.mg.fn_dem.len() {
        let d = *cem.mg.fn_dem.at(i);
        out.push(wsim::ext_key(wsim::EXT_FNDEM, d.module as u64 << 32 | d.node as u64));
    }
    for i in s0..cem.stat_items.len() {
        out.push(wsim::ext_key(wsim::EXT_STAT, fnv(&cem.stat_items.at(i).sym)));
    }
    for i in g0..cem.glue.len() {
        out.push(wsim::ext_key(wsim::EXT_GLUE, fnv(&cem.glue.at(i).sym)));
    }
    for i in y0..cem.mg.dyn_reqs.len() {
        let rq = *cem.mg.dyn_reqs.at(i);
        out.push(wsim::ext_key(wsim::EXT_DYN, skey_mix(rq.pm, rq.t)));
    }
    for i in t0..cem.ti_reqs.len() {
        out.push(wsim::ext_key(wsim::EXT_TI, fnv(&cem.ti_reqs.at(i).sym)));
    }
    for i in c0..cem.ca_reqs.len() {
        out.push(wsim::ext_key(wsim::EXT_CA, fnv(&cem.ca_reqs.at(i).sym)));
    }
}

pub(package) fn cemit_package(
    p: &mut loader::Package,
    testing: bool,
    tplan: &TestPlan,
    live: *const bool,
    target: i32,
    o: &mut CemitOut,
    irkeep: *mut irl::Keep,
) {
    cemit_package_ws(p, testing, tplan, live, target, o, irkeep, null);
}

pub(module) fn cemit_package_ws(
    p: &mut loader::Package,
    testing: bool,
    tplan: &TestPlan,
    live: *const bool,
    target: i32,
    o: &mut CemitOut,
    irkeep: *mut irl::Keep,
    ws_cfg: *const WsSaveCfg,
) {
    let verbose = stdlib::getenv("SC_CEMIT_STATS") != null;
    let mut tt0 = ticks_ms();
    let mut prd = prb::Probe::new(verbose, stdlib::getenv("SC_BUILD_MEM") != null);
    publish_checkpoint(p, irkeep);
    if p.cir != null {
        unsafe (*(p.cir as *mut iri::Interp)).keep_view_clear();
    }
    let ts9 = ticks_ms();
    p.ensure_sigs();
    let gm9 = prd.start();
    p.scope_extern_items();
    let mut inls = inl::InlineStore::new();
    let ti9 = ticks_ms();
    let mut caps = cap::CaptureStore::new();
    let own_caps = p.cap_store == null;
    if irkeep != null {
        inls.build(p, unsafe &*irkeep);
        if own_caps {
            caps.build(p, unsafe &*irkeep);
        }
    }
    p.inl_store = &inls;
    if own_caps {
        p.cap_store = &caps;
    }
    if verbose {
        eprint(
            "cemit-stage publish: {} ms, sigs: {} ms, inline-store build: {} ms\n",
            ts9 - tt0,
            ti9 - ts9,
            ticks_ms() - ti9,
        );
        let t9 = ticks_ms();
        eprint(
            "cemit-stage inline-store: {} ms, {} callees kept of {} vetted\n",
            t9 - tt0,
            inls.kept.len(),
            inls.keep_ix.len(),
        );
        tt0 = t9;
    }
    // Phase 1: build inline/capture stores and collect the generic instantiation graph from kept bodies.
    let mut g = ig::InstGraph::new(p, irkeep, live);
    g.collect();
    if irkeep != null {
        *unsafe &mut *irkeep = irl::Keep::new();
    }
    finalize_dyn_gen(p, &g);
    if g.faults.len() != 0 {
        report_len_faults(p, &g.faults);
        o.len_faults = true;
    }
    prd.stop(prb::P_GRAPH, gm9);
    if unsafe TS_ON {
        ts_add(TS_IG_BYTES, g.retained_bytes());
    }
    if verbose {
        let t9 = ticks_ms();
        let mut nagg: u64 = 0;
        let mut nfn: u64 = 0;
        for r in 0..g.recs.len() {
            if g.recs.at(r).kind == ig::IG_AGG {
                nagg += 1;
            } else if g.recs.at(r).kind == ig::IG_FN {
                nfn += 1;
            }
        }
        eprint(
            "cemit-stage collect: {} ms, {} records ({} aggregates, {} functions, {} methods), {} bodies walked in {} rounds{}\n",
            t9 - tt0,
            g.recs.len(),
            nagg,
            nfn,
            g.recs.len() as u64 - nagg - nfn,
            g.bodies,
            g.rounds,
            if g.overflow {
                ", budget exhausted"
            } else {
                ""
            },
        );
        tt0 = t9;
    }
    let ian = graph_inst_asserts(p, &mut g);
    if verbose {
        let t9 = ticks_ms();
        eprint("cemit-stage inst-asserts: {} ms, {} instances\n", t9 - tt0, ian);
        tt0 = t9;
    }
    let mut ctfe = Vector::<lw::CtfeRes>::new();
    if testing && stdlib::getenv("SC_LIR") != null && stdlib::getenv("SC_LIR_EVAL") != null {
        let mut ts = Vector::<u64>::new();
        let mut sp = Vector::<bool>::new();
        for i in 0..tplan.cases.len() {
            let tc = tplan.cases[i];
            if tc.wants == 0 {
                ts.push(tc.mod as u64 << 32 | tc.func as u64);
                sp.push(tc.should_panic);
            }
        }
        ctfe = lw::probe_tests(p, &ts, &sp);
    }
    let mut pred = Set::<u64>::new();
    let mut rf = Vector::<DefId>::new();
    {
        reach_roots(p, &g, live, testing, &mut rf);
        let st = if stdlib::env_is("SC_INLINE", "0") || p.native && p.lir_opt && inls.vec_bodies.len() == 0 {
            null
        } else {
            (&inls) as *const inl::InlineStore
        };
        g.reach(&rf, st);
        pred = replace(&mut g.reached, Set::<u64>::new());
    }
    let predp = (&pred) as *const Set<u64>;
    let tuc_root = if testing || p.opt_rep != null {
        String::new()
    } else {
        p.gen_root.clone()
    };
    let shp = tuc::shapes(p, &tuc_root);
    p.release_bodies();
    Global::trim();
    syntax_stats_report(p, "release");
    let mut em = tbe::TuEmit::new(p);
    em.mg.agg_on = true;
    em.mg.fn_pred = predp;
    let mut items = Vector::<tbe::AggItem>::new();
    for m in 0..p.modules.len() {
        if !module_emits(p, live, m) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let its = a.at_const(a.root).as_data.program.items;
        for i in 0..its.len {
            let nid = a.list(its)[i as usize];
            let n = a.at_const(nid);
            if (n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM) && a.ext(nid).aggregate.generics.len == 0 {
                items.push(tbe::AggItem { m: m as ModuleId, decl: nid, amod: m as ModuleId, aty: TYPE_NONE });
            }
        }
    }
    for r in 0..g.recs.len() {
        let rec = g.recs.at(r);
        if rec.kind == ig::IG_AGG && rec.aty != TYPE_NONE {
            items.push(tbe::AggItem { m: rec.def.module, decl: rec.def.node, amod: rec.amod, aty: rec.aty });
        }
    }
    for i in 0..items.len() {
        em.emit_fwd(items.at(i));
    }
    for i in 0..items.len() {
        let it = *items.at(i);
        let _ = em.emit_agg(&it);
    }
    bst::mark(bst::B_PLAN);
    ts_phase("graph");
    stage_ms(verbose, &mut tt0, "cemit-stage collect+aggs");
    let mut cem = cbe::CEmit::new(p);
    if let Some(l) = &mut cem.lir {
        l.deref_mut().ctfe = ctfe;
    }
    cem.mg.fn_pred = predp;
    cem.collect_demand = true;
    cem.mg.agg_on = true;
    cem.mg.share_short(&mut em.mg);
    {
        let ne0 = em.env_defined.len();
        for ei in 0..ne0 {
            let h0 = *em.env_defined.at(ei);
            cem.env_skip.insert(h0, 1);
        }
    }
    let mut ext_incs = String::new();
    let mut gated_incs = String::new();
    let mut xhdrs = Vector::<XHdr>::new();
    cemit_extern_includes(p, &mut ext_incs, &mut gated_incs, &mut cem.ext_backed, &mut xhdrs);
    let mut ext_keys = Vector::<u64>::new();
    for k in cem.ext_backed.iter() {
        ext_keys.push(*k);
    }
    let mut dow = DropCtx::new(p);
    let mut lw_cache = Map::<u64, u64>::new();
    let mut lws = Vector::<irl::Lowerer>::new();
    let mut cl_cache = Map::<u64, u64>::new();
    let mut clws = Vector::<irl::Lowerer>::new();
    let mut acc = SeedAcc::new(TuBufs::new(p.modules.len()));
    let mut src_total: usize = 0;
    {
        let mut est_nodes: usize = 0;
        for m in 0..p.modules.len() {
            if p.modules[m].has_ast {
                est_nodes += p.modules[m].ast.get_ref().nnodes();
            }
            if module_emits(p, live, m) {
                if !p.native {
                    acc.ch.bufs.index_mut(m).reserve(2 * p.modules[m].source.len());
                }
                src_total += p.modules[m].source.len();
            }
        }
        if !p.native {
            acc.ch.bufs.index_mut(p.modules.len()).reserve(src_total / 4);
        }
        acc.protos.reserve(est_nodes);
    }
    let mut salt = Vector::<u64>::new();
    salt.resize_default(p.modules.len());
    for k in pred.iter() {
        let m = (*k >> 32) as usize;
        if m < salt.len() {
            salt.set(m, salt[m].wrapping_add(skey_mix(0x9E3779B97F4A7C15u64, *k)));
        }
    }
    let mut tuc = tuc::tuc_setup(
        p,
        shp,
        live,
        &salt,
        target,
        &tuc_root,
        if p.native {
            src_total / 4
        } else {
            2 * src_total
        },
        &g,
        &rf,
    );
    let mut held = Vector::<Option<lhold::Rec>>::new();
    nat_trust(p, &mut tuc, &mut held, &mut o.nat_rec);
    for m in 0..o.tuc_force_miss.len() {
        if o.tuc_force_miss[m] && m < tuc.hit.len() && tuc.hit[m] {
            tuc.hit.set(m, false);
            held.set(m, Option::<lhold::Rec>::None);
        }
    }
    let par9 = p.jobs != 1 && p.modules.len() > 1;
    let nworkers9 = if par9 {
        p.jobs.max(1) as usize
    } else {
        1
    };
    let dslots = UnsafeCell::<Vector<Option<DropCtx>>>::new(Vector::<Option<DropCtx>>::with_capacity(nworkers9));
    for _ in 0..nworkers9 {
        unsafe (*dslots.get()).push(Option::<DropCtx>::None);
    }
    let ws_track = ws_cfg != null && !testing && p.native && !p.lir_opt && p.lint_warnings == 0 && p.gen_root.len() != 0;
    let mut ws_mod_refs = Vector::<Vector<u64>>::new();
    if ws_track {
        ws_mod_refs.resize_default(p.modules.len());
    }
    if par9 {
        set_stage_locks(p, true);
        cem.prepare_shared();
        let mut shards = Vector::<SeedShard>::with_capacity(p.modules.len());
        let mut active_mods = Vector::<usize>::new();
        for m in 0..p.modules.len() {
            let used = module_emits(p, live, m) && !(tuc.on && tuc.hit[m]);
            let buf = if used {
                replace(acc.ch.bufs.index_mut(m), String::new())
            } else {
                String::new()
            };
            let mut sh = SeedShard::new(&cem, TuBufs::one(m, buf), used, &em.env_defined, &ext_keys, m as i64, predp);
            sh.cem.mg.share_short(&mut em.mg);
            sh.cem.mg.rec_on = used && tuc.on;
            shards.push(sh);
            if used {
                active_mods.push(m);
            }
        }
        let launched9 = active_mods.len() as i64;
        if active_mods.len() != 0 {
            let mctl = tctl::Ctl::new(tctl::budget_from_env());
            let mut gs = sch::Jobs::independent(active_mods.len());
            gs.sort_cost = true;
            for j in 0..active_mods.len() {
                let m = active_mods[j];
                let est9 = p.modules[m].source.len() as u64 * 12 + (1u64 << 20);
                gs.cost[j] = est9;
                gs.est[j] = est9;
            }
            let mut sctx = SeedPoolCtx {
                p: p,
                g: &mut g,
                shards: shards.index_mut(0),
                mods: active_mods.as_ptr(),
                dslots: dslots.get(),
                testing: testing,
                verbose: verbose,
            };
            sch::run_jobs_workers(&mut gs, p.jobs, cemit_seed_job_w, &mut sctx, &mctl);
        }
        if verbose {
            eprint("cemit-frontier seed: {} tasks\n", launched9);
        }
        let mut nb9: usize = 0;
        for m in 0..shards.len() {
            nb9 += shards.at(m).cem.lir_bodies();
        }
        cem.lir_reserve(nb9);
        for m in 0..p.modules.len() {
            let eligible9 = module_emits(p, live, m);
            if !eligible9 {
                if tuc.on {
                    tuc.sec_void(m);
                }
                continue;
            }
            let (wd0, wf0, ws0, wg0, wy0, wt0, wc0) = (
                cem.demand.len(),
                cem.mg.fn_dem.len(),
                cem.stat_items.len(),
                cem.glue.len(),
                cem.mg.dyn_reqs.len(),
                cem.ti_reqs.len(),
                cem.ca_reqs.len()
            );
            if tuc.on && tuc.hit[m] {
                cemit_seed_master(
                    p,
                    &mut cem,
                    &mut g,
                    &mut dow,
                    &mut cl_cache,
                    &mut clws,
                    m,
                    testing,
                    verbose,
                    &mut tuc,
                    &mut acc,
                );
                if ws_track {
                    collect_cem_ext(&cem, wd0, wf0, ws0, wg0, wy0, wt0, wc0, ws_mod_refs.index_mut(m));
                }
                continue;
            }
            let o = shards.index_mut(m);
            if !o.used {
                continue;
            }
            if tuc.on {
                let zero = RecMark { seg: 0, aux: 0, efwd: 0, eh: 0, hedge: 0, tn: 0 };
                rec_close(p, &mut o.cem, &zero, m, o.acc.ch.bufs.at(0).as_str(), &mut o.deps, &mut tuc);
            }
            acc.absorb_seed(&mut o.acc, m);
            cem.pr.merge(&o.cem.pr);
            cemit_seed_merge(&mut cem, o, m as u64);
            if ws_track {
                collect_cem_ext(&cem, wd0, wf0, ws0, wg0, wy0, wt0, wc0, ws_mod_refs.index_mut(m));
            }
        }
        set_stage_locks(p, false);
    } else {
        for m in 0..p.modules.len() {
            if !module_emits(p, live, m) {
                if tuc.on {
                    tuc.sec_void(m);
                }
                continue;
            }
            let (wd0, wf0, ws0, wg0, wy0, wt0, wc0) = (
                cem.demand.len(),
                cem.mg.fn_dem.len(),
                cem.stat_items.len(),
                cem.glue.len(),
                cem.mg.dyn_reqs.len(),
                cem.ti_reqs.len(),
                cem.ca_reqs.len()
            );
            cemit_seed_master(
                p,
                &mut cem,
                &mut g,
                &mut dow,
                &mut cl_cache,
                &mut clws,
                m,
                testing,
                verbose,
                &mut tuc,
                &mut acc,
            );
            if ws_track {
                collect_cem_ext(&cem, wd0, wf0, ws0, wg0, wy0, wt0, wc0, ws_mod_refs.index_mut(m));
            }
        }
    }
    let (ws_dd0, ws_df0, ws_ds0, ws_dg0, ws_dy0, ws_dt0, ws_dc0) = (
        cem.demand.len(),
        cem.mg.fn_dem.len(),
        cem.stat_items.len(),
        cem.glue.len(),
        cem.mg.dyn_reqs.len(),
        cem.ti_reqs.len(),
        cem.ca_reqs.len()
    );
    tuc.raw = String::new();
    stage_ms(verbose, &mut tt0, "cemit-stage seed");
    for i in 0..em.mg.fn_dem.len() {
        cem.mg.fn_take(*em.mg.fn_dem.at(i));
    }
    em.mg.fn_dem.truncate(0);
    let mut tw_ok: u64 = 0;
    let mut tw_skip: u64 = 0;
    if testing && tplan.ok && tplan.cases.len() != 0 {
        for ci in 0..tplan.cases.len() {
            let tc = tplan.cases[ci];
            let suite = tc.suite.node != NODE_NONE;
            let fxi = if suite {
                tc.suite_init
            } else {
                tplan.fx_init[tc.mod as usize]
            };
            let fxf = if suite {
                tc.suite_free
            } else {
                tplan.fx_free[tc.mod as usize]
            };
            cem.out.clear();
            if cem.emit_test_wrapper(tc.mod, tc.func, tc.wants, fxi, fxf, tplan.genv_mod, tplan.genv_init) {
                tw_ok += 1;
                acc.chunk(tc.mod, tc.mod, &cem.out, false, &mut cem.mg.rec);
                cem.lir_test_wrapper(tc.mod, tc.func, tc.wants, fxi, fxf);
                cem.lir_claim(tc.mod, "a test wrapper", false);
            } else {
                tw_skip += 1;
                eprint("cemit-test-miss: {}\n", cem.err);
            }
        }
        if tplan.genv_init != NODE_NONE {
            cem.out.clear();
            if cem.emit_test_genv(tplan.genv_mod, tplan.genv_init, tplan.genv_free) {
                tw_ok += 1;
                acc.chunk(tplan.genv_mod, tplan.genv_mod, &cem.out, false, &mut cem.mg.rec);
                cem.lir_test_genv(tplan.genv_mod, tplan.genv_init, tplan.genv_free);
                cem.lir_claim(tplan.genv_mod, "the test environment", false);
            } else {
                tw_skip += 1;
                eprint("cemit-test-miss: {}\n", cem.err);
            }
        }
        if verbose {
            eprint("cemit-tests: {} wrappers, {} skipped\n", tw_ok, tw_skip);
        }
    }
    let mut done = Map::<u64, u64>::new();
    let mut cfs = Vector::<cfl::CFlow>::new();
    let mut cf_ok = Vector::<bool>::new();
    let mut sa_seen = Map::<u64, u64>::new();
    let mut dsk = Vector::<u64>::new();
    let mut gi9: usize = 0;
    let mut reasons = Vector::<str<'static>>::new();
    let mut rcounts = Vector::<u64>::new();
    cem.mg.mark_ctx = -1;
    if par9 {
        set_stage_locks(p, true);
    }
    let mut qi: usize = 0;
    let mut dwaves: u64 = 0;
    let mut dtasks: u64 = 0;
    let mut dslices: u64 = 0;
    let mut fi: usize = 0;
    loop {
        while (qi < cem.demand.len() || gi9 < cem.glue.len()) && qi < DEMAND_CAP {
            cemit_drain_glue(&mut cem, &mut gi9, &mut acc, verbose);
            if qi >= cem.demand.len() {
                continue;
            }
            if !par9 {
                let di0 = qi;
                qi += 1;
                cemit_drain_demand(
                    p,
                    &mut cem,
                    &mut g,
                    &mut dow,
                    &mut lw_cache,
                    &mut lws,
                    &mut cl_cache,
                    &mut clws,
                    &mut cfs,
                    &mut cf_ok,
                    &mut done,
                    &mut dsk,
                    &mut sa_seen,
                    di0,
                    verbose,
                    &mut acc,
                    &mut reasons,
                    &mut rcounts,
                );
                continue;
            }
            dwaves += 1;
            let len0 = cem.demand.len();
            let mut widx = Vector::<u64>::new();
            let mut wli = Vector::<u64>::new();
            let mut wdef = Vector::<u64>::new();
            let mut wkey = Vector::<u64>::new();
            let mut wave_seen = Map::<u64, u64>::new();
            let mut newdefs = Vector::<u64>::new();
            let mut newsyms = Vector::<String>::new();
            let mut newdef_seen = Map::<u64, u64>::new();
            for j in qi..len0 {
                let dkj = demand_key(&cem, &mut dsk, j);
                let seenj = done.contains_key(&dkj);
                if seenj {
                    continue;
                }
                let wavedup = wave_seen.contains_key(&dkj);
                if wavedup {
                    continue;
                }
                wave_seen.insert(dkj, 1);
                let jd = cem.demand.at(j).def;
                let jkey = jd.module as u64 << 32 | jd.node as u64;
                let base = switch lw_cache.get(&skey_mix(0, jkey)) {
                    Some(v) => *v,
                    None => 0xFFFFFFFFFFFFFFFEu64,
                };
                if base == 0xFFFFFFFFFFFFFFFFu64 {
                    continue;
                }
                if base == 0xFFFFFFFFFFFFFFFEu64 {
                    let nds = newdef_seen.contains_key(&jkey);
                    if !nds {
                        newdef_seen.insert(jkey, 1);
                        newdefs.push(jkey);
                        newsyms.push(cem.demand.at(j).sym.clone());
                    }
                }
                widx.push(j as u64);
                wli.push(base);
                wdef.push(jkey);
                wkey.push(dkj);
            }
            if newdefs.len() != 0 {
                let nd = newdefs.len();
                let mut res9 = Vector::<irl::Lowerer>::new();
                let mut cfr9 = Vector::<cfl::CFlow>::new();
                let mut oks9 = Vector::<bool>::new();
                for _i in 0..nd {
                    res9.push(irl::Lowerer::new(p, 0, NODE_NONE));
                    cfr9.push(cfl::CFlow::new_empty());
                    oks9.push(false);
                }
                cemit_low_launch(p, &mut g, dslots.get(), &newdefs, &mut res9, &mut cfr9, &mut oks9, p.jobs);
                for i in 0..nd {
                    let jkey = newdefs[i];
                    if oks9[i] {
                        while cfs.len() < lws.len() {
                            cfs.push(cfl::CFlow::new_empty());
                            cf_ok.push(false);
                        }
                        let slot = lws.len() as u64;
                        count_template(&res9.at(i).body, &mut prd);
                        lws.push(replace(res9.index_mut(i), irl::Lowerer::new(p, 0, NODE_NONE)));
                        cfs.push(replace(cfr9.index_mut(i), cfl::CFlow::new_empty()));
                        cf_ok.push(true);
                        lw_cache.insert(skey_mix(0, jkey), slot);
                    } else {
                        eprint("inst-lower-fail: `{}` {}\n", newsyms.at(i).as_str(), "");
                        lw_cache.insert(skey_mix(0, jkey), 0xFFFFFFFFFFFFFFFFu64);
                    }
                }
            }
            {
                let mut w2 = Vector::<u64>::new();
                let mut l2 = Vector::<u64>::new();
                let mut k2 = Vector::<u64>::new();
                for i in 0..widx.len() {
                    let mut li9 = wli[i];
                    if li9 == 0xFFFFFFFFFFFFFFFEu64 {
                        li9 = (switch lw_cache.get(&skey_mix(0, wdef[i])) {
                            Some(v) => *v,
                            None => 0xFFFFFFFFFFFFFFFFu64,
                        });
                    }
                    if li9 == 0xFFFFFFFFFFFFFFFFu64 {
                        continue;
                    }
                    w2.push(widx[i]);
                    l2.push(li9);
                    k2.push(wkey[i]);
                }
                widx = w2;
                wli = l2;
                wkey = k2;
            }
            let mut nsl9: usize = 1;
            if p.jobs >= 2 && widx.len() > 1 {
                nsl9 = p.jobs as usize * 4;
                if nsl9 > widx.len() {
                    nsl9 = widx.len();
                }
            }
            let mut sbounds = Vector::<u64>::new();
            for i in 0..nsl9 {
                sbounds.push((widx.len() * (i + 1) / nsl9) as u64);
            }
            cem.prepare_shared();
            let mut dsh = Vector::<SeedShard>::with_capacity(nsl9);
            for _i in 0..nsl9 {
                let mut sh = SeedShard::new(&cem, TuBufs::new(0), true, &em.env_defined, &ext_keys, -1, predp);
                sh.cem.mg.share_short(&mut em.mg);
                dsh.push(sh);
            }
            dtasks += widx.len() as u64;
            dslices += nsl9 as u64;
            cemit_drain_launch(
                p,
                &mut g,
                dslots.get(),
                &mut cem,
                &lws,
                &cfs,
                &lw_cache,
                &cl_cache,
                &clws,
                &mut dsh,
                &sbounds,
                &widx,
                &wli,
                verbose,
            );
            let mut wcur: usize = 0;
            let mut nb9: usize = 0;
            for k9 in 0..dsh.len() {
                nb9 += dsh.at(k9).cem.lir_bodies();
            }
            cem.lir_reserve(nb9);
            let mut scur: usize = 0;
            let mut slo: usize = 0;
            for j in qi..len0 {
                cemit_drain_glue(&mut cem, &mut gi9, &mut acc, verbose);
                let tasked = wcur < widx.len() && widx[wcur] == j as u64;
                if !tasked {
                    cemit_drain_demand(
                        p,
                        &mut cem,
                        &mut g,
                        &mut dow,
                        &mut lw_cache,
                        &mut lws,
                        &mut cl_cache,
                        &mut clws,
                        &mut cfs,
                        &mut cf_ok,
                        &mut done,
                        &mut dsk,
                        &mut sa_seen,
                        j,
                        verbose,
                        &mut acc,
                        &mut reasons,
                        &mut rcounts,
                    );
                    continue;
                }
                let d_ord = wcur - slo;
                let dkj = wkey[wcur];
                wcur += 1;
                {
                    let jd = cem.demand.at(j).def;
                    let af = &p.module_ast_const(jd.module).assert_fns;
                    if af.len() != 0 && af.contains(&jd.node) {
                        let jsubs = mbe::subs_copy(&cem.demand.at(j).subs);
                        cemit_inst_asserts(p, &mut cem.mg, jd, &jsubs, dkj, &mut sa_seen);
                    }
                }
                {
                    let o = dsh.index_mut(scur);
                    let ma = if d_ord == 0 {
                        cap_zero()
                    } else {
                        *o.dmarks.at(d_ord - 1)
                    };
                    let mb = *o.dmarks.at(d_ord);
                    let out9 = o.douts[d_ord];
                    if out9 == 3 {
                        let mut lw9 = irl::Lowerer::new(p, cem.demand.at(j).def.module, cem.demand.at(j).def.node);
                        let js9 = mbe::subs_copy(&cem.demand.at(j).subs);
                        for k9 in 0..js9.len() {
                            let sb9 = *js9.at(k9);
                            lw9.env.push(irl::LSub { pm: sb9.pm, pnode: sb9.pnode, am: sb9.am, at: sb9.at });
                        }
                        let _ = lw9.lower_fn(cem.demand.at(j).def.node);
                        cemit_inst_error(p, cem.demand.at(j).def, &js9, &lw9);
                    }
                    if out9 == 0 || out9 == 3 {
                        done.insert(dkj, 1);
                        acc.inst_ok += 1;
                        let vix = o.dvix[d_ord];
                        if vix != 0xFFFFFFFFFFFFFFFFu64 && o.dvkeys[vix as usize] != 0 {
                            let zk = o.dvkeys[vix as usize];
                            let zseen = lw_cache.contains_key(&zk);
                            if !zseen && o.dvars.at(vix as usize).body.blocks_len() != 0 {
                                while cfs.len() < lws.len() {
                                    cfs.push(cfl::CFlow::new_empty());
                                    cf_ok.push(false);
                                }
                                let slot = lws.len() as u64;
                                let mv9 = replace(o.dvars.index_mut(vix as usize), irl::Lowerer::new(p, 0, NODE_NONE));
                                let mut cf9 = cfl::CFlow::new_empty();
                                if !p.native {
                                    cf9.build_into(&mv9.body);
                                }
                                lws.push(mv9);
                                cfs.push(cf9);
                                cf_ok.push(true);
                                lw_cache.insert(zk, slot);
                            }
                        }
                        for k2 in ma.dclo as usize..mb.dclo as usize {
                            let ckey = o.dclo_keys[k2];
                            let cseen = cl_cache.contains_key(&ckey);
                            if !cseen {
                                let lw9 = replace(o.dclo.index_mut(k2), irl::Lowerer::new(p, 0, NODE_NONE));
                                if lw9.body.blocks_len() != 0 {
                                    let slot = clws.len() as u64;
                                    clws.push(lw9);
                                    cl_cache.insert(ckey, slot);
                                } else {
                                    cl_cache.insert(ckey, 0xFFFFFFFFFFFFFFFFu64);
                                }
                            }
                        }
                        let oc = &o.acc.ch;
                        let base9 = acc.ch.bufs.at(acc.ch.n).len() as u64;
                        for k2 in ma.chunks as usize..mb.chunks as usize {
                            acc.ch.chunk_mod.push(oc.chunk_mod[k2]);
                            acc.ch.chunk_own.push(oc.chunk_own[k2]);
                            acc.ch.chunk_off.push(oc.chunk_off[k2] - ma.bodies + base9);
                            acc.ch.chunk_end.push(oc.chunk_end[k2] - ma.bodies + base9);
                        }
                        acc.ch.bufs.index_mut(acc.ch.n).push_str(
                            oc.bufs.at(0).as_str().slice(ma.bodies as usize, mb.bodies as usize),
                        );
                        acc.protos.push_str(o.acc.protos.as_str().slice(ma.protos as usize, mb.protos as usize));
                        acc.take_envs(&mut o.acc, ma.envn as usize, mb.envn as usize);
                        cemit_seed_merge_range(&mut cem, o, &ma, &mb);
                    } else if out9 == 1 {
                        acc.inst_skip += 1;
                    } else {
                        if verbose {
                            eprint("inst-emit-fail: `{}` {}\n", cem.demand.at(j).sym.as_str(), o.derrs[d_ord]);
                        }
                        let mut found = false;
                        for r2 in 0..reasons.len() {
                            if reasons[r2] == o.derrs[d_ord] {
                                rcounts.set(r2, rcounts[r2] + 1);
                                found = true;
                                break;
                            }
                        }
                        if !found {
                            reasons.push(o.derrs[d_ord]);
                            rcounts.push(1);
                        }
                    }
                }
                if scur < sbounds.len() && wcur == sbounds[scur] as usize {
                    let o = dsh.index_mut(scur);
                    acc.clos_ok += o.acc.clos_ok;
                    acc.clos_skip += o.acc.clos_skip;
                    cem.pr.merge(&o.cem.pr);
                    cemit_seed_merge_um(&mut cem, o);
                    slo = wcur;
                    scur += 1;
                }
            }
            qi = len0;
        }
        if qi >= DEMAND_CAP || fi >= cem.mg.fn_dem.len() {
            break;
        }
        while fi < cem.mg.fn_dem.len() {
            let d = *cem.mg.fn_dem.at(fi);
            fi += 1;
            if !module_emits(p, live, d.module as usize) {
                continue;
            }
            cem.mg.mark_ctx = d.module;
            cemit_seed_fn(
                p,
                &mut cem,
                &mut g,
                &mut dow,
                &mut cl_cache,
                &mut clws,
                d.module as usize,
                d.node,
                testing,
                verbose,
                &mut acc,
            );
        }
        cem.mg.mark_ctx = -1;
    }
    if qi < cem.demand.len() || gi9 < cem.glue.len() {
        eprint("error: more than {} generic instance demands; the rest are not emitted\n", DEMAND_CAP);
        acc.glue_skip += (cem.glue.len() - gi9) as u64;
    }
    if par9 {
        set_stage_locks(p, false);
    }
    {
        let mut fseen = Map::<u64, u64>::new();
        for di9 in 0..cem.demand.len() {
            let fk9 = demand_key(&cem, &mut dsk, di9);
            let emitted9 = done.contains_key(&fk9);
            let counted9 = fseen.contains_key(&fk9);
            if !emitted9 && !counted9 {
                fseen.insert(fk9, 1);
                acc.inst_skip += 1;
            }
        }
    }
    stage_ms(verbose, &mut tt0, "cemit-stage drain");
    {
        let dv = unsafe &mut *dslots.get();
        for i in 0..dv.len() {
            switch dv.index_mut(i) {
                Some(d9) => {
                    prd.merge(&d9.pr);
                    if unsafe TS_ON {
                        ts_add(TS_XM_BYTES, d9.inl.xm_bytes());
                    }
                },
                None => {},
            }
        }
        dv.clear();
    }
    let mut si_names = Vector::<String>::new();
    let mut si_defs = Vector::<String>::new();
    let mut si_packs = Vector::<mbe::WrapReq>::new();
    o.skips += cemit_simd_entries(p, &mut cem, &mut g, &mut dow, &ext_keys, &mut si_names, &mut si_defs, &mut si_packs);
    g = ig::InstGraph::new(p, null, live);
    if verbose {
        if dwaves != 0 {
            eprint("cemit-frontier inst: {} waves, {} tasks, {} slices\n", dwaves, dtasks, dslices);
        }
        cemit_relower_census(p, &cem, &lws, &lw_cache, &done, &mut prd);
    }
    if verbose {
        eprint(
            "cemit-tu-inst: {} seeds ({} predicted, {} late, {} skipped), {} instances, {} inst-skipped, {} demanded, {} closures ({} skipped), {} glue ({} skipped)\n",
            acc.seeds,
            pred.len(),
            fi,
            acc.seed_skip,
            acc.inst_ok,
            acc.inst_skip,
            cem.demand.len(),
            acc.clos_ok,
            acc.clos_skip,
            acc.glue_ok,
            acc.glue_skip,
        );
    }
    for r2 in 0..reasons.len() {
        if reasons[r2] != cbe::inst_depth_why() && !o.len_faults {
            eprint("cemit-tu-inst-miss: {} x{}\n", reasons[r2], rcounts[r2]);
        }
    }
    o.skips += acc.seed_skip + acc.inst_skip + acc.clos_skip + acc.glue_skip + tw_skip;
    if acc.have_main && acc.main_argv && !testing {
        let mut sn9 = String::new();
        cem.sentinel(1, &mut sn9);
    }
    let mut macros_out = String::new();
    if !p.native {
        let mut mac_ok: u64 = 0;
        let mut mac_skip: u64 = 0;
        for m9 in 0..p.modules.len() {
            if !p.modules[m9].has_ast {
                continue;
            }
            let a9 = p.module_ast_const(m9 as ModuleId);
            let its9 = a9.at_const(a9.root).as_data.program.items;
            for i9 in 0..its9.len {
                let nid9 = a9.list(its9)[i9 as usize];
                let n9 = a9.at_const(nid9);
                if n9.kind != NodeKind::NODE_STRUCT || a9.ext(nid9).aggregate.generics.len == 0 {
                    continue;
                }
                if a9.attr_of(nid9, AttrKind::ATTR_EMIT_MACRO) == null {
                    continue;
                }
                let mut mb_dec = String::new();
                let mut mb_def = String::new();
                cem.mg.macro_on = true;
                let mut okm = true;
                mb_dec.push_str("typedef struct NAME NAME;\nstruct NAME {\n");
                let fs9 = a9.ext(nid9).aggregate.members;
                for j9 in 0..fs9.len {
                    if !okm {
                        break;
                    }
                    let fid = a9.list(fs9)[j9 as usize];
                    if a9.at_const(fid).kind != NodeKind::NODE_FIELD {
                        continue;
                    }
                    let mut fnm = String::new();
                    cem.mg.ident(
                        m9 as ModuleId,
                        a9.at_const(a9.at_const(fid).as_data.field.name).as_data.name.text,
                        &mut fnm,
                    );
                    mb_dec.push_str("  ");
                    okm = cem.mg.ctype(m9 as ModuleId, a9.type_of(a9.at_const(fid).as_data.field.ty), &fnm, &mut mb_dec);
                    mb_dec.push_str(";\n");
                }
                mb_dec.push_str("};\n");
                for j9 in 0..its9.len {
                    if !okm {
                        break;
                    }
                    let eid = a9.list(its9)[j9 as usize];
                    let en = a9.at_const(eid);
                    if en.kind != NodeKind::NODE_EXTEND || a9.ext(eid).extend_def.generics.len == 0 {
                        continue;
                    }
                    if a9.ext(eid).extend_def.interface_type != NODE_NONE {
                        continue;
                    }
                    if a9.resolution(a9.ext(eid).extend_def.target_type) != nid9 {
                        continue;
                    }
                    let ms9 = a9.ext(eid).extend_def.items;
                    for k9 in 0..ms9.len {
                        if !okm {
                            break;
                        }
                        let mid9 = a9.list(ms9)[k9 as usize];
                        let mn9 = a9.at_const(mid9);
                        if mn9.kind != NodeKind::NODE_FUNCTION || a9.ext(mid9).function.generics.len != 0 || a9.ext(
                            mid9,
                        ).function.returns.len > 1 {
                            continue;
                        }
                        if a9.ext(mid9).function.body == NODE_NONE {
                            continue;
                        }
                        let mut mlw = irl::Lowerer::new(p, m9 as ModuleId, mid9);
                        if !mlw.lower_fn(mid9) {
                            okm = false;
                            break;
                        }
                        dow.apply_drops_of(&mut mlw, false);
                        let mut msym = String::from_str("NAME");
                        msym.push_byte(1);
                        msym.push_str("__");
                        cem.mg.ident(m9 as ModuleId, a9.at_const(a9.ext_name(mid9)).as_data.name.text, &mut msym);
                        cem.out.clear();
                        cem.fn_attrs.truncate(0);
                        cem.fs = p.fn_set(m9 as ModuleId, mid9);
                        cemit_fn_attrs(p, m9 as ModuleId, mid9, &mlw.body, cem.fs, &mut cem.fn_attrs);
                        if cem.emit_fn(&mlw.body, &msym) {
                            cbe::proto_of(&cem.out, &mut mb_dec);
                            mb_def.push_string(&cem.out);
                        } else {
                            okm = false;
                        }
                    }
                }
                cem.mg.macro_on = false;
                if okm {
                    let mut stem = String::new();
                    macro_stem(&mut cem.mg, m9 as ModuleId, a9.at_const(a9.ext_name(nid9)).as_data.name.text, &mut stem);
                    macros_out.push_str("#define ");
                    macros_out.push_string(&stem);
                    macros_out.push_str("_DECLARE(");
                    macro_params(p, &mut cem.mg, m9 as ModuleId, a9.ext(nid9).aggregate.generics, &mut macros_out);
                    macro_finish(&mb_dec, &mut macros_out);
                    macros_out.push_str("#define ");
                    macros_out.push_string(&stem);
                    macros_out.push_str("_DEFINE(");
                    macro_params(p, &mut cem.mg, m9 as ModuleId, a9.ext(nid9).aggregate.generics, &mut macros_out);
                    macro_finish(&mb_def, &mut macros_out);
                    mac_ok += 1;
                } else {
                    mac_skip += 1;
                }
            }
        }
        if verbose && (mac_ok != 0 || mac_skip != 0) {
            eprint("cemit-macros: {} templates, {} skipped\n", mac_ok, mac_skip);
        }
        o.skips += mac_skip;
    }
    stage_ms(verbose, &mut tt0, "cemit-stage macros");
    {
        for i in 0..em.mg.dyn_reqs.len() {
            let rq = *em.mg.dyn_reqs.at(i);
            cem.mg.dyn_reqs.push(rq);
        }
        let mut di: usize = 0;
        cem.mg.mark_ctx = -1;
        while di < cem.mg.dyn_reqs.len() {
            let rq = *cem.mg.dyn_reqs.at(di);
            let _ = cem.dyn_request(rq.pm, rq.t);
            di += 1;
        }
    }
    let mut cdit = iri::interp_new(p);
    cdit.parent = p.cir as *const iri::Interp;
    cdit.reads = p.ce_reads.get();
    cdit.vals = p.ce_vals.get();
    cdit.breads = p.ce_breads.get();
    if cdit.parent != null {
        let par = unsafe &*cdit.parent;
        cdit.build_steps = par.build_steps;
        cdit.build_mem = par.build_mem;
    }
    let mut cdefs = Segs::keeping(!p.native);
    let mut cd_own9: ModuleId = 0;
    {
        let mut cd_ok: u64 = 0;
        let mut cd_skip: u64 = 0;
        for m in 0..p.modules.len() {
            if !p.modules[m].has_ast {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            for k in 0..a.attrs.len() {
                let at = *a.attrs.at(k);
                let keep = at.kind == AttrKind::ATTR_USED as u8 || at.kind == AttrKind::ATTR_EXPORT as u8 || at.kind == AttrKind::ATTR_UNSAFE as u8 && (at.arg & UNSAFE_LINK_SECTION) != 0 && !(p.lib_exports_c && p.is_rt(
                    m as ModuleId,
                ));
                if keep && a.at_const(at.owner).kind == NodeKind::NODE_CONST && !a.at_const(at.owner).as_const_def().is_extern {
                    cem.mg.mark_ctx = mbe::CTX_INST | emit_owner(p, m as ModuleId) as i64;
                    let _ = cem.stat_item(DefId { module: m as ModuleId, node: at.owner });
                }
            }
        }
        let mut ci: usize = 0;
        while ci < cem.stat_items.len() {
            let si = ci;
            ci += 1;
            let em2 = cem.stat_items.at(si).em;
            let cdef = cem.stat_items.at(si).def;
            cdefs.close(cd_own9);
            cd_own9 = emit_owner(p, cdef.module);
            cem.mg.mark_ctx = mbe::CTX_INST | cd_own9 as i64;
            let csym = cem.stat_items.at(si).sym.clone();
            let cda = p.module_ast_const(cdef.module);
            let cdn = cda.at_const(cdef.node);
            let mut csec = String::new();
            let cua = cda.attr_ref(cdef.node, AttrKind::ATTR_UNSAFE);
            let sec = switch cua {
                Some(a) => (a.arg & UNSAFE_LINK_SECTION) != 0,
                None => false,
            };
            if sec || cda.attr_ref(cdef.node, AttrKind::ATTR_USED).is_some() {
                csec.push_str("__attribute__((used");
                if sec {
                    let ss = cua.unwrap().str_span;
                    csec.push_str(", section(\"");
                    csec.push_str(
                        p.modules[cdef.module as usize].source.as_str().slice(ss.start as usize, ss.end as usize),
                    );
                    csec.push_str("\")");
                }
                csec.push_str(")) ");
                if sec {
                    csec.push_str("SC_SECTION_DATA ");
                }
            }
            if cdn.kind == NodeKind::NODE_CONST && cdn.as_const_def().is_extern {
                continue;
            }
            let csp = if cdn.kind == NodeKind::NODE_CONST {
                cda.at_const(cdn.as_data.const_def.name).as_data.name.text
            } else {
                cdn.span
            };
            let crefuse = cbe::Refusal {
                m: cdef.module,
                start: csp.start,
                end: csp.end,
                why: "a constant value that cannot be materialized as static data",
            };
            if cdn.kind != NodeKind::NODE_CONST || cdn.as_data.const_def.value == NODE_NONE {
                cem.refused.push(crefuse);
                cd_skip += 1;
                continue;
            }
            let cty = cem.stat_items.at(si).ty;
            let mut al9 = String::new();
            cem.stat_specs(cdef, em2, cty, &mut al9);
            csec.push_string(&al9);
            let cargs = &cem.stat_items.at(si).args;
            let mut cpm: [ModuleId; 8] = [[0] = 0];
            let mut cpn: [NodeId; 8] = [[0] = NODE_NONE];
            let mut cam: [ModuleId; 8] = [[0] = 0];
            let mut cat: [TypeId; 8] = [[0] = TYPE_NONE];
            for k in 0..cargs.len() {
                cpm[k] = cargs.at(k).pm;
                cpn[k] = cargs.at(k).pnode;
                cam[k] = cargs.at(k).am;
                cat[k] = cargs.at(k).at;
            }
            let mut v = if cargs.len() == 0 {
                cdit.eval_const_in(cdef.module, cdef.node)
            } else {
                cdit.eval_const_inst(cdef.module, cdef.node, &cpm[0], &cpn[0], &cam[0], &cat[0], cargs.len())
            };
            if v.kind == iri::IV_NONE && cargs.len() != 0 {
                let why = if cdit.trap_get().len() != 0 {
                    cdit.trap_detail()
                } else {
                    "the initializer does not fold to a constant"
                };
                let csrc = p.modules[cdef.module as usize].source.as_str();
                let mut errs = diag::Errors::new();
                errs.emit(
                    dc::CONSTANT_CANNOT_EVALUATED_COMPILE_TIME_INSTANCE,
                    csp.start,
                    csp.end - csp.start,
                    format(
                        "constant '{}' cannot be evaluated at compile time for an instance: {}",
                        csrc.slice(csp.start as usize, csp.end as usize),
                        why,
                    ),
                );
                errs.finalize(csrc, &p.modules[cdef.module as usize].file);
                errs.log();
                p.ok = false;
                continue;
            }
            if v.kind == iri::IV_PTR && v.i != 0 || v.kind == iri::IV_FN || cdit.c_zero(v) {
                v = cdit.cell_of(v, em2, cty);
            }
            let mut lro = false;
            let mut ltls = false;
            let mut lal: u64 = 0;
            if cem.lir.is_some() {
                lro = cem.stat_ro(cdef, em2, cty);
                ltls = cda.attr_ref(cdef.node, AttrKind::ATTR_THREAD_LOCAL).is_some();
                if let Some(at) = cda.attr_ref(cdef.node, AttrKind::ATTR_ALIGN) {
                    lal = if at.expr {
                        cda.attr_value(cdef.node, AttrKind::ATTR_ALIGN).v
                    } else {
                        at.arg
                    };
                }
            }
            if v.kind == iri::IV_OBJ || v.kind == iri::IV_NONE {
                let vn0 = cda.at_const(cdn.as_data.const_def.value);
                if vn0.kind == NodeKind::NODE_STRUCT_INITIALIZER && vn0.as_data.struct_initializer.fields.len == 0 {
                    let mut line3 = csec.clone();
                    if cem.mg.ctype(em2, cty, &csym, &mut line3) {
                        line3.push_str(" = {0};\n");
                        cdefs.txt.push_string(&line3);
                        cd_ok += 1;
                        lir_zero(&mut cem, &csym, em2, cty, lro, ltls, lal);
                        lir_own_item(&mut cem, &csym, cd_own9, cdef);
                        continue;
                    }
                }
                if vn0.kind == NodeKind::NODE_ARRAY_LITERAL && !vn0.as_array_literal().repeat {
                    let mut line2 = String::new();
                    let mut is_slice2 = false;
                    let mut ety2 = TYPE_NONE;
                    let vec2 = p.module_ast_const(em2).type_at(cty).kind == TypeKind::TYPE_SIMD;
                    {
                        let ea2 = p.module_ast_const(em2);
                        let ty2 = *ea2.type_at(cty);
                        if ty2.kind == TypeKind::TYPE_INSTANCE {
                            let it2 = *ea2.instance(ty2.as_data.inst);
                            if it2.n > 0 {
                                is_slice2 = true;
                                ety2 = it2.args[0];
                            }
                        }
                    }
                    let mut ok2 = true;
                    let mut ecty = String::new();
                    if vn0.as_data.array_literal.elements.len == 0 {
                        line2.push_string(&csec);
                        ok2 = cem.mg.ctype(em2, cty, &csym, &mut line2);
                        if ok2 && is_slice2 {
                            line2.push_str(" = { ");
                            ok2 = cem.zst_sentinel_ref(em2, ety2, &mut line2);
                            line2.push_str(", 0 };\n");
                        } else {
                            line2.push_str(" = 0;\n");
                        }
                    } else if is_slice2 {
                        ok2 = cem.mg.ctype(em2, ety2, "", &mut ecty);
                        if ok2 {
                            line2.push_str("static const ");
                            line2.push_string(&ecty);
                            line2.push_str(" ");
                            line2.push_string(&csym);
                            line2.push_str("__data[] = { ");
                        }
                    } else {
                        line2.push_string(&csec);
                        ok2 = cem.mg.ctype(em2, cty, &csym, &mut line2);
                        if ok2 {
                            line2.push_str(mbe::if_s(vec2, " = { { ", " = { "));
                        }
                    }
                    if ok2 && vn0.as_data.array_literal.elements.len != 0 {
                        let els = vn0.as_data.array_literal.elements;
                        let csrc2 = p.modules[cdef.module as usize].source.as_str();
                        for e2 in 0..els.len {
                            let eid = cda.list(els)[e2 as usize];
                            if e2 != 0 {
                                line2.push_str(", ");
                            }
                            if !render_const_elem(p, &mut cem.mg, cda, csrc2, eid, &mut line2) {
                                ok2 = false;
                                break;
                            }
                        }
                        line2.push_str(mbe::if_s(vec2, " } };\n", " };\n"));
                        if is_slice2 {
                            let mut view2 = csec.clone();
                            if cem.mg.ctype(em2, cty, &csym, &mut view2) {
                                line2.push_string(&view2);
                                line2.push_str(" = { ");
                                line2.push_string(&csym);
                                line2.push_str("__data, sizeof(");
                                line2.push_string(&csym);
                                line2.push_str("__data) / sizeof(");
                                line2.push_string(&ecty);
                                line2.push_str(") };\n");
                            } else {
                                ok2 = false;
                            }
                        }
                    }
                    if ok2 {
                        cdefs.txt.push_string(&line2);
                        cd_ok += 1;
                        lir_elems(
                            &mut cem,
                            &mut cdit,
                            &csym,
                            em2,
                            cty,
                            cdef.module,
                            vn0.as_data.array_literal.elements,
                            lro,
                            ltls,
                            lal,
                        );
                        lir_own_item(&mut cem, &csym, cd_own9, cdef);
                        continue;
                    }
                }
                let mut root3: i64 = 0 - 1;
                if v.kind == iri::IV_OBJ {
                    let mut sri = cdit.capture(v, true);
                    let mut stored = true;
                    if sri.ok {
                        for gi in sri.root..sri.root + cdit.static_at(sri.root).groupn {
                            let g = cdit.static_at(gi);
                            stored = stored && (g.inode == NODE_NONE || cem.stat_item(
                                DefId { module: g.im, node: g.inode },
                            ));
                        }
                    }
                    if sri.ok && !stored {
                        sri = cdit.capture(v, false);
                    }
                    if sri.ok {
                        root3 = sri.root;
                    }
                }
                let mut rootd3 = String::new();
                if root3 >= 0 && st_define(p, &mut cem, &cdit, &csym, root3 as u32, &csec, &mut cdefs.txt, &mut rootd3) {
                    cd_ok += 1;
                    lir_group(&mut cem, &cdit, &csym, root3 as u32, lro, ltls, lal);
                    lir_own_item(&mut cem, &csym, cd_own9, cdef);
                    continue;
                }
            }
            let mut line = csec.clone();
            let mut okc = v.kind == iri::IV_INT || v.kind == iri::IV_BOOL || v.kind == iri::IV_FLOAT || v.kind == iri::IV_STR || v.kind == iri::IV_PTR && v.i == 0;
            if okc {
                okc = cem.mg.ctype(em2, cty, &csym, &mut line);
            }
            if okc {
                line.push_str(" = ");
                if v.kind == iri::IV_PTR {
                    line.push_str("0");
                } else if v.kind == iri::IV_INT {
                    let usig = line.len() > csec.len() && line.as_str().byte_at(csec.len()) == b'u';
                    push_c_i64(&mut line, v.i, usig);
                } else if v.kind == iri::IV_BOOL {
                    line.push_str(
                        if v.i != 0 {
                            "true"
                        } else {
                            "false"
                        },
                    );
                } else if v.kind == iri::IV_FLOAT {
                    push_c_float(&mut line, v.f);
                } else {
                    let csrc = p.modules[v.tm as usize].source.as_str();
                    let a0 = (v.i >> 32) as usize;
                    let b0 = (v.i & 0xFFFFFFFF) as usize;
                    if b0 > csrc.len() || a0 >= b0 {
                        cem.refused.push(crefuse);
                        cd_skip += 1;
                        continue;
                    }
                    let mut tmp = String::new();
                    let mut bytes = String::new();
                    cbe::str_const_bytes(csrc.slice(a0, b0), v.f as i64, &mut tmp, &mut bytes);
                    cbe::push_c_str_data(&bytes, &mut line);
                }
                line.push_str(";\n");
                cdefs.txt.push_string(&line);
                cd_ok += 1;
                lir_value(&mut cem, &mut cdit, &csym, em2, cty, v, lro, ltls, lal);
                lir_own_item(&mut cem, &csym, cd_own9, cdef);
            } else {
                if verbose {
                    eprint("const-skip: `{}` kind {}\n", csym.as_str(), v.kind);
                }
                cem.refused.push(crefuse);
                cd_skip += 1;
            }
        }
        cdefs.close(cd_own9);
        o.skips += cd_skip;
        if verbose {
            eprint("cemit-consts: {} defined, {} skipped\n", cd_ok, cd_skip);
        }
    }
    stage_ms(verbose, &mut tt0, "cemit-stage consts");
    let vis9 = if tgt::obj_of(target).hidden {
        "__attribute__((visibility(\"hidden\"))) "
    } else {
        ""
    };
    let mut sdefs = Segs::keeping(!p.native);
    let mut tdecl = Segs::new();
    let mut sd_own9: ModuleId = 0;
    let mut reg_names = Vector::<String>::new();
    let mut reg_decls = Vector::<String>::new();
    if p.cir != null {
        for ri in 0..cem.ca_reqs.len() {
            let em9 = cem.ca_reqs.at(ri).em;
            let def9 = cem.ca_reqs.at(ri).def;
            let at9 = cem.ca_reqs.at(ri).attr_ty;
            let rt9 = cem.ca_reqs.at(ri).res_ty;
            let mode9 = cem.ca_reqs.at(ri).mode;
            let sym9 = cem.ca_reqs.at(ri).sym.clone();
            sdefs.close(sd_own9);
            tdecl.close(sd_own9);
            sd_own9 = if def9.node != NODE_NONE {
                def9.module
            } else {
                em9
            };
            cem.mg.mark_ctx = mbe::CTX_INST | sd_own9 as i64;
            let sr = cdit.eval_custom_attr_export(em9, rt9, def9, em9, at9, mode9);
            if sr.ok {
                let root9 = sr.root;
                st_group_types(&mut em, &cdit, root9);
                let mut rootd = String::new();
                if st_define(p, &mut cem, &cdit, &sym9, root9, "const ", &mut sdefs.txt, &mut rootd) {
                    lir_group(&mut cem, &cdit, &sym9, root9, true, false, 0);
                    lir_own(&mut cem, &sym9, sd_own9);
                    tdecl.txt.push_str("extern const ");
                    tdecl.txt.push_string(&rootd);
                    tdecl.txt.push_str(";\n");
                }
            }
        }
        let tih = p.prelude_lookup("TypeInfo", true);
        let mut ti_ok: u64 = 0;
        let mut ti_skip: u64 = 0;
        if tih.node != NODE_NONE {
            for ri in 0..cem.ti_reqs.len() {
                let em9 = cem.ti_reqs.at(ri).em;
                let ty9 = cem.ti_reqs.at(ri).ty;
                let sym9 = cem.ti_reqs.at(ri).sym.clone();
                sdefs.close(sd_own9);
                tdecl.close(sd_own9);
                sd_own9 = ti_owner(&mut cem, p.core_module, em9, ty9);
                cem.mg.mark_ctx = mbe::CTX_INST | sd_own9 as i64;
                let a9 = unsafe &mut *p.module_ast_ptr(em9);
                let rty9 = a9.intern_type(Ty { kind: TYPE_STRUCT, module: tih.mid, as_data: TyAs { decl: tih.node } });
                let sr = cdit.eval_type_info_export(em9, rty9, em9, ty9);
                let mut ok9b = sr.ok;
                if ok9b {
                    let root9 = sr.root;
                    st_group_types(&mut em, &cdit, root9);
                    let mut rootd = String::new();
                    ok9b = st_define(p, &mut cem, &cdit, &sym9, root9, "const ", &mut sdefs.txt, &mut rootd);
                    if ok9b {
                        lir_group(&mut cem, &cdit, &sym9, root9, true, false, 0);
                        lir_own(&mut cem, &sym9, sd_own9);
                        tdecl.txt.push_str("extern const ");
                        tdecl.txt.push_string(&rootd);
                        tdecl.txt.push_str(";\n");
                    }
                }
                if ok9b {
                    ti_ok += 1;
                } else {
                    ti_skip += 1;
                }
            }
            for m9 in 0..p.modules.len() {
                if !p.modules[m9].has_ast {
                    continue;
                }
                let a9 = unsafe &mut *p.module_ast_ptr(m9 as ModuleId);
                if a9.metas.len() == 0 {
                    continue;
                }
                let mut tags9 = Set::<NodeId>::new();
                for k9 in 0..a9.metas.len() {
                    tags9.insert(a9.metas.at(k9).owner);
                }
                let mut rty9 = TYPE_NONE;
                let its9 = a9.at_const(a9.root).as_data.program.items;
                for i9 in 0..its9.len {
                    let nid9 = a9.list(its9)[i9 as usize];
                    let nk9 = a9.at_const(nid9).kind;
                    if nk9 != NodeKind::NODE_STRUCT && nk9 != NodeKind::NODE_ENUM {
                        continue;
                    }
                    if a9.ext(nid9).aggregate.generics.len != 0 || !tags9.contains(&nid9) {
                        continue;
                    }
                    let tk9 = pick(nk9 == NodeKind::NODE_ENUM, TypeKind::TYPE_ENUM, TypeKind::TYPE_STRUCT);
                    let tt9 = a9.intern_type(Ty { kind: tk9, module: m9 as ModuleId, as_data: TyAs { decl: nid9 } });
                    if rty9 == TYPE_NONE {
                        rty9 = a9.intern_type(
                            Ty { kind: TYPE_STRUCT, module: tih.mid, as_data: TyAs { decl: tih.node } },
                        );
                    }
                    let sr = cdit.eval_type_info_export(m9 as ModuleId, rty9, m9 as ModuleId, tt9);
                    if !sr.ok {
                        ti_skip += 1;
                        continue;
                    }
                    let root9 = sr.root;
                    st_group_types(&mut em, &cdit, root9);
                    sdefs.close(sd_own9);
                    tdecl.close(sd_own9);
                    sd_own9 = m9 as ModuleId;
                    cem.mg.mark_ctx = mbe::CTX_INST | sd_own9 as i64;
                    let mut qn = String::new();
                    cem.mg.modpfx(m9 as ModuleId, &mut qn);
                    cem.mg.ident(m9 as ModuleId, a9.at_const(a9.ext_name(nid9)).as_data.name.text, &mut qn);
                    let mut nm9 = String::from_str("sc_typeinfo_");
                    nm9.push_string(&qn);
                    let mut rootd = String::new();
                    let mut pfx = String::from_str(vis9);
                    pfx.push_str("const ");
                    sdefs.txt.push_str("/* @reflect export */\n");
                    let ok9b = st_define(p, &mut cem, &cdit, &nm9, root9, &pfx, &mut sdefs.txt, &mut rootd);
                    if ok9b {
                        reg_names.push(nm9.clone());
                        reg_decls.push(rootd.clone());
                        lir_group(&mut cem, &cdit, &nm9, root9, true, false, 0);
                        lir_own(&mut cem, &nm9, sd_own9);
                    }
                    if ok9b {
                        ti_ok += 1;
                    } else {
                        ti_skip += 1;
                    }
                }
            }
        }
        sdefs.close(sd_own9);
        tdecl.close(sd_own9);
        if verbose && (ti_ok != 0 || ti_skip != 0) {
            eprint("cemit-reflect: {} groups, {} skipped\n", ti_ok, ti_skip);
        }
        o.skips += ti_skip;
    }
    stage_ms(verbose, &mut tt0, "cemit-stage statics+ti");
    for i in 0..em.mg.fn_dem.len() {
        cem.mg.fn_take(*em.mg.fn_dem.at(i));
    }
    while fi < cem.mg.fn_dem.len() {
        let d = *cem.mg.fn_dem.at(fi);
        fi += 1;
        if module_emits(p, live, d.module as usize) && seed_emits(p, &mut cem, d.module, d.node, testing) && p.module_ast_const(
            d.module,
        ).ext(d.node).function.generics.len == 0 {
            let mut sym9 = String::new();
            let _ = cem.mg.fn_sym(d.module, d.node, cem.mg.method_target(d.module, d.node), &mut sym9);
            eprint("error: internal: the emitted C names '{}' after the functions were emitted\n", sym9.as_str());
            o.skips += 1;
        }
    }
    let asm9 = prd.start();
    let main_shut = parallel_shutdown_mask(p, live);
    if p.native {
        native_assemble(p, &mut cem, &acc, &cdefs, &sdefs, &reg_names, testing, main_shut, o);
    } else {
        cemit_assemble(
            p,
            &mut cem,
            &mut em,
            &mut acc,
            &ext_incs,
            &gated_incs,
            &xhdrs,
            &si_names,
            &si_defs,
            &mut si_packs,
            &macros_out,
            &cdefs,
            &sdefs,
            &tdecl,
            &reg_names,
            &reg_decls,
            vis9,
            testing,
            main_shut,
            o,
        );
    }
    prd.stop(prb::P_ASSEMBLE, asm9);
    stage_ms(verbose, &mut tt0, "cemit-stage assembly");
    {
        let nm9 = p.modules.len();
        let w9 = cem.mg.um_w();
        for src in 0..nm9 + 1 {
            let s9 = if src < nm9 {
                src as u64
            } else {
                65534u64
            };
            for k in 0..w9 {
                let mut b = cem.mg.um_word(s9, k, true) | cem.mg.um_word(s9, k, false);
                if src == nm9 {
                    for q in 0..nm9 {
                        let cq = (mbe::CTX_INST | q as i64) as u64;
                        b |= cem.mg.um_word(cq, k, true) | cem.mg.um_word(cq, k, false);
                    }
                }
                while b != 0 {
                    let dst = k * 64 + b.trailing_zeros();
                    b &= b - 1;
                    if dst >= nm9 {
                        break;
                    }
                    o.edges.push(s9 << 32 | dst as u64);
                }
            }
        }
    }
    o.have_main = acc.have_main;
    o.main_mod = acc.main_mod;
    o.main_argv = acc.main_argv;
    prd.merge(&dow.pr);
    prd.merge(&cem.pr);
    bst::mark_sub(bst::S_LOWERED);
    o.lir = cem.lir_done();
    o.refused = replace(&mut cem.refused, Vector::<cbe::Refusal>::new());
    if ws_track && p.ok && p.lint_warnings == 0 && o.skips == 0 && o.refused.len() == 0 && o.lir.is_some() && p.cir != null && p.cap_store != null {
        let cfg = unsafe &*ws_cfg;
        let nm9 = p.modules.len();
        let mut ref_cnt = Map::<u64, u32>::new();
        let mut ext_em = Set::<u64>::new();
        for m in 0..nm9 {
            let v = ws_mod_refs.index_mut(m);
            v.sort();
            v.dedup();
            for j in 0..v.len() {
                let k = v[j];
                ext_em.insert(k);
                let prev = ref_cnt.get(&k).map(|x: &u32| *x).unwrap_or(0);
                ref_cnt.insert(k, prev + 1);
            }
        }
        let mut drain_refs = Vector::<u64>::new();
        collect_cem_ext(&cem, ws_dd0, ws_df0, ws_ds0, ws_dg0, ws_dy0, ws_dt0, ws_dc0, &mut drain_refs);
        drain_refs.sort();
        drain_refs.dedup();
        for j in 0..drain_refs.len() {
            let k = drain_refs[j];
            ext_em.insert(k);
            let prev = ref_cnt.get(&k).map(|x: &u32| *x).unwrap_or(0);
            ref_cnt.insert(k, prev + 1);
        }
        for a in cem.sent_seen.iter() {
            ext_em.insert(wsim::ext_key(wsim::EXT_ZST, *a));
        }
        let mut mod_uext = Vector::<Vector<u64>>::with_capacity(nm9);
        let mut mod_hi = Vector::<bool>::with_capacity(nm9);
        let mut live_v = Vector::<bool>::with_capacity(nm9);
        let mut asm_has_ws = Vector::<bool>::with_capacity(nm9);
        for m in 0..nm9 {
            let mut u = Vector::<u64>::new();
            let v = ws_mod_refs.at(m);
            for j in 0..v.len() {
                let k = v[j];
                if ref_cnt.get(&k).map(|x: &u32| *x).unwrap_or(0) == 1 {
                    u.push(k);
                }
            }
            mod_uext.push(u);
            mod_hi.push((o.unit[m] & U_INST) != 0);
            live_v.push(live == null || unsafe live[m]);
            asm_has_ws.push(module_has_asm(p, m));
        }
        let mut held_imgs = Vector::<(u32, str)>::new();
        if tuc.on {
            let base = nat_base(p);
            for m in 0..nm9 {
                if tuc.hit[m] {
                    held_imgs.push((m as u32, tuc::held_of(&tuc, m, tuc.keys[m] ^ base)));
                }
            }
        }
        let lir_defs = wsim::pack_lir_defs(
            &o.lir.as_ref().unwrap().deref().pkg,
            &asm_has_ws,
            !p.lib_build || p.lib_exports_c,
            &held_imgs,
        );
        let mut late_s = Set::<u64>::new();
        for i in 0..fi {
            let d = *cem.mg.fn_dem.at(i);
            late_s.insert(d.module as u64 << 32 | d.node as u64);
        }
        let ws_data = wsim::WsSaveData {
            inls: &inls,
            caps: unsafe &*(p.cap_store as *const cap::CaptureStore),
            pred: &pred,
            late_seeds: &late_s,
            live: &live_v,
            ext_backed: &cem.ext_backed,
            env_defined: &em.env_defined,
            ext_emitted: &ext_em,
            main_shut: main_shut,
            have_main: acc.have_main,
            main_mod: acc.main_mod,
            main_argv: acc.main_argv,
            prove_blob: unsafe &(*ws_cfg).prove_blob,
            prove_xmod: unsafe &(*ws_cfg).prove_xmod,
            prove_base_k: unsafe &(*ws_cfg).prove_base_k,
            prove_std_ch: unsafe &(*ws_cfg).prove_std_ch,
            prove_read_h: unsafe &(*ws_cfg).prove_read_h,
            lir_defs: &lir_defs,
        };
        let cir_ref = unsafe &*(p.cir as *const iri::Interp);
        let ws_gr = p.gen_root.clone();
        o.ws_saved = wsim::write_tmp(
            &ws_gr,
            cfg.key,
            cfg.nonce,
            cfg.taken,
            p,
            cir_ref,
            &cfg.std_dir,
            cfg.std_id,
            cfg.bt_mt,
            cfg.bt_id,
            &ws_data,
            &cfg.mod_co,
            &mod_hi,
            &mod_uext,
            &cfg.mod_unique_lint,
        );
    }
    o.tuc = Some(tuc);
    o.held = held;
    p.inl_store = null;
    if own_caps {
        p.cap_store = null;
    }
    bst::relower(prd.c[prb::C_RELOWER_REFLECT], prd.c[prb::C_RELOWER_ZST]);
    o.pr = prd;
}

pub(module) fn syntax_done(
    p: &mut loader::Package,
    testing: bool,
    wms: &Vector<facts::FactsWatermark>,
    o: &mut CemitOut,
) {
    let ct = lct::loaded(p);
    if !ct {
        p.lines = Vector::<Vector<u32>>::new();
    }
    for m in 0..p.modules.len() {
        let ha = module_has_asm(p, m);
        o.asm_has.push(ha);
        o.unit_open.push(module_is_open(p, m, ha));
        o.asm_text.push(module_asm(p, m));
    }
    o.has_ct = has_ct_attr(p);
    let cir = p.cir as *const iri::Interp;
    let folds = cir != null && unsafe (*cir).fold_errs.len() != 0;
    if testing || !p.ok || folds || o.skips != 0 || o.refused.len() != 0 || p.lib_build || ext::hooks() != null || ct {
        return;
    }
    let dumps = unsafe TS_ON || stdlib::getenv("SC_TYPE_TABLE") != null || stdlib::getenv("SC_ITEM_STATS") != null;
    if cbe::lir_requested(p) || dumps || p.carry.keep {
        return;
    }
    let _ = facts_verify(p, wms, "codegen");
    p.release_syntax();
    if p.cir != null {
        let _ = replace(unsafe &mut *(p.cir as *mut iri::Interp), iri::interp_new(p));
    }
    Global::trim();
}

fn render_const_elem(p: &loader::Package, mg: &mut mbe::Mangler, a: &Ast, src: str, eid: NodeId, out: &mut String) bool {
    let n = a.at_const(eid);
    if n.kind == NodeKind::NODE_LITERAL {
        let rsp = n.as_data.literal.raw;
        let txt = src.slice(rsp.start as usize, rsp.end as usize);
        let tk = n.as_literal().token_type;
        if tk == TokenType::StringLiteral || tk == TokenType::ByteStringLiteral || tk == TokenType::MatchertextLiteral {
            let mut tmp = String::new();
            let mut bytes = String::new();
            cbe::str_const_bytes(txt, tk as i64, &mut tmp, &mut bytes);
            cbe::push_c_str_data(&bytes, out);
            return true;
        }
        if tk == TokenType::FloatLiteral {
            let ty = a.type_of(eid);
            let y = *a.type_at(ty);
            cbe::push_c_float_lit(
                txt,
                ty != TYPE_NONE && y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_F32,
                out,
            );
        } else if txt.len() != 0 && txt.byte_at(0) >= 48 && txt.byte_at(0) <= 57 {
            cbe::push_c_number(txt, out);
            let y = *a.type_at(a.type_of(eid));
            if y.kind == TypeKind::TYPE_BUILTIN && bt_is_unsigned(y.builtin()) {
                out.push_str("ULL");
            }
        } else if n.as_literal().token_type == TokenType::Null {
            out.push_str("0");
        } else if tk == TokenType::CharacterLiteral || tk == TokenType::ByteCharacterLiteral {
            let v = tok::char_literal_value(src, rsp).unwrap_or(0);
            if tk == TokenType::CharacterLiteral && v > 127 {
                out.push_str("(char)");
            }
            out.push_i64(v);
        } else {
            out.push_str(txt);
        }
        return true;
    }
    if n.kind == NodeKind::NODE_STRUCT_INITIALIZER {
        out.push_str("{ ");
        let fls = n.as_data.struct_initializer.fields;
        let mut first = true;
        for i in 0..fls.len {
            let fi = a.list(fls)[i as usize];
            let fd = a.resolution_def(a.at_const(fi).as_data.field_initializer.name);
            if fd.node == NODE_NONE {
                return false;
            }
            let fa = p.module_ast_const(fd.module);
            if fa.at_const(fd.node).kind != NodeKind::NODE_FIELD {
                return false;
            }
            if mg.is_zst(fd.module, fa.member_ty(fd.node)) {
                continue;
            }
            if !first {
                out.push_str(", ");
            }
            first = false;
            out.push_str(".");
            mg.field_ident(fd.module, fd.node, out);
            out.push_str(" = ");
            if !render_const_elem(p, mg, a, src, a.at_const(fi).as_data.field_initializer.value, out) {
                return false;
            }
        }
        out.push_str(" }");
        return true;
    }
    return false;
}

fn st_group_types(em: &mut tbe::TuEmit, cev: &iri::Interp, root: u32) {
    let groupn = cev.static_at(root).groupn;
    for gi in root..root + groupn {
        let g = cev.static_at(gi);
        let shape = g.shape;
        if shape == iri::SS_STRUCT || shape == iri::SS_ENUM {
            if g.nargs == 0 {
                let dm = g.dm;
                let _ = em.emit_agg(&tbe::AggItem { m: dm, decl: g.dn, amod: dm, aty: TYPE_NONE });
            }
        } else {
            let _ = em.field_dep(g.etm, g.ety);
        }
    }
}

fn st_ctype(p: &loader::Package, mg: &mut mbe::Mangler, cev: &iri::Interp, gi: u32, decl: str, out: &mut String) bool {
    let g = cev.static_at(gi);
    let shape = g.shape;
    if g.vt != TYPE_NONE {
        return mg.ctype(g.vm, g.vt, decl, out);
    }
    if shape == iri::SS_HEAP || shape == iri::SS_ARRAY {
        let mut n2 = g.n;
        if n2 == 0 {
            n2 = 1;
        }
        let mut d2 = String::from_str(decl);
        d2.push_str("[");
        d2.push_u64(n2);
        d2.push_str("]");
        let ok = mg.ctype(g.etm, g.ety, &d2, out);
        return ok;
    }
    if shape == iri::SS_CELL {
        return mg.ctype(g.etm, g.ety, decl, out);
    }
    let dm = g.dm;
    let dn = g.dn;
    let da = p.module_ast_const(dm);
    if da.ext_agg(dn).is_extern {
        extern_c_name(p, dm, dn, out);
        if decl.len() != 0 {
            out.push_str(" ");
            out.push_str(decl);
        }
        return true;
    }
    let st = out.len();
    mg.type_depth += 1;
    mg.qualified(dm, da.ext_name(dn), out);
    let mut ok = true;
    if g.nargs != 0 {
        let mut last = g.nargs;
        while last > 0 && mg.is_default_arg(dm, dn, last - 1, g.am[(last - 1) as usize], g.at[(last - 1) as usize]) {
            last -= 1;
        }
        for i in 0..last {
            if !ok {
                break;
            }
            out.push_str("__");
            ok = mg.type_m(g.am[i as usize], g.at[i as usize], out);
        }
    }
    mg.type_depth -= 1;
    if !ok {
        return false;
    }
    mg.need_name(fnv(out.as_str().slice(st, out.len())), true);
    if decl.len() != 0 {
        out.push_str(" ");
        out.push_str(decl);
    }
    return true;
}

fn st_field_zst(p: &loader::Package, mg: &mut mbe::Mangler, g: &iri::StaticObj, idx: u32) bool {
    let dm = g.dm;
    let dn = g.dn;
    let a = p.module_ast_const(dm);
    let ms = a.ext(dn).aggregate.members;
    let is_tuple = a.ext_agg(dn).is_tuple;
    let mut fty = TYPE_NONE;
    let mut fi: u32 = 0;
    for i in 0..ms.len {
        let fid = a.list(ms)[i as usize];
        if !is_tuple && a.at_const(fid).kind != NodeKind::NODE_FIELD {
            continue;
        }
        if fi == idx {
            fty = a.member_ty(fid);
            break;
        }
        fi += 1;
    }
    return st_zst(p, mg, g, fty);
}

fn st_zst(p: &loader::Package, mg: &mut mbe::Mangler, g: &iri::StaticObj, fty: TypeId) bool {
    if fty == TYPE_NONE {
        return false;
    }
    let nb = st_push_args(p, mg, g);
    let z = mg.is_zst(g.dm, fty);
    mg.pop_subs(nb);
    return z;
}

fn st_push_args(p: &loader::Package, mg: &mut mbe::Mangler, g: &iri::StaticObj) usize {
    let dm = g.dm;
    let a = p.module_ast_const(dm);
    let gens = a.ext(g.dn).aggregate.generics;
    let mut nb: usize = 0;
    for i in 0..gens.len {
        if i as u8 >= g.nargs {
            break;
        }
        mg.push_sub(dm, a.list(gens)[i as usize], g.am[i as usize], g.at[i as usize]);
        nb += 1;
    }
    return nb;
}

fn st_field(p: &loader::Package, mg: &mut mbe::Mangler, dm: ModuleId, dn: NodeId, idx: u32, out: &mut String) {
    let a = p.module_ast_const(dm);
    if a.ext_agg(dn).is_tuple {
        out.push_str("._");
        out.push_u64(idx);
        return;
    }
    let ms = a.ext(dn).aggregate.members;
    let mut fi: u32 = 0;
    for i in 0..ms.len {
        let fid = a.list(ms)[i as usize];
        if a.at_const(fid).kind != NodeKind::NODE_FIELD {
            continue;
        }
        if fi == idx {
            out.push_str(".");
            mg.field_ident(dm, fid, out);
            return;
        }
        fi += 1;
    }
    out.push_str("._");
    out.push_u64(idx);
}

fn st_path(p: &loader::Package, mg: &mut mbe::Mangler, cev: &iri::Interp, name: str, gi: u32, out: &mut String) {
    let g = cev.static_at(gi);
    if g.inode != NODE_NONE {
        let _ = mg.const_sym(g.im, g.inode, out);
        return;
    }
    if g.parent == iri::S_NO_PARENT {
        out.push_str(name);
        if g.ord != 0 {
            out.push_str("__ct");
            out.push_u64(g.ord - 1);
        }
        return;
    }
    let pi = g.parent;
    let s0 = out.len();
    st_path(p, mg, cev, name, pi, out);
    let pg = cev.static_at(pi);
    let pshape = pg.shape;
    let pslot = g.pslot;
    if (pshape == iri::SS_ARRAY || pshape == iri::SS_HEAP) && pg.vt != TYPE_NONE {
        let v = String::from_str(out.as_str().slice(s0, out.len()));
        out.truncate(s0);
        out.format_into("((__typeof__({}.l[0]) *)&{})[{}]", v.as_str(), v.as_str(), pslot);
    } else if pshape == iri::SS_ARRAY || pshape == iri::SS_HEAP {
        out.push_str("[");
        out.push_u64(pslot);
        out.push_str("]");
    } else if pshape == iri::SS_STRUCT {
        st_field(p, mg, pg.dm, pg.dn, pslot, out);
    } else if pshape == iri::SS_ENUM {
        let a = p.module_ast_const(pg.dm);
        let ms = a.ext(pg.dn).aggregate.members;
        let tag = pg.slots.at(0).i as u32;
        let vid = a.list(ms)[tag as usize];
        out.push_str(".payload.");
        mg.ident(pg.dm, a.at_const(a.at_const(vid).as_data.variant.name).as_data.name.text, out);
        let vdat = a.at_const(vid).as_variant();
        if vdat.struct_payload {
            let pfid = a.list(vdat.payload)[(pslot - 1) as usize];
            out.push_str(".");
            mg.ident(pg.dm, a.at_const(a.at_const(pfid).as_data.field.name).as_data.name.text, out);
        } else {
            out.push_str("._");
            out.push_u64(pslot - 1);
        }
    }
}

fn st_zobj(mg: &mut mbe::Mangler, cev: &iri::Interp, gi: u32) bool {
    let g = cev.static_at(gi);
    return g.ety != TYPE_NONE && mg.is_zst(g.etm, g.ety);
}

fn st_rel(p: &loader::Package, cem: &mut cbe::CEmit, cev: &iri::Interp, name: str, r: &iri::SRel, out: &mut String) bool {
    if r.kind == iri::SREL_FN {
        let tgt = cem.mg.method_target(r.fm, r.fnode);
        return cem.mg.fn_sym(r.fm, r.fnode, tgt, out);
    }
    if st_zobj(&mut cem.mg, cev, r.target) {
        let t = cev.static_at(r.target);
        let lo = cem.mg.layout_sub(t.etm, t.ety);
        out.push_str("(void *)&");
        cem.sentinel(pick(lo.ok && lo.align > 1, lo.align, 1u64), out);
        return true;
    }
    let tshape = cev.static_at(r.target).shape;
    if tshape == iri::SS_ARRAY || tshape == iri::SS_HEAP {
        let vec = cev.static_at(r.target).vt != TYPE_NONE;
        if r.toff == 0 && !vec {
            out.push_str("(void *)");
            st_path(p, &mut cem.mg, cev, name, r.target, out);
        } else if vec {
            let mut v = String::new();
            st_path(p, &mut cem.mg, cev, name, r.target, &mut v);
            out.format_into("(void *)((__typeof__({}.l[0]) *)&{} + {})", v.as_str(), v.as_str(), r.toff);
        } else {
            out.push_str("(void *)&");
            st_path(p, &mut cem.mg, cev, name, r.target, out);
            out.format_into("[{}]", r.toff);
        }
        return true;
    }
    out.push_str("(void *)&");
    st_path(p, &mut cem.mg, cev, name, r.target, out);
    if tshape == iri::SS_STRUCT && r.toff != 0 {
        st_field(p, &mut cem.mg, cev.static_at(r.target).dm, cev.static_at(r.target).dn, r.toff, out);
    }
    return true;
}

fn push_c_float(out: &mut String, v: f64) {
    if v.is_nan() {
        out.push_str("__builtin_nan(\"\")");
        return;
    }
    if v.is_infinite() {
        out.push_str(
            if v < 0.0 {
                "-__builtin_inf()"
            } else {
                "__builtin_inf()"
            },
        );
        return;
    }
    let mut buf = Buf64 {};
    let n = (unsafe stdio::snprintf(&mut buf[0], 64, "%.17g".ptr() as *const char, v)) as usize;
    out.push_str(str::from_cbuf(&buf));
    for i in 0..n {
        let c = buf[i] as u8;
        if c == b'.' || c == b'e' {
            return;
        }
    }
    out.push_str(".0");
}

fn st_slot(p: &loader::Package, cem: &mut cbe::CEmit, cev: &iri::Interp, name: str, gi: u32, k: u32, out: &mut String) bool {
    let g = cev.static_at(gi);
    let sl = *g.slots.at(k as usize);
    if sl.kind == iri::SK_ZERO {
        out.push_str("{0}");
        return true;
    }
    if sl.kind == iri::SK_NULL {
        out.push_str("NULL");
        return true;
    }
    if sl.kind == iri::SK_AGG {
        return st_init(p, cem, cev, name, sl.child(), out);
    }
    if sl.kind == iri::SK_REL {
        for ri in 0..g.rels.len() {
            if g.rels.at(ri).slot == k {
                return st_rel(p, cem, cev, name, g.rels.at(ri), out);
            }
        }
        out.push_str("NULL");
        return true;
    }
    if sl.kind == iri::SK_BOOL {
        out.push_str(
            if sl.i != 0 {
                "true"
            } else {
                "false"
            },
        );
        return true;
    }
    if sl.kind == iri::SK_FLOAT {
        push_c_float(out, sl.f());
        return true;
    }
    let mut usig = false;
    if sl.ty != TYPE_NONE {
        let y = *p.module_ast_const(sl.tm).type_at(sl.ty);
        if y.kind == TypeKind::TYPE_BUILTIN {
            let bt = y.builtin();
            usig = bt == BuiltinType::BT_U8 || bt == BuiltinType::BT_U16 || bt == BuiltinType::BT_U32 || bt == BuiltinType::BT_U64 || bt == BuiltinType::BT_USIZE;
        }
    }
    push_c_i64(out, sl.i, usig);
    return true;
}

fn push_c_i64(out: &mut String, v: i64, usig: bool) {
    if usig && v < 0 {
        out.push_u64(v as u64);
        out.push_str("ULL");
    } else if v as u64 == 0x8000000000000000u64 {
        out.push_str("(-9223372036854775807LL - 1)");
    } else {
        out.push_i64(v);
    }
}

fn st_all_zero(cev: &iri::Interp, gi: u32) bool {
    let g = cev.static_at(gi);
    if g.shape == iri::SS_ENUM {
        return false;
    }
    for k in 0..g.slots.len() {
        let sl = *g.slots.at(k);
        let zero = if sl.kind == iri::SK_INT || sl.kind == iri::SK_BOOL || sl.kind == iri::SK_FLOAT {
            sl.i == 0
        } else if sl.kind == iri::SK_AGG {
            st_all_zero(cev, sl.child())
        } else {
            sl.kind == iri::SK_ZERO || sl.kind == iri::SK_NULL
        };
        if !zero {
            return false;
        }
    }
    return true;
}

fn st_slot_zero(cev: &iri::Interp, gi: u32, k: u32) bool {
    let sl = *cev.static_at(gi).slots.at(k as usize);
    return sl.kind == iri::SK_ZERO || sl.kind == iri::SK_AGG && st_all_zero(cev, sl.child());
}

// Format the C static-initializer expression for const-evaluated static `gi` (cell, array, heap, or
// struct aggregate) into `out`. Returns false when a slot cannot be lowered as a C constant expression.
fn st_init(p: &loader::Package, cem: &mut cbe::CEmit, cev: &iri::Interp, name: str, gi: u32, out: &mut String) bool {
    let g = cev.static_at(gi);
    let shape = g.shape;
    let nslots = g.slots.len() as u32;
    if shape == iri::SS_CELL {
        return st_slot(p, cem, cev, name, gi, 0, out);
    }
    if shape == iri::SS_ARRAY || shape == iri::SS_HEAP {
        if st_all_zero(cev, gi) {
            out.push_str("{0}");
            return true;
        }
        let ek = p.module_ast_const(g.etm).type_at(g.ety).kind;
        let escalar = ek == TypeKind::TYPE_BUILTIN || ek == TypeKind::TYPE_POINTER || ek == TypeKind::TYPE_REFERENCE || ek == TypeKind::TYPE_FUNCTION;
        let vec = g.vt != TYPE_NONE;
        out.push_str(mbe::if_s(vec, "{ { ", "{ "));
        let mut ne: u32 = 0;
        let mut gap = false;
        for k in 0..nslots {
            if !escalar && st_slot_zero(cev, gi, k) {
                gap = true;
                continue;
            }
            if ne != 0 {
                out.push_str(", ");
            }
            ne += 1;
            if gap {
                out.format_into("[{}] = ", k);
                gap = false;
            }
            if g.slots.at(k as usize).kind == iri::SK_ZERO && escalar {
                out.push_str("0");
            } else if !st_slot(p, cem, cev, name, gi, k, out) {
                return false;
            }
        }
        out.push_str(mbe::if_s(vec, " } }", " }"));
        return true;
    }
    if shape == iri::SS_ENUM {
        let dm = g.dm;
        let dn = g.dn;
        let a = p.module_ast_const(dm);
        let ms = a.ext(dn).aggregate.members;
        let tag = g.slots.at(0).i as u32;
        if tag >= ms.len {
            out.push_str("{0}");
            return true;
        }
        let vid = a.list(ms)[tag as usize];
        let vdat = a.at_const(vid).as_variant();
        let nb = st_push_args(p, &mut cem.mg, g);
        let mut ns = NODE_NONE;
        let mut nn = NODE_NONE;
        let nk = cem.mg.niche(dm, dn, &mut ns, &mut nn);
        cem.mg.pop_subs(nb);
        let mut pay = Vector::<u32>::new();
        for k in 1..nslots {
            if !st_slot_zero(cev, gi, k) && !st_zst(
                p,
                &mut cem.mg,
                g,
                a.member_ty(a.list(vdat.payload)[(k - 1) as usize]),
            ) {
                pay.push(k);
            }
        }
        if nk.kind != lay::NK_NONE && pay.len() == 0 {
            if vid == ns || nk.none == 0 {
                out.push_str("{0}");
            } else {
                out.push_str("{ ");
                cem.mg.niche_path(dm, ns, nk, ".", out);
                out.push_str(" = ");
                mbe::niche_none(nk, out);
                out.push_str(" }");
            }
            return true;
        }
        out.push_str("{ ");
        if nk.kind == lay::NK_NONE {
            out.push_str(".tag = ");
            cem.mg.enum_tag(dm, dn, vid, out);
        }
        if pay.len() != 0 {
            out.push_str(mbe::if_s(nk.kind == lay::NK_NONE, ", .payload.", ".payload."));
            cem.mg.ident(dm, a.at_const(a.at_const(vid).as_data.variant.name).as_data.name.text, out);
            out.push_str(" = { ");
            for i in 0..pay.len() {
                let k = pay[i];
                if i != 0 {
                    out.push_str(", ");
                }
                if vdat.struct_payload {
                    let pfid = a.list(vdat.payload)[(k - 1) as usize];
                    out.push_str(".");
                    cem.mg.ident(dm, a.at_const(a.at_const(pfid).as_data.field.name).as_data.name.text, out);
                    out.push_str(" = ");
                } else {
                    out.push_str("._");
                    out.push_u64(k - 1);
                    out.push_str(" = ");
                }
                if !st_slot(p, cem, cev, name, gi, k, out) {
                    return false;
                }
            }
            out.push_str(" }");
        }
        out.push_str(" }");
        return true;
    }
    if nslots == 0 {
        out.push_str("{0}");
        return true;
    }
    let uact = g.uactive;
    if uact >= 0 && st_slot_zero(cev, gi, uact as u32) {
        out.push_str("{0}");
        return true;
    }
    if uact >= 0 {
        out.push_str("{ ");
        st_field(p, &mut cem.mg, g.dm, g.dn, uact as u32, out);
        out.push_str(" = ");
        if !st_slot(p, cem, cev, name, gi, uact as u32, out) {
            return false;
        }
        out.push_str(" }");
        return true;
    }
    out.push_str("{ ");
    let mut ne9: u32 = 0;
    for k in 0..nslots {
        if st_field_zst(p, &mut cem.mg, g, k) || st_slot_zero(cev, gi, k) {
            continue;
        }
        if ne9 != 0 {
            out.push_str(", ");
        }
        ne9 += 1;
        st_field(p, &mut cem.mg, g.dm, g.dn, k, out);
        out.push_str(" = ");
        if !st_slot(p, cem, cev, name, gi, k, out) {
            return false;
        }
    }
    if ne9 == 0 {
        out.push_str("0");
    }
    out.push_str(" }");
    return true;
}

fn st_group(p: &loader::Package, cem: &mut cbe::CEmit, cev: &iri::Interp, name: str, root: u32, out: &mut String) bool {
    let groupn = cev.static_at(root).groupn;
    let mut gis = Vector::<u32>::new();
    let mut decls = Vector::<String>::new();
    for gi in root + 1..root + groupn {
        if cev.static_at(gi).parent != iri::S_NO_PARENT || cev.static_at(gi).inode != NODE_NONE || st_zobj(
            &mut cem.mg,
            cev,
            gi,
        ) {
            continue;
        }
        let mut nm2 = String::from_str(name);
        nm2.push_str("__ct");
        nm2.push_u64(cev.static_at(gi).ord - 1);
        let mut dl = String::new();
        if !st_ctype(p, &mut cem.mg, cev, gi, &nm2, &mut dl) {
            return false;
        }
        if !dl.as_str().starts_with("const ") {
            dl.insert_str(0, "const ");
        }
        out.push_str("static ");
        out.push_string(&dl);
        out.push_str(";\n");
        gis.push(gi);
        decls.push(dl);
    }
    for k in 0..gis.len() {
        out.push_str("__attribute__((unused)) static ");
        out.push_string(decls.at(k));
        out.push_str(" = ");
        let ok = st_init(p, cem, cev, name, gis[k], out);
        out.push_str(";\n");
        if !ok {
            return false;
        }
    }
    return true;
}

fn st_define(
    p: &loader::Package,
    cem: &mut cbe::CEmit,
    cev: &iri::Interp,
    name: str,
    root: u32,
    prefix: str,
    out: &mut String,
    rootd: &mut String,
) bool {
    let mut grp = String::new();
    let okg = st_group(p, cem, cev, name, root, &mut grp);
    let okc = st_ctype(p, &mut cem.mg, cev, root, name, rootd);
    if !okg || !okc {
        return false;
    }
    out.push_string(&grp);
    out.push_str(prefix);
    out.push_string(rootd);
    out.push_str(" = ");
    if !st_init(p, cem, cev, name, root, out) {
        return false;
    }
    out.push_str(";\n");
    return true;
}

fn lir_own(cem: &mut cbe::CEmit, name: str, unit: u32) {
    if let Some(l) = &mut cem.lir {
        l.claim_data(name, unit);
    }
}

fn lir_own_item(cem: &mut cbe::CEmit, name: str, unit: u32, d: DefId) {
    lir_own(cem, name, unit);
    if cem.lir.is_some() {
        let mut l = replace(&mut cem.lir, Option::<Box<lw::Lower>>::None).unwrap();
        l.deref_mut().item_attrs_named(cem, name, d.module, d.node);
        cem.lir_put(l);
    }
}

fn lir_value(
    cem: &mut cbe::CEmit,
    cev: &mut iri::Interp,
    name: str,
    em: ModuleId,
    ty: TypeId,
    v: iri::IVal,
    ro: bool,
    tls: bool,
    al: u64,
) {
    if cem.lir.is_none() {
        return;
    }
    let mut l = replace(&mut cem.lir, Option::<Box<lw::Lower>>::None).unwrap();
    l.deref_mut().static_value(cem, cev, name, em, ty, v, ro, tls, al);
    cem.lir_put(l);
}

fn lir_elems(
    cem: &mut cbe::CEmit,
    cev: &mut iri::Interp,
    name: str,
    em: ModuleId,
    ty: TypeId,
    cm: ModuleId,
    els: NodeList,
    ro: bool,
    tls: bool,
    al: u64,
) {
    if cem.lir.is_none() {
        return;
    }
    let mut l = replace(&mut cem.lir, Option::<Box<lw::Lower>>::None).unwrap();
    l.deref_mut().static_elems(cem, cev, name, em, ty, cm, els, ro, tls, al);
    cem.lir_put(l);
}

fn lir_zero(cem: &mut cbe::CEmit, name: str, em: ModuleId, ty: TypeId, ro: bool, tls: bool, al: u64) {
    if cem.lir.is_none() {
        return;
    }
    let mut l = replace(&mut cem.lir, Option::<Box<lw::Lower>>::None).unwrap();
    l.deref_mut().static_zero(cem, name, em, ty, ro, tls, al);
    cem.lir_put(l);
}

fn lir_group(cem: &mut cbe::CEmit, cev: &iri::Interp, name: str, root: u32, ro: bool, tls: bool, al: u64) {
    if cem.lir.is_none() {
        return;
    }
    let mut l = replace(&mut cem.lir, Option::<Box<lw::Lower>>::None).unwrap();
    l.deref_mut().static_group(cem, cev, name, root, ro, tls, al);
    cem.lir_put(l);
}

fn macro_finish(body: str, out: &mut String) {
    let mut endp = body.len();
    while endp > 0 && body.byte_at(endp - 1) == 10 {
        endp -= 1;
    }
    for i in 0..endp {
        let ch = body.byte_at(i);
        if ch == 10 {
            out.push_str(" \\\n");
        } else if ch == 1 {
            out.push_str("##");
        } else {
            out.push_byte(ch);
        }
    }
    out.push_str("\n");
}

fn macro_stem(mg: &mut mbe::Mangler, m: ModuleId, name: tok::Span, out: &mut String) {
    let mut q = String::new();
    mg.modpfx(m, &mut q);
    mg.ident(m, name, &mut q);
    let qs = q.as_str();
    for i in 0..qs.len() {
        let ch = qs.byte_at(i);
        if ch >= b'a' && ch <= b'z' {
            out.push_byte(ch - 32);
        } else if ch >= b'A' && ch <= b'Z' || ch >= b'0' && ch <= b'9' {
            out.push_byte(ch);
        } else {
            out.push_byte(b'_');
        }
    }
}

fn macro_params(p: &loader::Package, mg: &mut mbe::Mangler, m: ModuleId, gens: NodeList, out: &mut String) {
    let a = p.module_ast_const(m);
    for i in 0..gens.len {
        let gid = a.list(gens)[i as usize];
        let mut nm = String::new();
        mg.ident(m, a.at_const(a.ext_name(gid)).as_data.name.text, &mut nm);
        out.push_string(&nm);
        out.push_str(", _SCM_");
        out.push_string(&nm);
        out.push_str(", ");
    }
    out.push_str("NAME) ");
}

fn cemit_simd_entries(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    ext_keys: &Vector<u64>,
    names: &mut Vector<String>,
    defs: &mut Vector<String>,
    packs: &mut Vector<mbe::WrapReq>,
) u64 {
    if !cem.simd_on {
        return 0;
    }
    let mut skips: u64 = 0;
    let mut sc = cbe::CEmit::new(p);
    sc.render_all = !p.native;
    sc.simd_on = false;
    sc.no_split = true;
    sc.collect_demand = true;
    sc.mg.agg_on = true;
    sc.mg.share_short(&mut cem.mg);
    for k in 0..ext_keys.len() {
        sc.ext_backed.insert(ext_keys[k]);
    }
    for e in 0..p.simd_table.len() {
        let en = *p.simd_table.at(e);
        if !cf::contains(cf::join(p.features, p.fn_union), en.fs) {
            continue;
        }
        let mut lw = irl::Lowerer::new(p, en.module, en.node);
        let mut nm = String::from_str("__sc_si_");
        let tg = sc.mg.method_target(en.module, en.node);
        sc.out.clear();
        sc.fn_attrs.clear();
        sc.fn_attrs.push_str("static inline __attribute__((always_inline");
        let mut ta = String::new();
        cf::push_target_attr(cf::close(cf::join(p.features, en.fs)), p.features, p.build_target, &mut ta);
        if ta.len() != 0 {
            sc.fn_attrs.format_into(", {}", ta.as_str());
        }
        sc.fn_attrs.push_str(")) ");
        let mut ok = cemit_take_body(g, p, en.module, en.node, false, &mut lw, &mut dow.pr) && sc.mg.fn_sym(
            en.module,
            en.node,
            tg,
            &mut nm,
        );
        if ok {
            let off = dow.inl.off;
            let li = dow.lir_inlines;
            dow.inl.off = false;
            dow.lir_inlines = false;
            dow.apply_drops(&mut lw);
            dow.inl.off = off;
            dow.lir_inlines = li;
            for k in 0..lw.body.blocks_len() {
                let t = lw.body.block(k as u32).term;
                ok = ok && !(t.kind == irc::TM_CALL && t.callee.module == en.module);
            }
        }
        let r0 = sc.refused.len();
        let mut why = "the vector entry does not lower, or calls a function of its file that does not inline";
        if ok && sc.emit_fn(&lw.body, &nm) {
            if !sc.lir_take_pend_c() {
                names.push(nm);
                defs.push(sc.out.clone());
                continue;
            }
            why = "the vector entry calls a function no object defines (an intrinsic the native backend lacks)";
        }
        skips += 1;
        if sc.refused.len() == r0 {
            let fsp = p.modules[en.module as usize].ast.get_ref().at_const(en.node).span;
            sc.refused.push(cbe::Refusal { m: en.module, start: fsp.start, end: fsp.end, why: why });
        }
    }
    cem.lir_absorb(&mut sc);
    for i in 0..sc.refused.len() {
        cem.refused.push(sc.refused[i]);
    }
    for j in 0..sc.stat_items.len() {
        let k = fnv(&sc.stat_items.at(j).sym);
        if cem.stat_seen.contains(&k) {
            continue;
        }
        cem.stat_seen.insert(k);
        let sr = replace(
            sc.stat_items.index_mut(j),
            cbe::StatRef { def: DefId { module: 0, node: NODE_NONE }, ty: TYPE_NONE },
        );
        cem.stat_items.push(sr);
        cem.stat_decls.push_str(
            sc.stat_decls.as_str().slice(cap_pe(&sc.stat_end, j as u32) as usize, sc.stat_end[j] as usize),
        );
        cem.stat_end.push(cem.stat_decls.len() as u32);
    }
    *packs = replace(&mut sc.mg.pack_reqs, Vector::<mbe::WrapReq>::new());
    return skips;
}

fn extern_block_gated(p: &loader::Package, m: ModuleId, items: NodeList, lacking: bool) bool {
    let a = p.modules[m as usize].ast.get_ref();
    let mut fns = false;
    for j in 0..items.len {
        let f = a.list(items)[j as usize];
        if a.at_const(f).kind == NodeKind::NODE_FUNCTION {
            let fs = p.fn_features(m, f);
            if cf::is_empty(fs) || lacking && cf::contains(p.features, fs) {
                return false;
            }
            fns = true;
        }
    }
    return fns;
}

const fn imported_beyond_backends(p: &loader::Package, m: ModuleId) bool {
    let ix = p.idx();
    for x in 0..p.modules.len() {
        let mut imp = false;
        for e in ix.mod_imports[x]..ix.mod_imports[x + 1] {
            imp = imp || ix.imports[e as usize] == m;
        }
        if !imp {
            continue;
        }
        if !p.modules[x].backend {
            return true;
        }
    }
    return false;
}

// Collect all `extern "C"` header imports across live modules, order `#include`s respecting header
// dependencies, and emit matching C extern declarations and ABI `_Static_assert` checks.
fn cemit_extern_includes(
    p: &loader::Package,
    out: &mut String,
    gated: &mut String,
    backed: &mut Set<u64>,
    hdrs: &mut Vector<XHdr>,
) {
    let mut seen = Vector::<String>::new();
    let mut checks = String::new();
    let gen_real = loader::real_path_of(&p.gen_root);
    let mut t_real = gen_real.clone();
    t_real.push_str("/__sc_t");
    let mut toks = Set::<u64>::new();
    let mut mod_x = Vector::<u32>::new();
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let src = p.modules[m].source.as_str();
        let its = a.at_const(a.root).as_data.program.items;
        mod_x.clear();
        for i in 0..its.len {
            let nid = a.list(its)[i as usize];
            if a.at_const(nid).kind != NodeKind::NODE_EXTERN_BLOCK {
                continue;
            }
            let eb = a.at_const(nid).as_data.extern_block;
            if eb.header == NODE_NONE {
                continue;
            }
            for j in 0..eb.items.len {
                let sid = a.list(eb.items)[j as usize];
                if a.at_const(sid).kind == NodeKind::NODE_CONST && a.at_const(sid).as_const_def().is_extern {
                    backed.insert(skey_mix(0, m as u64 << 32 | sid as u64));
                }
            }
            if extern_block_gated(p, m as ModuleId, eb.items, true) {
                continue;
            }
            let gated_block = extern_block_gated(p, m as ModuleId, eb.items, false);
            let mut hchk = String::new();
            header_type_checks(p, m as ModuleId, eb.items, &mut hchk);
            let mut vchk = String::new();
            for j in 0..eb.items.len {
                let fnid = a.list(eb.items)[j as usize];
                if a.at_const(fnid).kind == NodeKind::NODE_FUNCTION {
                    backed.insert(skey_mix(0, m as u64 << 32 | fnid as u64));
                }
            }
            let hs = a.at_const(eb.header).span;
            let s0 = (hs.start + 1) as usize;
            let e0 = (hs.end - 1) as usize;
            if e0 <= s0 {
                continue;
            }
            let htxt = src.slice(s0, e0);
            let mut line = String::new();
            let mut gline = String::new();
            let mut done = false;
            if p.modules[m].file.len() != 0 {
                let fs2 = p.modules[m].file.as_str();
                let mut dend = fs2.len();
                while dend > 0 && fs2.byte_at(dend - 1) != b'/' {
                    dend -= 1;
                }
                let mut rel = String::new();
                if dend != 0 {
                    rel.push_str(fs2.slice(0, dend));
                } else {
                    rel.push_str("./");
                }
                rel.push_str(htxt);
                if let Ok(real) = fs::realpath(&rel) {
                    let abs = real.as_str();
                    line.format_into("#include \"{}\"\n", include_name(abs, &gen_real).as_str());
                    gline.format_into("#include \"{}\"\n", include_name(abs, &t_real).as_str());
                    done = true;
                }
            }
            if !done {
                let local = htxt.byte_at(0) == b'.' || htxt.byte_at(0) == b'/';
                line.push_str(mbe::if_s(local, "#include \"", "#include <"));
                line.push_str(htxt);
                line.push_str(mbe::if_s(local, "\"\n", ">\n"));
                gline.push_string(&line);
            }
            for j in 0..eb.items.len {
                let tid = a.list(eb.items)[j as usize];
                if a.attr_of(tid, AttrKind::ATTR_LAYOUT) != null {
                    let lv = a.attr_value(tid, AttrKind::ATTR_LAYOUT);
                    assert(lv.ok, "the checker folds every '@layout'");
                    let tn = a.at_const(a.at_const(tid).as_data.type_alias.name).as_data.name.text;
                    let mut nm = String::new();
                    extern_c_raw(p, m as ModuleId, tid, &mut nm);
                    let chk = format(
                        "_Static_assert(sizeof({}) == {}u && _Alignof({}) == {}u, \"super-c: '{}' must have {} bytes aligned to {} in C\");\n",
                        nm.as_str(),
                        lv.v,
                        nm.as_str(),
                        lv.w[0],
                        src.slice(tn.start as usize, tn.end as usize),
                        lv.v,
                        lv.w[0],
                    );
                    hchk.push_string(&chk);
                    continue;
                }
                if a.attr_of(tid, AttrKind::ATTR_C_VALUE) == null {
                    continue;
                }
                let av = a.attr_value(tid, AttrKind::ATTR_C_VALUE);
                if av.ok {
                    let tn = a.at_const(a.at_const(tid).as_data.type_alias.name).as_data.name.text;
                    let nm = src.slice(tn.start as usize, tn.end as usize);
                    let chk = format(
                        "_Static_assert(sizeof({}) == {} && _Alignof({}) >= {}, \"@value of {}\");\n",
                        nm,
                        av.v,
                        nm,
                        av.w[0],
                        nm,
                    );
                    vchk.push_string(&chk);
                }
            }
            if !gated_block && !p.extern_header_scoped(m as ModuleId, nid) {
                checks.push_string(&vchk);
                checks.push_string(&hchk);
                let mut dup = false;
                for k in 0..seen.len() {
                    dup = dup || seen.at(k).as_str() == line.as_str();
                }
                if !dup {
                    out.push_string(&line);
                    seen.push(line);
                }
                continue;
            }
            if !gated_block {
                let mut x = hdrs.len();
                for k in 0..hdrs.len() {
                    if hdrs[k].line.as_str() == gline.as_str() {
                        x = k;
                        break;
                    }
                }
                if x == hdrs.len() {
                    hdrs.push(XHdr { line: gline });
                }
                let h = hdrs.index_mut(x);
                for k in 0..mod_x.len() {
                    if mod_x[k] as usize != x && !h.pre.contains(&mod_x[k]) {
                        h.pre.push(mod_x[k]);
                    }
                }
                if !mod_x.contains(&(x as u32)) {
                    mod_x.push(x as u32);
                }
                h.checks.push_string(&vchk);
                h.checks.push_string(&hchk);
                extern_block_aliases(p, m as ModuleId, eb.items, &mut toks, &mut h.names, &mut h.defs);
                continue;
            }
            line.push_string(&vchk);
            gline.push_string(&vchk);
            line.push_string(&hchk);
            gline.push_string(&hchk);
            let mut dup = false;
            for k in 0..seen.len() {
                if seen.at(k).as_str() == line.as_str() {
                    dup = true;
                    break;
                }
            }
            if !dup {
                gated.push_string(&gline);
                if imported_beyond_backends(p, m as ModuleId) {
                    out.push_string(&line);
                }
                seen.push(line);
            }
        }
    }
    out.push_string(&checks);
    let nh = hdrs.len();
    let mut rank = Vector::<u32>::new();
    let mut at = Vector::<u32>::new();
    for _i in 0..nh {
        rank.push(nh as u32);
    }
    for _t in 0..nh {
        let mut c = nh;
        let mut f = nh;
        for i in 0..nh {
            if rank[i] as usize != nh {
                continue;
            }
            f = pick(f == nh, i, f);
            let mut ready = true;
            for k in 0..hdrs[i].pre.len() {
                ready = ready && rank[hdrs[i].pre[k] as usize] as usize != nh;
            }
            if ready {
                c = i;
                break;
            }
        }
        c = pick(c == nh, f, c);
        rank.set(c, at.len() as u32);
        at.push(c as u32);
    }
    let mut slot = Vector::<u32>::new();
    let mut cur = Vector::<u32>::new();
    for i in 0..nh {
        slot.push(i as u32);
        cur.push(i as u32);
    }
    for t in 0..nh {
        let o = at[t];
        let s = slot[o as usize];
        hdrs.swap(t, s as usize);
        let ot = cur[t];
        cur.set(s as usize, ot);
        slot.set(ot as usize, s);
        cur.set(t, o);
        slot.set(o as usize, t as u32);
    }
    for t in 0..nh {
        let h = hdrs.index_mut(t);
        let mut j: usize = 0;
        for k in 0..h.pre.len() {
            let r = rank[h.pre[k] as usize];
            if r as usize < t {
                h.pre.set(j, r);
                j += 1;
            }
        }
        h.pre.truncate(j);
    }
}

fn extern_block_aliases(
    p: &loader::Package,
    m: ModuleId,
    items: NodeList,
    toks: &mut Set<u64>,
    names: &mut Vector<String>,
    defs: &mut String,
) {
    let a = p.modules[m as usize].ast.get_ref();
    let src = p.modules[m as usize].source.as_str();
    let mut c = String::new();
    for j in 0..items.len {
        let id = a.list(items)[j as usize];
        let k = a.at_const(id).kind;
        c.clear();
        if k == NodeKind::NODE_FUNCTION || k == NodeKind::NODE_CONST && a.at_const(id).as_const_def().is_extern && !a.at_const(
            id,
        ).as_const_def().c_macro {
            let mut pin = a.attr_ref(id, AttrKind::ATTR_IMPORT);
            if pin.is_none() {
                pin = a.attr_ref(id, AttrKind::ATTR_EXPORT);
            }
            switch pin {
                Some(pa) => {
                    c.push_str(src.slice(pa.str_span.start as usize, pa.str_span.end as usize));
                },
                None => {
                    let nm = if k == NodeKind::NODE_FUNCTION {
                        a.ext_name(id)
                    } else {
                        a.at_const(id).as_data.const_def.name
                    };
                    let ns = a.at_const(nm).as_data.name.text;
                    let txt = src.slice(ns.start as usize, ns.end as usize);
                    c.push_str(txt);
                    if mbe::c_keyword(txt) {
                        c.push_str("_");
                    }
                },
            }
        } else if k == NodeKind::NODE_STRUCT || k == NodeKind::NODE_ENUM || k == NodeKind::NODE_TYPE_ALIAS {
            extern_c_raw(p, m, id, &mut c);
        } else {
            continue;
        }
        x_define(&c, toks, names, defs);
        if k == NodeKind::NODE_ENUM {
            let ms = a.ext(id).aggregate.members;
            for v in 0..ms.len {
                let vid = a.list(ms)[v as usize];
                let vs = a.at_const(a.at_const(vid).as_data.variant.name).as_data.name.text;
                x_define(src.slice(vs.start as usize, vs.end as usize), toks, names, defs);
            }
        }
    }
}

fn x_define(c: str, toks: &mut Set<u64>, names: &mut Vector<String>, defs: &mut String) {
    let mut t = String::new();
    mbe::x_token(c, &mut t);
    let h = fnv(&t);
    if !toks.contains(&h) {
        toks.insert(h);
        defs.format_into("#define {} {}\n", t.as_str(), c);
        names.push(t);
    }
}

fn header_field_check(p: &loader::Package, m: ModuleId, t0: TypeId, e0: str, cond: &mut String, desc: &mut String) {
    let a = p.modules[m as usize].ast.get_ref();
    let mut t = t0;
    let mut e = String::from_str(e0);
    for _ in 0..64 {
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            let n = y.as_data.arr.len as u64;
            if n == 0 {
                desc.push_str("a flexible array, each element ");
            } else {
                cond.format_into("sizeof({}) == {} * sizeof(({})[0]) && ", e.as_str(), n, e.as_str());
                desc.format_into("an array of {} elements, each ", n);
            }
            e = format("({})[0]", e.as_str());
            t = y.as_data.arr.elem;
            continue;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_FUNCTION {
            cond.format_into(
                "sizeof({}) == sizeof(void *) && _Generic({}, _Bool: 0, char: 0, signed char: 0, unsigned char: 0, short: 0, unsigned short: 0, int: 0, unsigned int: 0, long: 0, unsigned long: 0, long long: 0, unsigned long long: 0, float: 0, double: 0, long double: 0, default: 1)",
                e.as_str(),
                e.as_str(),
            );
            desc.push_str("a pointer");
            return;
        }
        if y.kind == TypeKind::TYPE_OPAQUE || y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            let mut nm = String::new();
            extern_c_name(p, y.module, y.as_data.decl, &mut nm);
            cond.format_into("_Generic({}, {}: 1, default: 0)", e.as_str(), nm.as_str());
            desc.push_str("a '");
            extern_c_raw(p, y.module, y.as_data.decl, desc);
            desc.push_str("'");
            return;
        }
        assert(y.kind == TypeKind::TYPE_BUILTIN, "the checker admits only C field types in a header type");
        let b = y.builtin();
        let signed = b == BuiltinType::BT_I8 || b == BuiltinType::BT_I16 || b == BuiltinType::BT_I32 || b == BuiltinType::BT_I64 || b == BuiltinType::BT_ISIZE;
        let unsigned = b == BuiltinType::BT_U8 || b == BuiltinType::BT_U16 || b == BuiltinType::BT_U32 || b == BuiltinType::BT_U64 || b == BuiltinType::BT_USIZE;
        if signed || unsigned {
            let w = if b == BuiltinType::BT_I8 || b == BuiltinType::BT_U8 {
                "1"
            } else if b == BuiltinType::BT_I16 || b == BuiltinType::BT_U16 {
                "2"
            } else if b == BuiltinType::BT_I32 || b == BuiltinType::BT_U32 {
                "4"
            } else if b == BuiltinType::BT_I64 || b == BuiltinType::BT_U64 {
                "8"
            } else {
                "sizeof(void *)"
            };
            cond.format_into(
                "sizeof({}) == {} && _Generic({}, {}, default: 0)",
                e.as_str(),
                w,
                e.as_str(),
                mbe::if_s(
                    signed,
                    "signed char: 1, short: 1, int: 1, long: 1, long long: 1",
                    "char: 1, unsigned char: 1, unsigned short: 1, unsigned int: 1, unsigned long: 1, unsigned long long: 1",
                ),
            );
            desc.push_str(mbe::if_s(signed, "a signed integer of ", "an unsigned integer of "));
            desc.push_str(
                if w.len() != 1 {
                    "pointer size"
                } else if w == "1" {
                    "1 byte"
                } else {
                    w
                },
            );
            if w.len() == 1 && w != "1" {
                desc.push_str(" bytes");
            }
            return;
        }
        let c = if b == BuiltinType::BT_BOOL {
            "_Bool"
        } else if b == BuiltinType::BT_CHAR {
            "char: 1, signed char: 1, unsigned char"
        } else if b == BuiltinType::BT_F32 {
            "float"
        } else if b == BuiltinType::BT_F64 {
            "double"
        } else if b == BuiltinType::BT_C32 {
            "float _Complex"
        } else {
            assert(b == BuiltinType::BT_C64, "the checker admits only C field types in a header type");
            "double _Complex"
        };
        cond.format_into("_Generic({}, {}: 1, default: 0)", e.as_str(), c);
        desc.push_str(
            if b == BuiltinType::BT_CHAR {
                "a char"
            } else {
                c
            },
        );
        return;
    }
    assert(false, "a header type's field nests arrays at most 64 levels deep");
}

fn header_const_check(p: &loader::Package, m: ModuleId, cid: NodeId, out: &mut String) {
    let a = p.modules[m as usize].ast.get_ref();
    let src = p.modules[m as usize].source.as_str();
    let ns = a.at_const(a.at_const(cid).as_data.const_def.name).as_data.name.text;
    let name = src.slice(ns.start as usize, ns.end as usize);
    let cname = switch a.attr_ref(cid, AttrKind::ATTR_IMPORT) {
        Some(pin) => src.slice(pin.str_span.start as usize, pin.str_span.end as usize),
        None => name,
    };
    let v = unsafe (*(p.cir as *mut iri::Interp)).eval_const_in(m, cid);
    assert(v.kind == iri::IV_INT || v.kind == iri::IV_BOOL, "the checker folds every constant of an extern block");
    let mut lit = String::new();
    if v.kind == iri::IV_BOOL {
        lit.push_i64(v.i);
    } else if v.i < 0 && !bt_is_unsigned(p.module_ast_const(v.tm).type_at(v.ty).builtin()) {
        if v.i as u64 == 0x8000000000000000u64 {
            lit.push_str("(-9223372036854775807LL - 1)");
        } else {
            lit.format_into("({}LL)", v.i);
        }
    } else {
        lit.format_into("{}ULL", v.i as u64);
    }
    let mut shown = String::new();
    if v.kind != iri::IV_BOOL && lit.as_str().ends_with("ULL") {
        shown.push_u64(v.i as u64);
    } else {
        shown.push_i64(v.i);
    }
    out.format_into(
        "_Static_assert(({}) == {}, \"super-c: constant '{}' must be {} in C\");\n",
        cname,
        lit.as_str(),
        name,
        shown.as_str(),
    );
}

fn header_type_checks(p: &loader::Package, m: ModuleId, items: NodeList, out: &mut String) {
    let a = p.modules[m as usize].ast.get_ref();
    let src = p.modules[m as usize].source.as_str();
    let mut svc = lay::Svc::new(p);
    for j in 0..items.len {
        let sid = a.list(items)[j as usize];
        let sk = a.at_const(sid).kind;
        if sk == NodeKind::NODE_CONST && a.at_const(sid).as_const_def().c_macro {
            header_const_check(p, m, sid, out);
            continue;
        }
        if sk != NodeKind::NODE_STRUCT && sk != NodeKind::NODE_ENUM {
            continue;
        }
        let agg = a.ext_agg(sid);
        let ns = a.at_const(agg.name).as_data.name.text;
        let sname = src.slice(ns.start as usize, ns.end as usize);
        let mut ct = String::new();
        extern_c_raw(p, m, sid, &mut ct);
        out.format_into(
            "_Static_assert(sizeof({}) != 0, \"super-c: '{}' must be a complete C type\");\n",
            ct.as_str(),
            sname,
        );
        if sk == NodeKind::NODE_ENUM {
            let it = p.cir as *mut iri::Interp;
            let mut cur: i64 = -1;
            for k in 0..agg.members.len {
                let vid = a.list(agg.members)[k as usize];
                let ok = unsafe (*it).discr(m, vid, cur, &mut cur);
                assert(ok, "the checker folds every enumerator of an extern block");
                let mut cn = String::new();
                let vs = a.at_const(a.at_const(vid).as_data.variant.name).as_data.name.text;
                cn.push_str(src.slice(vs.start as usize, vs.end as usize));
                mbe::x_alias(p, DefId { module: m, node: sid }, &mut cn, 0);
                out.format_into(
                    "_Static_assert(({}) == {}, \"super-c: '{}::{}' must be {} in C: declare every enumerator of the header's type, in its order\");\n",
                    cn.as_str(),
                    cur,
                    sname,
                    src.slice(vs.start as usize, vs.end as usize),
                    cur,
                );
            }
            continue;
        }
        let l = svc.decl_layout(m, sid);
        assert(l.ok, "the checker lays out every header struct and union");
        out.format_into(
            "_Static_assert(sizeof({}) == {}u && _Alignof({}) == {}u, \"super-c: '{}' must have {} bytes aligned to {} in C: declare every member of the header's type, in its order\");\n",
            ct.as_str(),
            l.size,
            ct.as_str(),
            l.align,
            sname,
            l.size,
            l.align,
        );
        for k in 0..agg.members.len {
            let fid = a.list(agg.members)[k as usize];
            if a.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let fs = a.at_const(a.at_const(fid).as_data.field.name).as_data.name.text;
            let fname = src.slice(fs.start as usize, fs.end as usize);
            let mut cf = String::new();
            switch a.attr_ref(fid, AttrKind::ATTR_IMPORT) {
                Some(pin) => {
                    cf.push_str(src.slice(pin.str_span.start as usize, pin.str_span.end as usize));
                },
                None => {
                    cf.push_str(fname);
                    if mbe::escaped_stem(fname, |w: str| mbe::c_keyword(w) || mbe::c_std_macro(w)) {
                        cf.push_str("_");
                    }
                },
            }
            let e = format("(({} *)0)->{}", ct.as_str(), cf.as_str());
            let mut cond = String::new();
            let mut desc = String::new();
            header_field_check(p, m, a.member_ty(fid), &e, &mut cond, &mut desc);
            out.format_into(
                "_Static_assert({}, \"super-c: field '{}.{}' must be {} in C\");\n",
                cond.as_str(),
                sname,
                fname,
                desc.as_str(),
            );
            let off = svc.decl_field_offset(m, sid, fid);
            assert(off >= 0, "a laid-out header struct has every field's offset");
            out.format_into(
                "_Static_assert(offsetof({}, {}) == {}u, \"super-c: field '{}.{}' must sit at byte {} in C: declare every member of the header's type, in its order\");\n",
                ct.as_str(),
                cf.as_str(),
                off,
                sname,
                fname,
                off,
            );
        }
    }
}
