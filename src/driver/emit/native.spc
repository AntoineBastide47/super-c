// LIR optimization stage, constant-time object compilation, native C header facts,
// content-keyed native object planning/caching, and native registry / SIMD level init.
import driver::emit::core as *;
import link::util as lku;
import stdio;
import stdlib;
import std::platform::fs;
import std::platform::batch_fs as bfs;
import std::platform::process;
import driver::stats as bst;
import ast::ast as *;
import ast::facts as facts;
import module::loader as loader;
import target::table as tgt;
import std::parallel::runtime as prt;
import std::parallel::sync as psync;
import std::parallel::thread as pthread;
import std::parallel::channel as pchan;
import utils::persist as persist;
import ir::interp as iri;
import ir::layout as lay;
import ir::cpu_features as cf;
import emit::cemit as cbe;
import lir::lower as lw;
import lir::ir as lir_ir;
import lir::config as lcfg;
import lir::chash as ch;
import lir::print as lprint;
import lir::parse as lparse;
import lir::opt as lopt;
import lir::run as lrun;
import lir::hold as lhold;
import lir::ocache as oc;
import codegen::reggraph as rgraph;
import target::native as nat;
import bindgen::bindgen as bg;
import bindgen::ctarget as ct;
import build_system::manifest as bman;
import build_system::objcache as ocache;
import std::compress::lz4::block as lz4;
import emit::mangle as mbe;
import emit::simd_plan as sp;
import utils::errors as diag;
import driver::tuc as tuc;
import driver::sched as sch;
import driver::util as *;
import driver::extc as *;
import driver::test as *;
import utils::diag_codes as dc;
import utils::par as par;
import build_system::ext as ext;

extern "C" {
    fn memchr(s: *const void, c: i32, n: usize) *mut void;
}

fn ct_object(p: &loader::Package, pk: &mut lir_ir::Package, out: &mut Vector<u8>) bool {
    let mut funcs = Vector::<u32>::new();
    for s in 0..pk.syms.len() {
        let y = pk.syms[s];
        if y.kind != lir_ir::SK_FUNC {
            continue;
        }
        pk.syms.index_mut(s).used = true;
        if y.def != lir_ir::NONE && pk.bodies[y.def as usize].ct {
            funcs.push(s as u32);
        }
    }
    if funcs.len() == 0 {
        return true;
    }
    let mut why = String::new();
    if nat::prepare(pk, p.build_target, p.arch, &mut why) && nat::object(
        pk,
        p.build_target,
        p.arch,
        funcs[0..funcs.len()],
        [],
        "",
        out,
        &mut why,
    ) {
        return true;
    }
    eprint(
        "error: '--emit-c' cannot compile the '@constant_time' functions for this target ({}): their code comes from the native backend, never from a C compiler\n",
        why.as_str(),
    );
    return false;
}

// Lower emitted C/Core IR units through LIR, run LIR optimization passes, and either emit native
// object files via `native_plan` or feed back post-optimization summaries and WASM artifacts.
pub(module) fn lir_stage(p: &mut loader::Package, o: &mut CemitOut) {
    let mut tuc = replace(&mut o.tuc, Option::<tuc::Tuc>::None).unwrap();
    let mut held = replace(&mut o.held, Vector::<Option<lhold::Rec>>::new());
    let mut nks = Vector::<u64>::new();
    let mut img_ok = false;
    let mut img_done = false;
    if tuc.on {
        let base = nat_base(p);
        for m in 0..p.modules.len() {
            nks.push(tuc.keys[m] ^ base);
        }
    }
    let is_wasm = switch tgt::target_of(p.build_target, p.arch) {
        Some(r) => r.obj == tgt::OBJ_WASM,
        None => false,
    };
    if (p.cg & bman::CG_BLOCK_COUNTS) != 0 && p.ok {
        if !p.native || is_wasm || p.rt_counts < 0 || o.lir.is_none() {
            eprintln("error: -fblock-counts needs a native build with std's `rt/counts.spc`");
            p.ok = false;
        } else {
            let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
            let km = p.rt_counts as usize;
            l.deref_mut().count_registry(km as u32, &p.modules.at(km).file);
            o.lir = Some(l);
        }
    }
    if (p.cg & bman::CG_BRANCH_HINTS) != 0 && p.ok {
        if !p.native || is_wasm || p.rt_branch_hints < 0 || o.lir.is_none() {
            eprintln("error: -fbranch-hint-check needs a native build with std's `rt/branch_hints.spc`");
            p.ok = false;
        } else {
            let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
            let bm = p.rt_branch_hints as usize;
            l.deref_mut().branch_hint_registry(bm as u32, &p.modules.at(bm).file);
            o.lir = Some(l);
        }
    }
    if (p.cg & bman::CG_SAMPLE_PROFILE) != 0 && p.ok {
        if !p.native || is_wasm || p.rt_sampler < 0 || o.lir.is_none() {
            eprintln("error: -fsample-profile needs a native build with std's `rt/sampler.spc`");
            p.ok = false;
        }
    }
    if p.lir_opt && p.ok && o.lir.is_some() {
        let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
        if stdlib::env_is("SC_LIR_EVAL", "both") && o.refused.len() == 0 && cbe::lir_requested(p) {
            if !l.deref_mut().check_all(p) {
                p.ok = false;
            }
        }
        let mut sealed = Vector::<bool>::with_capacity(p.modules.len());
        let mut unit_open = Vector::<bool>::with_capacity(p.modules.len());
        for m in 0..p.modules.len() {
            sealed.push(o.asm_has[m]);
            unit_open.push(
                if m < o.unit_open.len() {
                    o.unit_open[m]
                } else {
                    true
                },
            );
        }
        for k in 0..l.conly.len() {
            let u = l.conly[k] as usize;
            if u < unit_open.len() {
                unit_open.set(u, true);
            }
        }
        if l.prof_bad {
            eprintln(
                "error: cannot read the profile '{}' (SC_PROFILE_USE)",
                stdlib::get_env("SC_PROFILE_USE").unwrap_or(String::new()).as_str(),
            );
            p.ok = false;
        }
        let mut prof = replace(&mut l.deref_mut().prof, Map::<u64, Vector<u64>>::new());
        l.deref_mut().release_scratch();
        let pkg = &mut l.deref_mut().pkg;
        pkg.unit_open = unit_open;
        for m in 0..held.len() {
            if let Some(h) = held.at(m) {
                lhold::add_free(pkg, h);
            }
        }
        for m in 0..held.len() {
            if let Some(h) = held.at(m) {
                lhold::add(pkg, m as u32, h);
            }
        }
        held = Vector::<Option<lhold::Rec>>::new();
        let whole = !p.lib_build || p.lib_exports_c;
        let whole_exe = whole && p.native && o.refused.len() == 0 && o.skips == 0;
        if whole_exe {
            lcfg::mark_pkg_internal(pkg, &sealed);
        }
        if prof.len() != 0 {
            let _ = lrun::profile_use(pkg, &prof);
        }
        prof = Map::<u64, Vector<u64>>::new();
        let mut dead_own = Vector::<bool>::new();
        {
            let mut r = lrun::Run::new(
                pkg,
                &sealed,
                lopt::Config {
                    inline: lcfg::inline_budget(p.arch, p.opt, p.cg),
                    loops: lcfg::loop_budgets(p.build_target, p.arch, p.opt, p.cg),
                    jobs: p.jobs,
                },
            );
            if p.opt_rep != null {
                r.set_opt_report(p.opt_rep);
            }
            if tuc.on {
                r.use_cache(&tuc.opt, ch::splitmix(nat_base(p) ^ tuc_id()));
            }
            {
                let mut g = sch::Jobs::from_edges(r.order.len(), &r.edges, replace(&mut r.order, Vector::<u32>::new()));
                r.drop_edges();
                g.level.reserve(g.n);
                for j in 0..g.n {
                    g.cost.set(j, r.cost(j as u32));
                    g.level.push(r.level[j]);
                }
                g.sort_cost = true;
                g.pause_rank = &r.fin_waiters;
                sch::run_jobs_workers(&mut g, p.jobs, lrun::job_w, &mut r, null);
            }
            r.finish(pkg);
            if whole_exe {
                dead_own = lopt::find_dead_own_internal(pkg, r.finals_ref(), cbe::lir_requested(p));
            }
            if tuc.on && stdlib::getenv("SC_NATIVE_STATS") != null {
                let (nj, nr) = r.reuse();
                eprint("optimizer: {} bodies, {} of them reused\n", nj, nr);
            }
            if tuc.on {
                img_done = true;
                let n = p.modules.len();
                let mut w_sync = Option::<persist::Writer>::None;
                let mut img_tx = Option::<pchan::Sender<tuc::ImgBatch>>::None;
                if p.jobs == 1 {
                    w_sync = tuc::image_begin(&mut tuc);
                } else {
                    let (tx, bg) = tuc::image_async_begin(&mut tuc, &nks);
                    img_tx = Some(tx);
                    o.tuc_bg = bg;
                }
                if w_sync.is_some() || img_tx.is_some() {
                    let mut want = Vector::<bool>::with_capacity(n);
                    for m in 0..n {
                        want.push(!tuc.hit[m]);
                    }
                    let us = lhold::units(pkg, &want);
                    let win = if p.jobs == 1 {
                        1
                    } else {
                        2 * prt::worker_count()
                    };
                    let mut batch = Vector::<u32>::with_capacity(win);
                    let mut recs = Vector::<String>::new();
                    let mut m0: usize = 0;
                    while m0 < n {
                        batch.truncate(0);
                        let mut m1 = m0;
                        while m1 < n && batch.len() < win {
                            if !tuc.hit[m1] {
                                batch.push(m1 as u32);
                            }
                            m1 += 1;
                        }
                        lhold::records(pkg, &mut r, &us, &dead_own, &batch, &mut recs, p.jobs);
                        if let Some(w) = &mut w_sync {
                            let mut b: usize = 0;
                            for m in m0..m1 {
                                if tuc.hit[m] {
                                    tuc::held_old(&tuc, w, m, nks[m]);
                                    continue;
                                }
                                let rec = recs.at(b).as_str();
                                b += 1;
                                tuc::held_head(&tuc, w, m, nks[m], rec.len());
                                w.bytes(rec.ptr(), rec.len());
                            }
                        } else if let Some(tx) = &img_tx {
                            let _ = tx.send(
                                tuc::ImgBatch { m0: m0, m1: m1, recs: replace(&mut recs, Vector::<String>::new()) },
                            );
                        }
                        m0 = m1;
                    }
                    if let Some(mut w) = w_sync {
                        img_ok = w.finish();
                    }
                    if let Some(tx) = img_tx {
                        tx.close();
                    }
                }
            }
            if let Some(mut oc_box) = r.take_oc() {
                if p.jobs == 1 {
                    oc_box.deref_mut().commit();
                } else {
                    o.oc_bg = tuc::BgFlush::from(
                        pthread::spawn(
                            fn() bool {
                                oc_box.deref_mut().commit();
                                return true;
                            },
                        ),
                    );
                }
            }
        }
        lopt::detach_own_internal(pkg, &dead_own);
        dead_own = Vector::<bool>::new();
        let mut held_ref = Vector::<bool>::new();
        if whole_exe {
            held_ref.resize_default(pkg.syms.len());
            for q in 0..pkg.held.emit_refs.len() {
                held_ref[pkg.held.emit_refs[q] as usize] = true;
            }
            for q in 0..pkg.held.emit_data_refs.len() {
                held_ref[pkg.held.emit_data_refs[q] as usize] = true;
            }
            for q in 0..pkg.held.pm_calls.len() {
                held_ref[pkg.held.pm_calls[q] as usize] = true;
            }
            if pkg.held.data != lir_ir::NONE {
                for d in pkg.held.data as usize..pkg.held.data_end as usize {
                    let dd = pkg.data[d];
                    for q in dd.relocs..dd.relocs + dd.nrelocs {
                        held_ref[pkg.relocs[q as usize].sym as usize] = true;
                    }
                }
            }
        }
        pkg.drop_held();
        let mut has_asm = false;
        for m in 0..sealed.len() {
            has_asm = has_asm || sealed[m];
        }
        let cut = if whole && !has_asm {
            pkg.trim_tables()
        } else {
            0
        };
        if stdlib::getenv("SC_NATIVE_STATS") != null {
            eprint("dyn tables: {} method words cleared\n", cut);
        }
        if whole_exe {
            lopt::internalize_and_prune(pkg, &held_ref, cbe::lir_requested(p));
        }
        lopt::outline_cold_jobs(pkg, p.jobs);
        let mut owner = pkg.body_owners();
        let old_ns = pkg.syms.len();
        lopt::outline_cold_args_jobs_with_owners(pkg, p.jobs, &owner);
        if whole_exe {
            if owner.len() < pkg.bodies.len() {
                let old_nb = owner.len();
                owner.reserve(pkg.bodies.len() - old_nb);
                for _ in old_nb..pkg.bodies.len() {
                    owner.push(lir_ir::NONE);
                }
                for s in old_ns..pkg.syms.len() {
                    let y = pkg.syms[s];
                    if y.kind == lir_ir::SK_FUNC && y.def != lir_ir::NONE {
                        owner.set(y.def as usize, s as u32);
                    }
                }
            }
            lopt::merge_funcs_jobs_with_owners(pkg, &held_ref, cbe::lir_requested(p), p.jobs, &owner);
        }
        held_ref = Vector::<bool>::new();
        owner = Vector::<u32>::new();
        lrun::compact_bodies(pkg, p.jobs);
        o.lir = Some(l);
    } else if o.lir.is_some() {
        let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let pkg = &mut l.deref_mut().pkg;
        for k in 0..pkg.bodies.len() {
            let _ = lopt::strip_assumes(&mut pkg.bodies[k]);
        }
        o.lir = Some(l);
    }
    if tuc.on && !img_done {
        let n = p.modules.len();
        let mut recs = Vector::<String>::new();
        if !p.lir_opt && o.lir.is_some() {
            let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
            let pkg = &mut l.deref_mut().pkg;
            let mut want = Vector::<bool>::with_capacity(n);
            for m in 0..n {
                want.push(!tuc.hit[m]);
                if tuc.hit[m] {
                    lhold::add_defs(pkg, m as u32, tuc::held_of(&tuc, m, nks[m]));
                }
            }
            if (!p.lib_build || p.lib_exports_c) && p.native && o.refused.len() == 0 && o.skips == 0 {
                lcfg::mark_pkg_internal(pkg, &o.asm_has);
            }
            lhold::defs(pkg, &want, &mut recs);
            o.lir = Some(l);
        }
        if p.jobs == 1 {
            if let Some(mut w) = tuc::image_begin(&mut tuc) {
                for m in 0..n {
                    if tuc.hit[m] || recs.len() == 0 {
                        tuc::held_old(&tuc, &mut w, m, nks[m]);
                        continue;
                    }
                    tuc::held_head(&tuc, &mut w, m, nks[m], recs.at(m).len());
                    w.bytes(recs.at(m).as_str().ptr(), recs.at(m).len());
                }
                img_ok = w.finish();
            }
        } else {
            o.tuc_bg = tuc::image_write_async(&mut tuc, &nks, recs);
        }
    }
    if tuc.on {
        o.tuc_ok = img_ok;
        o.tuc_path = replace(&mut tuc.path, String::new());
        o.tuc_keys = replace(&mut tuc.keys, Vector::<u64>::new());
        o.tuc_hit = replace(&mut tuc.hit, Vector::<bool>::new());
    }
    if !p.lir_opt && !tuc.on && p.ok && o.lir.is_some() && (!p.lib_build || p.lib_exports_c) && p.native && o.refused.len() == 0 && o.skips == 0 {
        let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
        lcfg::mark_pkg_internal(&mut l.deref_mut().pkg, &o.asm_has);
        o.lir = Some(l);
    }
    if o.lir.is_some() && p.ok {
        let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
        if !l.deref_mut().ct_check(p) {
            p.ok = false;
        }
        o.lir = Some(l);
    }
    if o.lir.is_some() && p.ok && o.refused.len() == 0 && cbe::lir_requested(p) {
        let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
        if !l.deref_mut().check_all(p) {
            p.ok = false;
        }
        let tp = stdlib::get_env("SC_LIR_TEXT");
        if tp.is_some() || p.lir_out != null {
            let mut text = String::new();
            lprint::print_package(&l.deref().pkg, &mut text);
            if let Some(path) = &tp {
                let _ = write_file(path.as_str(), &text);
            }
            if p.lir_out != null {
                unsafe *p.lir_out = text;
            }
        }
        if p.ok && ext::reads_ir() && !ext::run_stage(ext::STAGE_AFTER_IR, p, &mut l.deref_mut().pkg) {
            p.ok = false;
        }
        o.lir = Some(l);
    }
    if !p.native {
        if o.lir.is_some() && p.ok {
            let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
            if !ct_object(p, &mut l.deref_mut().pkg, &mut o.ct_obj) {
                p.ok = false;
            }
        }
        o.lir = None;
    }
    if unsafe TS_ON {
        ty_stats_report(p);
    }
    let dumpp = stdlib::get_env("SC_TYPE_TABLE");
    if dumpp.is_some() {
        let mut txt = String::new();
        p.type_table_dump(&mut txt);
        let path = dumpp.unwrap();
        let f = stdio::fopen(&path, "wb");
        if f != null {
            unsafe stdio::fwrite(txt.as_ptr(), 1, txt.len(), f);
            unsafe stdio::fclose(f);
        }
    }
    Global::trim();
    bst::mark(bst::B_RENDER);
    ts_phase("render");
}

pub(module) fn lir_lines(p: &mut loader::Package) {
    p.lines.truncate(0);
    for m in 0..p.modules.len() {
        let src = p.modules[m].source.as_str();
        let mut ls = Vector::<u32>::with_capacity(src.len() / 32 + 1);
        ls.push(0);
        let mut at: usize = 0;
        for _ in 0..src.len() {
            let f = (unsafe memchr(src.ptr() + at, b'\n', src.len() - at)) as *const u8;
            if f == null {
                break;
            }
            at = f as usize - src.ptr() as usize + 1;
            ls.push(at as u32);
        }
        p.lines.push(ls);
    }
}

// Query the target C compiler/headers for concrete ABI facts (integer constants, function signatures,
// struct/enum layouts, and sizes) needed by native codegen when lowering `extern "C"` declarations.
pub(module) fn native_header_facts(p: &mut loader::Package) {
    let intr = tgt::isa(p.arch).intrinsics;
    let mut heads = Map::<String, u32>::new();
    let mut hincs = Vector::<String>::new();
    let mut intr_keys = Vector::<u64>::new();
    let mut names = Vector::<Vector<String>>::new();
    let mut keys = Vector::<Vector<u64>>::new();
    let mut nsp = Vector::<Vector<String>>::new();
    let mut fnames = Vector::<Vector<String>>::new();
    let mut fkeys = Vector::<Vector<u64>>::new();
    let mut fsp = Vector::<Vector<String>>::new();
    let mut tnames = Vector::<Vector<String>>::new();
    let mut tkeys = Vector::<Vector<u64>>::new();
    let mut tsp = Vector::<Vector<String>>::new();
    let mut texp = Vector::<Vector<(bool, u64)>>::new();
    let mut anames = Vector::<Vector<String>>::new();
    let mut akeys = Vector::<Vector<u64>>::new();
    let mut asp = Vector::<Vector<String>>::new();
    let mut snames = Vector::<Vector<String>>::new();
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let src = p.modules[m].source.as_str();
        let its = a.at_const(a.root).as_data.program.items;
        let mut inc = String::new();
        for i in 0..its.len {
            let nid = a.list(its)[i as usize];
            let htxt = block_header(a, src, nid);
            if htxt.len() != 0 {
                let line = format("#include {}\n", include_operand(p, m, htxt).as_str());
                if !inc.as_str().contains(&line) {
                    inc.push_string(&line);
                }
            }
        }
        if inc.len() == 0 {
            continue;
        }
        let hi = (switch heads.get(&inc) {
            Some(k) => *k,
            None => {
                let k = hincs.len() as u32;
                heads.insert(inc.clone(), k);
                hincs.push(inc);
                names.push(Vector::<String>::new());
                keys.push(Vector::<u64>::new());
                nsp.push(Vector::<String>::new());
                fnames.push(Vector::<String>::new());
                fkeys.push(Vector::<u64>::new());
                fsp.push(Vector::<String>::new());
                tnames.push(Vector::<String>::new());
                tkeys.push(Vector::<u64>::new());
                tsp.push(Vector::<String>::new());
                texp.push(Vector::<(bool, u64)>::new());
                anames.push(Vector::<String>::new());
                akeys.push(Vector::<u64>::new());
                asp.push(Vector::<String>::new());
                snames.push(Vector::<String>::new());
                k
            },
        }) as usize;
        for i in 0..its.len {
            let nid = a.list(its)[i as usize];
            let htxt = block_header(a, src, nid);
            if htxt.len() == 0 {
                continue;
            }
            let spell = format("\"{}\"", htxt);
            let eb = a.at_const(nid).as_data.extern_block;
            let intrinsics = word_in(intr, htxt);
            for j in 0..eb.items.len {
                let sid = a.list(eb.items)[j as usize];
                let sn = a.at_const(sid);
                let key = m as u64 << 32 | sid as u64;
                if sn.kind == NodeKind::NODE_FUNCTION && intrinsics {
                    intr_keys.push(key);
                    continue;
                }
                if sn.kind == NodeKind::NODE_FUNCTION {
                    let fd = a.ext(sid).function;
                    fnames.index_mut(hi).push(c_item_name(a, src, sid, fd.name));
                    fkeys.index_mut(hi).push(key);
                    fsp.index_mut(hi).push(spell.clone());
                    for q in 0..fd.params.len {
                        let pid = a.list(fd.params)[q as usize];
                        let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
                        if pt != TYPE_NONE {
                            sc_shape_names(p, m as ModuleId, pt, snames.index_mut(hi));
                        }
                    }
                    for q in 0..fd.returns.len {
                        let rt = a.type_of(a.list(fd.returns)[q as usize]);
                        if rt != TYPE_NONE {
                            sc_shape_names(p, m as ModuleId, rt, snames.index_mut(hi));
                        }
                    }
                    continue;
                }
                if sn.kind == NodeKind::NODE_TYPE_ALIAS && sn.as_data.type_alias.ty == NODE_NONE && (a.attr_of(
                    sid,
                    AttrKind::ATTR_LAYOUT,
                ) != null || a.attr_of(sid, AttrKind::ATTR_C_VALUE) != null) {
                    let ts = a.at_const(sn.as_data.type_alias.name).as_data.name.text;
                    tnames.index_mut(hi).push(String::from_str(src.slice(ts.start as usize, ts.end as usize)));
                    tkeys.index_mut(hi).push(key);
                    tsp.index_mut(hi).push(spell.clone());
                    let exact = a.attr_of(sid, AttrKind::ATTR_LAYOUT) != null;
                    let av = a.attr_value(
                        sid,
                        if exact {
                            ATTR_LAYOUT
                        } else {
                            ATTR_C_VALUE
                        },
                    );
                    assert(av.ok, "the checker folds every '@layout' and '@value'");
                    texp.index_mut(hi).push((exact, av.v << 32 | av.w[0]));
                    continue;
                }
                if sn.kind == NodeKind::NODE_STRUCT || sn.kind == NodeKind::NODE_ENUM {
                    let mut q = String::new();
                    extern_c_raw(p, m as ModuleId, sid, &mut q);
                    let agg = a.ext_agg(sid);
                    for f in 0..agg.members.len {
                        let fid = a.list(agg.members)[f as usize];
                        if a.at_const(fid).kind == NodeKind::NODE_FIELD {
                            q.push_byte(b'|');
                            field_c_name(p, m as ModuleId, fid, &mut q);
                            sc_shape_names(p, m as ModuleId, a.member_ty(fid), snames.index_mut(hi));
                        }
                    }
                    anames.index_mut(hi).push(q);
                    akeys.index_mut(hi).push(key);
                    asp.index_mut(hi).push(spell.clone());
                    continue;
                }
                if sn.kind != NodeKind::NODE_CONST {
                    continue;
                }
                let cd = sn.as_const_def();
                if !(cd.is_extern || cd.c_macro) || cd.is_static_mut {
                    continue;
                }
                names.index_mut(hi).push(c_item_name(a, src, sid, cd.name));
                keys.index_mut(hi).push(key);
                nsp.index_mut(hi).push(spell.clone());
                if cd.ty != NODE_NONE {
                    sc_shape_names(p, m as ModuleId, a.type_of(cd.ty), snames.index_mut(hi));
                }
            }
        }
    }
    for ik in 0..intr_keys.len() {
        p.c_fns.insert(intr_keys[ik]);
    }
    let mut flags = String::new();
    push_c_env(&mut flags, p.build_target);
    let sysroot = p.sysroot.clone();
    let cpath = if p.gen_root.len() != 0 {
        build_out_path(&p.gen_root, HF_RECORD, "")
    } else {
        String::new()
    };
    let read = loader::read_file(&cpath).unwrap_or(String::new());
    let old = if read.as_str().starts_with(HF_FORMAT) {
        read.as_str().slice(HF_FORMAT.len(), read.len())
    } else {
        ""
    };
    let mut tasks = Vector::<HfTask>::new();
    for k in 0..hincs.len() {
        if names.at(k).len() + fnames.at(k).len() + tnames.at(k).len() + anames.at(k).len() == 0 {
            continue;
        }
        let mut t = HfTask {
            target: p.build_target,
            arch: p.arch,
            sysroot: &sysroot,
            flags: &flags,
            pre: hincs.at(k),
            names: names.at(k),
            fnames: fnames.at(k),
            tnames: tnames.at(k),
            anames: anames.at(k),
            snames: snames.at(k),
            k: k as u32,
        };
        t.key = hf_key(&t);
        t.hit = hf_find(old, &mut t);
        tasks.push(t);
    }
    let mut miss: usize = 0;
    for q in 0..tasks.len() {
        miss += (!tasks[q].hit) as usize;
    }
    let mut env = ct::CTarget::new();
    let mut libc = true;
    if miss != 0 && !bg::header_env(p.build_target, p.arch, &sysroot, &flags, &mut env) {
        libc = false;
        if !bg::builtin_env(p.build_target, p.arch, &flags, &mut env) {
            miss = 0;
        }
    }
    if miss != 0 {
        for q in 0..tasks.len() {
            tasks.index_mut(q).env = &env;
        }
    }
    if p.jobs != 1 && miss > 1 {
        let wg = psync::WaitGroup::new();
        for q in 0..tasks.len() {
            if tasks[q].hit {
                continue;
            }
            wg.add(1);
            let r = HfRef { t: tasks.index_mut(q) };
            let wgc = wg.clone();
            launch || {
                hf_run(unsafe &mut *r.t);
                wgc.done();
            };
        }
        wg.wait_masked();
    } else {
        for q in 0..tasks.len() {
            if !tasks[q].hit {
                hf_run(tasks.index_mut(q));
            }
        }
    }
    let mut rec = String::from_str(HF_FORMAT);
    let mut hseen = Set::<u64>::new();
    for j in 0..p.header_files.len() {
        hseen.insert(fnv(&p.header_files[j]));
    }
    for q in 0..tasks.len() {
        let t = tasks.index_mut(q);
        let k = t.k as usize;
        if !t.hit && (t.env == null || !libc && !t.ok) {
            continue;
        }
        if libc || t.hit {
            hf_write(&mut rec, t);
        }
        for j in 0..t.read.len() {
            let h = fnv(&t.read[j]);
            if hseen.contains(&h) && p.header_files.contains(&t.read[j]) {
                continue;
            }
            hseen.insert(h);
            p.header_files.push(t.read[j].clone());
        }
        if !t.ok {
            for j in 0..fkeys.at(k).len() {
                p.c_fns.insert(fkeys.at(k)[j]);
            }
            continue;
        }
        for j in 0..t.oks.len() {
            let key = keys.at(k)[j];
            let ca = p.module_ast_const((key >> 32) as ModuleId);
            if !ca.at_const((key & 0xFFFFFFFF) as NodeId).as_const_def().c_macro {
                if t.oks[j] {
                    p.extern_ints.insert(key, t.vals[j]);
                }
                continue;
            }
            check_const(p, key, t.oks[j], t.vals[j], nsp.at(k).at(j).as_str());
        }
        let mut smap = Map::<String, String>::new();
        for j in 0..t.shapes.len() {
            smap.insert(snames.at(k).at(j).clone(), t.shapes.at(j).clone());
        }
        for j in 0..t.afacts.len() {
            check_agg(p, akeys.at(k)[j], t.afacts.at(j).as_str(), &smap, asp.at(k).at(j).as_str());
        }
        for j in 0..t.objs.len() {
            if t.objs.at(j).len() != 0 {
                check_obj(p, keys.at(k)[j], t.objs.at(j).as_str(), &smap, nsp.at(k).at(j).as_str());
            }
        }
        for j in 0..t.sigs.len() {
            if !t.sts[j] {
                check_fn(p, fkeys.at(k)[j], t.sigs.at(j).as_str(), &smap, fsp.at(k).at(j).as_str());
            }
        }
        for j in 0..t.sts.len() {
            if t.sts[j] {
                p.c_fns.insert(fkeys.at(k)[j]);
            }
        }
        for j in 0..t.cls.len() {
            p.opaque_cls.insert(tkeys.at(k)[j], t.cls[j]);
            if t.cls[j] == bg::SC_REC {
                p.opaque_lay.insert(tkeys.at(k)[j], t.lays.at(j).clone());
            }
            let (exact, want) = texp.at(k)[j];
            check_type(p, tkeys.at(k)[j], exact, want, t.szs[j], tsp.at(k).at(j).as_str());
        }
    }
    if cpath.len() != 0 && rec.as_str() != read.as_str() {
        let _ = write_file_atomic(&cpath, &rec);
    }
}

fn check_type(p: &mut loader::Package, key: u64, exact: bool, want: u64, got: u64, header: str) {
    let ok = if exact {
        got == want
    } else {
        got >> 32 == want >> 32 && (got & 0xFFFFFFFF) >= (want & 0xFFFFFFFF)
    };
    if ok {
        return;
    }
    let m = (key >> 32) as usize;
    let a = p.module_ast_const(m as ModuleId);
    let sid = (key & 0xFFFFFFFF) as NodeId;
    let name = a.at_const(a.at_const(sid).as_data.type_alias.name).as_data.name.text;
    let src = p.modules[m].source.as_str();
    let tn = src.slice(name.start as usize, name.end as usize);
    let what = pick(exact, "@layout", "@value");
    let mut msg = format(
        "'{}' must have {} bytes aligned to {}{} in C ('{}'), ",
        tn,
        want >> 32,
        pick(exact, "", "at least "),
        want & 0xFFFFFFFF,
        what,
    );
    if got == 0 {
        msg.format_into("but its layout does not follow from {}", header);
    } else {
        msg.format_into("but {} gives {} bytes aligned to {}", header, got >> 32, got & 0xFFFFFFFF);
    }
    hf_err(p, m, sid, msg);
}

fn check_const(p: &mut loader::Package, key: u64, ok: bool, v: i64, header: str) {
    if !ok {
        return;
    }
    let m = (key >> 32) as usize;
    let cid = (key & 0xFFFFFFFF) as NodeId;
    let a = p.module_ast_const(m as ModuleId);
    let want = unsafe (*(p.cir as *mut iri::Interp)).eval_const_in(m as ModuleId, cid);
    assert(want.kind == iri::IV_INT || want.kind == iri::IV_BOOL, "the checker folds every constant of an extern block");
    if v == want.i {
        return;
    }
    let ns = a.at_const(a.at_const(cid).as_data.const_def.name).as_data.name.text;
    let src = p.modules[m].source.as_str();
    let mut shown = String::new();
    if want.kind != iri::IV_BOOL && want.i < 0 && bt_is_unsigned(p.module_ast_const(want.tm).type_at(want.ty).builtin()) {
        shown.push_u64(want.i as u64);
    } else {
        shown.push_i64(want.i);
    }
    let mut msg = format(
        "constant '{}' must be {} in C, ",
        src.slice(ns.start as usize, ns.end as usize),
        shown.as_str(),
    );
    if shown.as_str().starts_with("-") == v < 0 {
        msg.format_into("but {} gives {}", header, v);
    } else {
        msg.format_into("but {} gives {}", header, v as u64);
    }
    hf_err(p, m, cid, msg);
}

fn check_obj(p: &mut loader::Package, key: u64, obj: str, smap: &Map<String, String>, header: str) {
    let m = (key >> 32) as usize;
    let cid = (key & 0xFFFFFFFF) as NodeId;
    let a = p.module_ast_const(m as ModuleId);
    let cd = a.at_const(cid).as_const_def();
    if cd.c_macro {
        return;
    }
    let mut rest = obj;
    let sym = hf_word(&mut rest);
    let mut want = String::new();
    sc_shape(p, m as ModuleId, a.type_of(cd.ty), smap, &mut want);
    let ptr = format("{}", lay::target_for(p.arch).ptr);
    if abi_eq(&want, rest, &ptr) {
        p.extern_objs.insert(key, String::from_str(sym));
        return;
    }
    let ns = a.at_const(cd.name).as_data.name.text;
    let src = p.modules[m].source.as_str();
    let mut wd = String::new();
    let mut od = String::new();
    shape_desc(&want, &mut wd);
    shape_desc(rest, &mut od);
    let msg = format(
        "constant '{}' must be {} in C, but {} declares {}",
        src.slice(ns.start as usize, ns.end as usize),
        wd.as_str(),
        header,
        od.as_str(),
    );
    hf_err(p, m, cid, msg);
}

// Validate that an `extern "C"` struct, union, or enum declaration (`key` = `(mod << 32) | sid`)
// matches the target C header's reported size, alignment, and field offsets in `facts`.
fn check_agg(p: &mut loader::Package, key: u64, facts: str, smap: &Map<String, String>, header: str) {
    let m = (key >> 32) as usize;
    let sid = (key & 0xFFFFFFFF) as NodeId;
    let a = p.module_ast_const(m as ModuleId);
    let src = p.modules[m].source.as_str();
    let agg = a.ext_agg(sid);
    let ns = a.at_const(agg.name).as_data.name.text;
    let sname = src.slice(ns.start as usize, ns.end as usize);
    if facts.len() == 0 {
        hf_err(p, m, sid, format("'{}' must be a complete C type, but {} does not define it", sname, header));
        return;
    }
    if a.at_const(sid).kind == NodeKind::NODE_ENUM {
        if facts == "?" || !facts.starts_with("E") {
            hf_err(
                p,
                m,
                sid,
                format("'{}' must be an enum in C, but the values of {} for it do not follow from it", sname, header),
            );
            return;
        }
        let it = p.cir as *mut iri::Interp;
        let mut cur: i64 = -1;
        let mut failed = false;
        for k in 0..agg.members.len {
            let vid = a.list(agg.members)[k as usize];
            let ok = unsafe (*it).discr(m as ModuleId, vid, cur, &mut cur);
            assert(ok, "the checker folds every enumerator of an extern block");
            let vs = a.at_const(a.at_const(vid).as_data.variant.name).as_data.name.text;
            let vname = src.slice(vs.start as usize, vs.end as usize);
            let got = hf_entry(facts, vname);
            if got.len() == 0 {
                hf_log(
                    p,
                    m,
                    vid,
                    format("'{}::{}' must be {} in C, but {} does not define it", sname, vname, cur, header),
                );
                failed = true;
            } else if got.parse_i64().unwrap_or(cur ^ 1) != cur {
                hf_log(
                    p,
                    m,
                    vid,
                    format(
                        "'{}::{}' must be {} in C, but {} gives {}: declare every enumerator of the header's type, in its order",
                        sname,
                        vname,
                        cur,
                        header,
                        got,
                    ),
                );
                failed = true;
            }
        }
        if failed {
            p.ok = false;
        }
        return;
    }
    let mut svc = lay::Svc::new(p);
    let l = svc.decl_layout(m as ModuleId, sid);
    assert(l.ok, "the checker lays out every header struct and union");
    let mut fl = facts;
    let kind = hf_word(&mut fl);
    let cs = hf_word(&mut fl).parse_u64().unwrap_or(0);
    let ca = hf_word(&mut fl).parse_u64().unwrap_or(0);
    if kind != "R" {
        hf_err(
            p,
            m,
            sid,
            format(
                "'{}' must have {} bytes aligned to {} in C, but {}",
                sname,
                l.size,
                l.align,
                if kind == "E" {
                    format("{} defines it as an enum", header)
                } else {
                    format("its layout does not follow from {}", header)
                },
            ),
        );
        return;
    }
    let mut failed = false;
    if cs != l.size || ca != l.align {
        hf_log(
            p,
            m,
            sid,
            format(
                "'{}' must have {} bytes aligned to {} in C, but {} gives {} bytes aligned to {}: declare every member of the header's type, in its order",
                sname,
                l.size,
                l.align,
                header,
                cs,
                ca,
            ),
        );
        failed = true;
    }
    for k in 0..agg.members.len {
        let fid = a.list(agg.members)[k as usize];
        if a.at_const(fid).kind != NodeKind::NODE_FIELD {
            continue;
        }
        let fs = a.at_const(a.at_const(fid).as_data.field.name).as_data.name.text;
        let fname = src.slice(fs.start as usize, fs.end as usize);
        let mut cf = String::new();
        field_c_name(p, m as ModuleId, fid, &mut cf);
        let got = hf_entry(facts, &cf);
        if got.len() == 0 {
            hf_log(
                p,
                m,
                fid,
                format(
                    "field '{}.{}' must be a member in C, but {} declares no '{}'",
                    sname,
                    fname,
                    header,
                    cf.as_str(),
                ),
            );
            failed = true;
            continue;
        }
        let eq = got.find_byte(b'=');
        let coff = got.slice(0, eq as usize).parse_i64().unwrap_or(-1);
        let cshape = got.slice(eq as usize + 1, got.len());
        let off = svc.decl_field_offset(m as ModuleId, sid, fid);
        assert(off >= 0, "a laid-out header struct has every field's offset");
        if off != coff {
            hf_log(
                p,
                m,
                fid,
                format(
                    "field '{}.{}' must sit at byte {} in C, but {} puts it at byte {}: declare every member of the header's type, in its order",
                    sname,
                    fname,
                    off,
                    header,
                    coff,
                ),
            );
            failed = true;
            continue;
        }
        let mut want = String::new();
        sc_shape(p, m as ModuleId, a.member_ty(fid), smap, &mut want);
        if want.as_str().contains("?") || cshape.contains("?") || shape_eq(&want, cshape) {
            continue;
        }
        let mut wd = String::new();
        let mut cd = String::new();
        shape_desc(&want, &mut wd);
        shape_desc(cshape, &mut cd);
        hf_log(
            p,
            m,
            fid,
            format("field '{}.{}' must be {} in C, but {} declares {}", sname, fname, wd.as_str(), header, cd.as_str()),
        );
        failed = true;
    }
    if failed {
        p.ok = false;
    }
}

fn check_fn(p: &mut loader::Package, key: u64, sig: str, smap: &Map<String, String>, header: str) {
    if sig.len() == 0 {
        return;
    }
    let m = (key >> 32) as usize;
    let sid = (key & 0xFFFFFFFF) as NodeId;
    let a = p.module_ast_const(m as ModuleId);
    let src = p.modules[m].source.as_str();
    let fd = a.ext(sid).function;
    let fs = a.at_const(fd.name).as_data.name.text;
    let fname = src.slice(fs.start as usize, fs.end as usize);
    let mut rest = sig;
    let variadic = hf_word(&mut rest) == "v";
    let cret = hf_word(&mut rest);
    let sv = (fd.flags & FN_VARIADIC) != 0;
    if sv != variadic {
        hf_err(
            p,
            m,
            sid,
            format(
                "'{}' must {}be variadic in C, but {} declares it {}",
                fname,
                pick(sv, "", "not "),
                header,
                pick(variadic, "variadic", "with a fixed parameter list"),
            ),
        );
        return;
    }
    let ptr = format("{}", lay::target_for(p.arch).ptr);
    let mut cps = Vector::<str>::new();
    for _ in 0..sig.len() {
        if rest.len() == 0 {
            break;
        }
        cps.push(hf_word(&mut rest));
    }
    if cps.len() == 1 && cps[0] == "-" {
        cps.truncate(0);
    }
    if cps.len() != fd.params.len as usize {
        hf_err(
            p,
            m,
            sid,
            format(
                "'{}' must take {} {} in C, but {} declares {}",
                fname,
                fd.params.len,
                pick(fd.params.len == 1, "parameter", "parameters"),
                header,
                cps.len(),
            ),
        );
        return;
    }
    let mut failed = false;
    for q in 0..cps.len() {
        let pid = a.list(fd.params)[q];
        let mut want = String::new();
        sc_shape(p, m as ModuleId, a.type_of(a.at_const(pid).as_data.parameter.ty), smap, &mut want);
        if !abi_eq(&want, cps[q], &ptr) {
            let mut wd = String::new();
            let mut cd = String::new();
            shape_desc(&want, &mut wd);
            shape_desc(cps[q], &mut cd);
            hf_log(
                p,
                m,
                pid,
                format(
                    "parameter {} of '{}' must be {} in C, but {} declares {}",
                    q + 1,
                    fname,
                    wd.as_str(),
                    header,
                    cd.as_str(),
                ),
            );
            failed = true;
        }
    }
    let mut want = String::new();
    if fd.returns.len == 0 {
        want.push_str("-");
    } else if fd.returns.len == 1 {
        sc_shape(p, m as ModuleId, a.type_of(a.list(fd.returns)[0]), smap, &mut want);
    } else {
        want.push_str("?");
    }
    if !abi_eq(&want, cret, &ptr) {
        let mut wd = String::new();
        let mut cd = String::new();
        shape_desc(&want, &mut wd);
        shape_desc(cret, &mut cd);
        hf_log(
            p,
            m,
            sid,
            format("the result of '{}' must be {} in C, but {} declares {}", fname, wd.as_str(), header, cd.as_str()),
        );
        failed = true;
    }
    if failed {
        p.ok = false;
    }
}

const fn abi_eq(want: str, got: str, ptr: str) bool {
    if want.contains("?") || got.contains("?") || shape_eq(want, got) {
        return true;
    }
    let wi = want.starts_with("s") || want.starts_with("u");
    let gi = got.starts_with("s") || got.starts_with("u");
    let w = want.slice(1, want.len());
    let g = got.slice(1, got.len());
    return wi && gi && w == g && (w == "4" || w == "8") || want == "p" && gi && g == ptr || got == "p" && wi && w == ptr;
}

fn field_c_name(p: &loader::Package, m: ModuleId, fid: NodeId, out: &mut String) {
    let a = p.modules[m as usize].ast.get_ref();
    let src = p.modules[m as usize].source.as_str();
    switch a.attr_ref(fid, AttrKind::ATTR_IMPORT) {
        Some(pin) => {
            out.push_str(src.slice(pin.str_span.start as usize, pin.str_span.end as usize));
            return;
        },
        None => {},
    }
    let fs = a.at_const(a.at_const(fid).as_data.field.name).as_data.name.text;
    let fname = src.slice(fs.start as usize, fs.end as usize);
    out.push_str(fname);
    if mbe::escaped_stem(fname, |w: str| mbe::c_keyword(w) || mbe::c_std_macro(w)) {
        out.push_str("_");
    }
}

const fn hf_entry<'a>(facts: str<'a>, name: str) str<'a> {
    let mut rest = facts;
    let _ = hf_word(&mut rest);
    for _ in 0..facts.len() {
        if rest.len() == 0 {
            break;
        }
        let w = hf_word(&mut rest);
        let eq = w.find_byte(b'=');
        if eq >= 0 && w.slice(0, eq as usize) == name {
            return w.slice(eq as usize + 1, w.len());
        }
    }
    return facts.slice(0, 0);
}

fn sc_shape_names(p: &loader::Package, m: ModuleId, t0: TypeId, out: &mut Vector<String>) {
    let a = p.modules[m as usize].ast.get_ref();
    let mut t = t0;
    for _ in 0..64 {
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            t = y.as_data.arr.elem;
            continue;
        }
        if y.kind == TypeKind::TYPE_OPAQUE || y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            let mut nm = String::new();
            extern_c_raw(p, y.module, y.as_data.decl, &mut nm);
            for i in 0..out.len() {
                if out[i] == nm {
                    return;
                }
            }
            out.push(nm);
        }
        return;
    }
}

fn sc_shape(p: &loader::Package, m: ModuleId, t0: TypeId, smap: &Map<String, String>, out: &mut String) {
    let a = p.modules[m as usize].ast.get_ref();
    let pb = lay::target_for(p.arch).ptr;
    let mut t = t0;
    for _ in 0..64 {
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            out.format_into("[{}]", y.as_data.arr.len);
            t = y.as_data.arr.elem;
            continue;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_FUNCTION {
            out.push_str("p");
            return;
        }
        if y.kind == TypeKind::TYPE_OPAQUE || y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            let mut nm = String::new();
            extern_c_raw(p, y.module, y.as_data.decl, &mut nm);
            out.push_str(
                switch smap.get(&nm) {
                    Some(sh) => sh.as_str(),
                    None => "?",
                },
            );
            return;
        }
        let b = y.builtin();
        out.push_str(
            if y.kind != TypeKind::TYPE_BUILTIN {
                "?"
            } else if b == BuiltinType::BT_I8 {
                "s1"
            } else if b == BuiltinType::BT_I16 {
                "s2"
            } else if b == BuiltinType::BT_I32 {
                "s4"
            } else if b == BuiltinType::BT_I64 {
                "s8"
            } else if b == BuiltinType::BT_ISIZE {
                pick(pb == 8, "s8", "s4")
            } else if b == BuiltinType::BT_U8 {
                "u1"
            } else if b == BuiltinType::BT_U16 {
                "u2"
            } else if b == BuiltinType::BT_U32 {
                "u4"
            } else if b == BuiltinType::BT_U64 {
                "u8"
            } else if b == BuiltinType::BT_USIZE {
                pick(pb == 8, "u8", "u4")
            } else if b == BuiltinType::BT_CHAR {
                "c"
            } else if b == BuiltinType::BT_BOOL {
                "b"
            } else if b == BuiltinType::BT_F32 {
                "f4"
            } else if b == BuiltinType::BT_F64 {
                "f8"
            } else {
                "?"
            },
        );
        return;
    }
    out.push_str("?");
}

const fn shape_eq(want: str, got: str) bool {
    if want == got {
        return true;
    }
    let wl = leaf_at(want);
    let gl = leaf_at(got);
    if want.slice(0, wl) != got.slice(0, gl) {
        return false;
    }
    let w = want.slice(wl, want.len());
    let g = got.slice(gl, got.len());
    return w == "c" && (g == "s1" || g == "u1") || w == "u1" && g == "c";
}

const fn leaf_at(s: str) usize {
    let mut at: usize = 0;
    for i in 0..s.len() {
        if s.byte_at(i) == b']' {
            at = i + 1;
        }
    }
    return at;
}

fn shape_desc(s: str, out: &mut String) {
    let mut r = s;
    for _ in 0..s.len() {
        if !r.starts_with("[") {
            break;
        }
        let e = r.find_byte(b']') as usize;
        out.format_into("an array of {} elements, each ", r.slice(1, e));
        r = r.slice(e + 1, r.len());
    }
    if r == "p" {
        out.push_str("a pointer");
    } else if r == "-" {
        out.push_str("void");
    } else if r == "c" {
        out.push_str("a char");
    } else if r == "b" {
        out.push_str("a _Bool");
    } else if r == "f4" {
        out.push_str("a float");
    } else if r == "f8" {
        out.push_str("a double");
    } else if r.starts_with("s") || r.starts_with("u") {
        let n = r.slice(1, r.len());
        out.format_into(
            "{} integer of {} {}",
            pick(r.starts_with("s"), "a signed", "an unsigned"),
            n,
            pick(n == "1", "byte", "bytes"),
        );
    } else if r.starts_with("v") {
        out.format_into("a vector of {} bytes", r.slice(1, r.len()));
    } else if r.starts_with("r:") {
        out.format_into("'{}'", r.slice(2, r.len()));
    } else {
        out.push_str("a type of its own");
    }
}

fn hf_log(p: &loader::Package, m: usize, n: NodeId, msg: String) {
    let a = p.module_ast_const(m as ModuleId);
    let src = p.modules[m].source.as_str();
    let mut errs = diag::Errors::new();
    errs.emit_span(dc::EXTERN_DECLARATION_DISAGREES_WITH_C_HEADER, a.at_const(n).span, msg);
    errs.finalize(src, &p.modules[m].file);
    errs.log();
}

fn hf_err(p: &mut loader::Package, m: usize, n: NodeId, msg: String) {
    hf_log(p, m, n, msg);
    p.ok = false;
}

fn block_header<'a>(a: &Ast, src: str<'a>, nid: NodeId) str<'a> {
    if a.at_const(nid).kind != NodeKind::NODE_EXTERN_BLOCK {
        return src.slice(0, 0);
    }
    let hn = a.at_const(nid).as_data.extern_block.header;
    if hn == NODE_NONE || a.at_const(hn).span.end <= a.at_const(hn).span.start + 2 {
        return src.slice(0, 0);
    }
    let hs = a.at_const(hn).span;
    return src.slice((hs.start + 1) as usize, (hs.end - 1) as usize);
}

fn include_operand(p: &loader::Package, m: usize, htxt: str) String {
    let mf = p.modules[m].file.as_str();
    if mf.len() != 0 {
        let mut dend = mf.len();
        while dend > 0 && mf.byte_at(dend - 1) != b'/' {
            dend -= 1;
        }
        let rel = format(
            "{}{}",
            if dend != 0 {
                mf.slice(0, dend)
            } else {
                "./"
            },
            htxt,
        );
        if let Ok(real) = fs::realpath(&rel) {
            return format("\"{}\"", real.as_str());
        }
    }
    return format("<{}>", htxt);
}

fn c_item_name(a: &Ast, src: str, sid: NodeId, name: NodeId) String {
    switch a.attr_ref(sid, AttrKind::ATTR_IMPORT) {
        Some(pin) => {
            return String::from_str(src.slice(pin.str_span.start as usize, pin.str_span.end as usize));
        },
        None => {},
    }
    let ns = a.at_const(name).as_data.name.text;
    return String::from_str(src.slice(ns.start as usize, ns.end as usize));
}

const HF_RECORD: str = "__sc_hfacts";
const HF_FORMAT: str = "hfacts 5\n";

// Single C-header probe job submitted in parallel to extract constant values, function ABIs, and
// aggregate layout facts for one target header group.
struct HfTask {
    pub(package) target: i32,
    pub(package) arch: i32,
    pub(package) sysroot: *const String,
    pub(package) flags: *const String,
    pub(package) env: *const ct::CTarget,
    pub(package) pre: *const String,
    pub(package) names: *const Vector<String>,
    pub(package) fnames: *const Vector<String>,
    pub(package) tnames: *const Vector<String>,
    pub(package) anames: *const Vector<String>,
    pub(package) snames: *const Vector<String>,
    pub(package) k: u32,
    pub(package) key: u64,
    pub(package) vals: Vector<i64>,
    pub(package) oks: Vector<bool>,
    pub(package) objs: Vector<String>,
    pub(package) sts: Vector<bool>,
    pub(package) cls: Vector<u8>,
    pub(package) lays: Vector<String>,
    pub(package) szs: Vector<u64>,
    pub(package) afacts: Vector<String>,
    pub(package) shapes: Vector<String>,
    pub(package) sigs: Vector<String>,
    pub(package) read: Vector<String>,
    pub(package) ok: bool,
    pub(package) hit: bool,
}

// Pointer wrapper placing a mutable `HfTask` handle into the worker queue without moving the task.
struct HfRef {
    pub(package) t: *mut HfTask,
}

unsafe extend HfRef as Send {}

fn hf_run(t: &mut HfTask) {
    let names = unsafe &*t.names;
    let fnames = unsafe &*t.fnames;
    let mut ns = Vector::<str>::with_capacity(names.len());
    for j in 0..names.len() {
        ns.push(names.at(j).as_str());
    }
    let mut fs9 = Vector::<str>::with_capacity(fnames.len());
    for j in 0..fnames.len() {
        fs9.push(fnames.at(j).as_str());
    }
    let tnames = unsafe &*t.tnames;
    let mut ts9 = Vector::<str>::with_capacity(tnames.len());
    for j in 0..tnames.len() {
        ts9.push(tnames.at(j).as_str());
    }
    let anames = unsafe &*t.anames;
    let mut as9 = Vector::<str>::with_capacity(anames.len());
    for j in 0..anames.len() {
        as9.push(anames.at(j).as_str());
    }
    let snames = unsafe &*t.snames;
    let mut ss9 = Vector::<str>::with_capacity(snames.len());
    for j in 0..snames.len() {
        ss9.push(snames.at(j).as_str());
    }
    if t.env == null {
        t.ok = false;
        return;
    }
    t.ok = bg::header_facts(
        unsafe &*t.env,
        unsafe (*t.pre).as_str(),
        ns[0..ns.len()],
        &mut t.vals,
        &mut t.oks,
        &mut t.objs,
        fs9[0..fs9.len()],
        &mut t.sts,
        &mut t.sigs,
        ts9[0..ts9.len()],
        &mut t.cls,
        &mut t.lays,
        &mut t.szs,
        as9[0..as9.len()],
        &mut t.afacts,
        ss9[0..ss9.len()],
        &mut t.shapes,
        &mut t.read,
    );
}

fn hf_key(t: &HfTask) u64 {
    let mut h = (t.target as u64 << 32 ^ t.arch as u64 ^ tuc_id()).wrapping_mul(0x100000001B3);
    h = (h ^ fnv(unsafe (*t.sysroot).as_str())).wrapping_mul(0x100000001B3);
    h = (h ^ fnv(unsafe (*t.flags).as_str())).wrapping_mul(0x100000001B3);
    h = (h ^ fnv(unsafe (*t.pre).as_str())).wrapping_mul(0x100000001B3);
    let names = unsafe &*t.names;
    for j in 0..names.len() {
        h = (h ^ fnv(names.at(j).as_str())).wrapping_mul(0x100000001B3);
    }
    h = (h ^ 0x2F).wrapping_mul(0x100000001B3);
    let fnames = unsafe &*t.fnames;
    for j in 0..fnames.len() {
        h = (h ^ fnv(fnames.at(j).as_str())).wrapping_mul(0x100000001B3);
    }
    h = (h ^ 0x2F).wrapping_mul(0x100000001B3);
    let tnames = unsafe &*t.tnames;
    for j in 0..tnames.len() {
        h = (h ^ fnv(tnames.at(j).as_str())).wrapping_mul(0x100000001B3);
    }
    h = (h ^ 0x2F).wrapping_mul(0x100000001B3);
    let anames = unsafe &*t.anames;
    for j in 0..anames.len() {
        h = (h ^ fnv(anames.at(j).as_str())).wrapping_mul(0x100000001B3);
    }
    h = (h ^ 0x2F).wrapping_mul(0x100000001B3);
    let snames = unsafe &*t.snames;
    for j in 0..snames.len() {
        h = (h ^ fnv(snames.at(j).as_str())).wrapping_mul(0x100000001B3);
    }
    return h;
}

fn hf_write(out: &mut String, t: &HfTask) {
    out.format_into(
        "{} {} {} {} {} {}\n",
        t.key,
        t.ok as u32,
        t.read.len(),
        t.vals.len(),
        t.afacts.len(),
        t.shapes.len(),
    );
    for j in 0..t.read.len() {
        let (sz, mt) = hf_stat(t.read.at(j).as_str());
        out.format_into("{} {} {}\n", sz, mt, t.read.at(j).as_str());
    }
    for j in 0..t.vals.len() {
        out.format_into("{} {} {}\n", t.oks[j] as u32, t.vals[j], t.objs.at(j).as_str());
    }
    for j in 0..t.sts.len() {
        out.push_byte(
            if t.sts[j] {
                b'1'
            } else {
                b'0'
            },
        );
    }
    out.push_byte(b'\n');
    for j in 0..t.cls.len() {
        out.push_byte(t.cls[j]);
    }
    out.push_byte(b'\n');
    for j in 0..t.szs.len() {
        out.format_into("{} ", t.szs[j]);
    }
    out.push_byte(b'\n');
    for j in 0..t.lays.len() {
        out.push_string(t.lays.at(j));
        out.push_byte(b'\n');
    }
    for j in 0..t.afacts.len() {
        out.push_string(t.afacts.at(j));
        out.push_byte(b'\n');
    }
    for j in 0..t.shapes.len() {
        out.push_string(t.shapes.at(j));
        out.push_byte(b'\n');
    }
    for j in 0..t.sigs.len() {
        out.push_string(t.sigs.at(j));
        out.push_byte(b'\n');
    }
}

fn hf_stat(path: str) (u64, i64) {
    if let Ok(m) = fs::stat(path) {
        return (m.size, m.modified_ns);
    }
    return (0, 0);
}

fn hf_find(rec: str, t: &mut HfTask) bool {
    let mut rest = rec;
    let nf = unsafe (*t.fnames).len();
    for _ in 0..rec.len() {
        let mut line = hf_line(&mut rest);
        if line.len() == 0 {
            return false;
        }
        let key = hf_word(&mut line).parse_u64().unwrap_or(0);
        let ok = hf_word(&mut line) == "1";
        let nr = hf_word(&mut line).parse_u64().unwrap_or(0) as usize;
        let nv = hf_word(&mut line).parse_u64().unwrap_or(0) as usize;
        let na = hf_word(&mut line).parse_u64().unwrap_or(0) as usize;
        let nsh = hf_word(&mut line).parse_u64().unwrap_or(0) as usize;
        if key != t.key {
            for _ in 0..nr + nv {
                let _ = hf_line(&mut rest);
            }
            let nfn = hf_line(&mut rest).len();
            let ncl = hf_line(&mut rest).len();
            let _ = hf_line(&mut rest);
            for _ in 0..ncl + na + nsh + nfn {
                let _ = hf_line(&mut rest);
            }
            continue;
        }
        let mut same = true;
        for _ in 0..nr {
            let mut fl = hf_line(&mut rest);
            let sz = hf_word(&mut fl).parse_u64().unwrap_or(U64_MAX9);
            let mt = hf_word(&mut fl).parse_i64().unwrap_or(-1);
            let (sz2, mt2) = hf_stat(fl);
            same = same && sz == sz2 && mt == mt2;
            t.read.push(String::from_str(fl));
        }
        for _ in 0..nv {
            let mut vl = hf_line(&mut rest);
            t.oks.push(hf_word(&mut vl) == "1");
            t.vals.push(hf_word(&mut vl).parse_i64().unwrap_or(0));
            t.objs.push(String::from_str(vl));
        }
        let sl = hf_line(&mut rest);
        let cl = hf_line(&mut rest);
        let mut zl = hf_line(&mut rest);
        same = same && nv == unsafe (*t.names).len() && (!ok || sl.len() == nf && cl.len() == unsafe (*t.tnames).len());
        for j in 0..sl.len() {
            t.sts.push(sl.byte_at(j) == b'1');
        }
        for j in 0..cl.len() {
            t.cls.push(cl.byte_at(j));
            t.szs.push(hf_word(&mut zl).parse_u64().unwrap_or(0));
            t.lays.push(String::from_str(hf_line(&mut rest)));
        }
        for _ in 0..na {
            t.afacts.push(String::from_str(hf_line(&mut rest)));
        }
        for _ in 0..nsh {
            t.shapes.push(String::from_str(hf_line(&mut rest)));
        }
        for _ in 0..sl.len() {
            t.sigs.push(String::from_str(hf_line(&mut rest)));
        }
        same = same && (!ok || na == unsafe (*t.anames).len() && nsh == unsafe (*t.snames).len());
        if !same {
            t.read.truncate(0);
            t.oks.truncate(0);
            t.vals.truncate(0);
            t.objs.truncate(0);
            t.sts.truncate(0);
            t.cls.truncate(0);
            t.szs.truncate(0);
            t.lays.truncate(0);
            t.afacts.truncate(0);
            t.shapes.truncate(0);
            t.sigs.truncate(0);
            return false;
        }
        t.ok = ok;
        return true;
    }
    return false;
}

const U64_MAX9: u64 = 0xFFFFFFFFFFFFFFFF;

const fn hf_line<'a>(rest: &mut str<'a>) str<'a> {
    let r = *rest;
    let nl = r.find_byte(b'\n');
    if nl < 0 {
        *rest = r.slice(r.len(), r.len());
        return r;
    }
    *rest = r.slice(nl as usize + 1, r.len());
    return r.slice(0, nl as usize);
}

const fn hf_word<'a>(line: &mut str<'a>) str<'a> {
    let r = *line;
    let sp = r.find_byte(b' ');
    if sp < 0 {
        *line = r.slice(r.len(), r.len());
        return r;
    }
    *line = r.slice(sp as usize + 1, r.len());
    return r.slice(0, sp as usize);
}

// Compiled native object-file piece emitted for module `m`, carrying its cache key and content hash.
pub(module) struct NatObj {
    pub(package) m: ModuleId,
    pub(package) own: bool,
    pub(package) piece: u32,
    pub(package) bytes: Vector<u8>,
    pub(package) old: bool, // true when reused unchanged from on-disk object cache
    pub(package) written: bool, // true when already published to disk by `nat_task`
    pub(package) pub_rc: i32, // `publish_bytes` return code when `written` is true
    pub(package) key: u128,
    pub(package) chash: u64,
}

const NAT_PIECE: u64 = 60000;

const NAT_PIECES_MAX: u64 = 127;

pub(module) fn nat_obj_path(root: str, mp: str, own: bool, k: u32) String {
    if k == 0 {
        return build_out_path(
            root,
            mp,
            if own {
                ".o"
            } else {
                "__inst.o"
            },
        );
    }
    let ext = if own {
        format(".{}.o", k)
    } else {
        format("__inst.{}.o", k)
    };
    return build_out_path(root, mp, &ext);
}

fn nat_piece_key(
    pk: &lir_ir::Package,
    os: i32,
    isa: i32,
    fs: &Vector<u32>,
    ds: &Vector<u32>,
    text: str,
    base: u64,
    my_scc: u32,
    my_part: u32,
) u128 {
    let wasm = nat::wasm32(os, isa);
    let mut h = ch::Hash128 { a: base ^ 0x2545F4914F6CDD1Du64, b: codegen_id() };
    h.w(os as u64 << 32 | isa as u64);
    h.s(text);
    if wasm && pk.debug {
        h.w(pk.files.len() as u64);
        for k in 0..pk.files.len() {
            h.s(pk.spell(pk.files[k]));
        }
    }
    h.w(fs.len() as u64);
    h.w(ds.len() as u64);
    let mut full = Vector::<u32>::with_capacity(fs.len() + ds.len());
    let mut seen = Set::<u32>::new();
    for k in 0..fs.len() + ds.len() {
        let s = if k < fs.len() {
            fs[k]
        } else {
            ds[k - fs.len()]
        };
        full.push(s);
        seen.insert(s);
    }
    let mut rel_file = false;
    let mut refs = Vector::<u32>::new();
    let mut k: usize = 0;
    for _ in 0..pk.syms.len() + 1 {
        if k >= full.len() {
            break;
        }
        let s = full[k];
        k += 1;
        ch::sym_hash(&mut h, pk, s);
        let y = pk.syms[s as usize];
        refs.truncate(0);
        if y.def != lir_ir::NONE {
            if y.kind == lir_ir::SK_FUNC {
                let fb = &pk.bodies[y.def as usize];
                ch::body_hash(&mut h, pk, fb, true, pk.debug, &mut refs);
                if pk.debug && !rel_file {
                    // Entry 0 is the "no location" sentinel whose `file` field is arbitrary.
                    for li in 1..fb.lines.len() {
                        let fi = fb.lines[li].file as usize;
                        if fi < pk.files.len() {
                            let fnm = pk.spell(pk.files[fi]);
                            if fnm.len() != 0 && !ocache::is_abs_path(fnm) {
                                rel_file = true;
                                break;
                            }
                        }
                    }
                }
                if s as usize < pk.ipra_avoid.len() && pk.ipra_avoid[s as usize] != 0 {
                    h.w(pk.ipra_avoid[s as usize]);
                }
                if wasm && s as usize < pk.wasm_mv.len() && pk.wasm_mv[s as usize] {
                    h.w(1);
                }
            } else {
                ch::data_hash(&mut h, pk, y.def, &mut refs);
            }
        }
        for j in 0..refs.len() {
            let r = refs[j];
            let ry = pk.syms[r as usize];
            if seen.contains(&r) {
                continue;
            }
            seen.insert(r);
            if ry.def != lir_ir::NONE && ry.unit == lir_ir::NONE {
                full.push(r);
            } else if ry.kind != lir_ir::SK_FUNC {
                h.w(pk.data_align(r));
            } else if wasm {
                if ry.def != lir_ir::NONE {
                    let cb = &pk.bodies[ry.def as usize];
                    nat_sig_hash(&mut h, cb, cb.sig);
                } else if ry.sig != lir_ir::NONE {
                    let d = &pk.decls[ry.sig as usize];
                    nat_sig_hash(&mut h, d, d.sig);
                } else {
                    return 0;
                }
                if r as usize < pk.wasm_mv.len() && pk.wasm_mv[r as usize] {
                    h.w(1);
                }
            } else if pk.ipra_clob.len() != 0 && pk.ipra_scc.len() != 0 {
                let nmods = pk.ipra_scc[pk.ipra_scc.len() - 1] as usize;
                let ow = pk.ipra_owner[r as usize];
                let rscc = if ow != lir_ir::NONE && nmods + ow as usize + 1 < pk.ipra_scc.len() {
                    pk.ipra_scc[nmods + ow as usize]
                } else if ry.unit != lir_ir::NONE && ry.unit as usize < nmods {
                    pk.ipra_scc[ry.unit as usize]
                } else {
                    ~0u32
                };
                let rmod = rscc >> 16;
                let mmod = my_scc >> 16;
                let same_part = ry.unit != lir_ir::NONE && 2 * ry.unit + (!ry.own) as u32 == my_part;
                if rmod < mmod || rmod == mmod && ow != lir_ir::NONE && same_part && rscc < my_scc {
                    h.w(pk.ipra_clob[r as usize]);
                }
            }
        }
    }
    if pk.debug && rel_file {
        h.s(&pk.comp_dir);
    }
    return h.key();
}

fn nat_func_tier(pk: &lir_ir::Package, s: u32, edges: &mut Vector<u32>) u8 {
    let y = pk.syms[s as usize];
    let nm = pk.spell(y.name);
    if y.cold || y.rare_callee || nm.ends_with("__grow_for") || nm.ends_with("__rehash_to") {
        return 4;
    }
    if y.hot {
        return 0;
    }
    if nm.ends_with("__free") || nm.ends_with("__free__d") || nm.ends_with("__drop") || nm.ends_with("__drop__d") || nm.starts_with(
        "drop_entries__",
    ) || nm.starts_with("__sc_drop") {
        return 3;
    }
    let b = &pk.bodies[y.def as usize];
    let nb = b.blocks.len();
    for k in 0..nb {
        let bk = b.blocks[k];
        if bk.len == 0 || (bk.flags & lir_ir::BLOCK_RARE) != 0 {
            continue;
        }
        let t = b.insts[(bk.start + bk.len - 1) as usize];
        b.succ_edges(t, edges);
        for e in 0..edges.len() {
            let dst = b.edge_target(edges[e]);
            if dst <= k as u32 && (b.blocks[dst as usize].flags & lir_ir::BLOCK_RARE) == 0 {
                return 1;
            }
        }
    }
    return 2;
}

fn nat_order_funcs(pk: &lir_ir::Package, v: &mut Vector<u32>, key: &mut Vector<u128>, edges: &mut Vector<u32>) {
    let nf = v.len();
    if nf < 2 {
        return;
    }
    key.truncate(0);
    for k in 0..nf {
        let s = v[k];
        let tier = nat_func_tier(pk, s, edges);
        let h = fnv(pk.spell(pk.syms[s as usize].name));
        key.push(tier as u128 << 96 | h as u128 << 32 | s);
    }
    key.sort();
    let mut n_warm: usize = 0;
    for k in 0..nf {
        let s = (key[k] & 0xFFFFFFFF) as u32;
        v.set(k, s);
        if key[k] >> 96 <= 2 {
            n_warm = k + 1;
        }
    }
    if n_warm < 3 {
        return;
    }
    let mut at = Map::<u32, u32>::new();
    for i in 0..n_warm {
        at.insert(v[i], i as u32);
    }
    let mut adj_at = Vector::<u32>::with_capacity(n_warm + 1);
    let mut adj = Vector::<u32>::new();
    for i in 0..n_warm {
        let lo = adj.len();
        adj_at.push(lo as u32);
        let b = &pk.bodies[pk.syms[v[i] as usize].def as usize];
        for bk_i in 0..b.blocks.len() {
            let bk = b.blocks[bk_i];
            if (bk.flags & lir_ir::BLOCK_RARE) != 0 {
                continue;
            }
            for ii in bk.start..bk.start + bk.len {
                let t = b.insts[ii as usize];
                if t.op != lir_ir::O_CALL {
                    continue;
                }
                let cs = b.syms[t.a as usize];
                if let Some(j) = at.get(&cs) {
                    if *j != i as u32 {
                        adj.push(*j);
                    }
                }
            }
        }
        if adj.len() > lo + 1 {
            edges.truncate(0);
            edges.extend_from_slice(adj[lo..adj.len()]);
            edges.sort();
            adj.truncate(lo);
            let mut prev = lir_ir::NONE;
            for q in 0..edges.len() {
                let x = edges[q];
                if x != prev {
                    adj.push(x);
                    prev = x;
                }
            }
        }
    }
    adj_at.push(adj.len() as u32);
    let mut seen = Vector::<bool>::with_capacity(n_warm);
    seen.resize_default(n_warm);
    let mut stk_n = Vector::<u32>::new();
    let mut stk_e = Vector::<u32>::new();
    let mut out = Vector::<u32>::with_capacity(nf);
    for root in 0..n_warm {
        if seen[root] {
            continue;
        }
        seen.set(root, true);
        out.push(v[root]);
        stk_n.push(root as u32);
        stk_e.push(adj_at[root]);
        for _ in 0..n_warm + adj.len() + 1 {
            let sl = stk_n.len();
            if sl == 0 {
                break;
            }
            let u = stk_n[sl - 1] as usize;
            let ei = stk_e[sl - 1];
            if ei < adj_at[u + 1] {
                stk_e.set(sl - 1, ei + 1);
                let w = adj[ei as usize] as usize;
                if !seen[w] {
                    seen.set(w, true);
                    out.push(v[w]);
                    stk_n.push(w as u32);
                    stk_e.push(adj_at[w]);
                }
            } else {
                let _ = stk_n.pop();
                let _ = stk_e.pop();
            }
        }
    }
    for i in n_warm..nf {
        out.push(v[i]);
    }
    for i in 0..nf {
        v.set(i, out[i]);
    }
}

fn nat_pieces(
    pk: &lir_ir::Package,
    fs: &Vector<u32>,
    ds: &Vector<u32>,
    pf: &mut Vector<Vector<u32>>,
    pd: &mut Vector<Vector<u32>>,
) {
    pf.truncate(0);
    pd.truncate(0);
    let mut tot: u64 = 0;
    for i in 0..fs.len() {
        tot += pk.bodies[pk.syms[fs[i] as usize].def as usize].insts.len() as u64;
    }
    let k = ((tot + NAT_PIECE - 1) / NAT_PIECE).min(NAT_PIECES_MAX).min(fs.len() as u64);
    if k < 2 {
        pf.push(fs.clone());
        pd.push(ds.clone());
        return;
    }
    let nf = fs.len();
    let n = nf + ds.len();
    let mut at = Map::<u32, u32>::new();
    for i in 0..n {
        let y = if i < nf {
            fs[i]
        } else {
            ds[i - nf]
        };
        at.insert(y, i as u32);
    }
    let mut up = Vector::<u32>::with_capacity(n);
    for i in 0..n {
        up.push(i as u32);
    }
    for i in 0..n {
        if i < nf {
            let b = &pk.bodies[pk.syms[fs[i] as usize].def as usize];
            for x in 0..b.syms.len() {
                nat_join(pk, &at, &mut up, i as u32, b.syms[x]);
            }
        } else {
            let d = pk.data[pk.syms[ds[i - nf] as usize].def as usize];
            for r in d.relocs..d.relocs + d.nrelocs {
                nat_join(pk, &at, &mut up, i as u32, pk.relocs[r as usize].sym);
            }
        }
    }
    let mut piece = Vector::<u32>::with_capacity(n);
    for _ in 0..n {
        piece.push(lir_ir::NONE);
    }
    pf.resize_default(k as usize);
    pd.resize_default(k as usize);
    let mut cur: u64 = 0;
    let mut acc: u64 = 0;
    for i in 0..nf {
        let g = nat_root(&mut up, i as u32) as usize;
        if piece[g] == lir_ir::NONE {
            piece.set(g, cur as u32);
        }
        pf.index_mut(piece[g] as usize).push(fs[i]);
        acc += pk.bodies[pk.syms[fs[i] as usize].def as usize].insts.len() as u64;
        if cur + 1 < k && acc * k >= tot * (cur + 1) {
            cur += 1;
        }
    }
    for i in nf..n {
        let g = nat_root(&mut up, i as u32) as usize;
        let at_k = if piece[g] == lir_ir::NONE {
            0usize
        } else {
            piece[g] as usize
        };
        pd.index_mut(at_k).push(ds[i - nf]);
    }
}

fn nat_join(pk: &lir_ir::Package, at: &Map<u32, u32>, up: &mut Vector<u32>, i: u32, t: u32) {
    if pk.syms[t as usize].linkage != lir_ir::SL_LOCAL {
        return;
    }
    switch at.get(&t) {
        Some(j) => {
            let a = nat_root(up, i);
            let b = nat_root(up, *j);
            if a != b {
                up.set(a.max(b) as usize, a.min(b));
            }
        },
        None => {},
    }
}

const fn nat_root(up: &mut Vector<u32>, i: u32) u32 {
    let mut x = i;
    for _ in 0..up.len() {
        if up[x as usize] == x {
            return x;
        }
        let g = up[up[x as usize] as usize];
        up.set(x as usize, g);
        x = g;
    }
    return x;
}

// Per-piece native codegen job descriptor specifying LIR function/data slices, cache expectations,
// IPRA register-mask storage, and SCC/partition IDs for parallel ISA lowering.
struct NatTask {
    pub(package) pk: *const lir_ir::Package,
    pub(package) pk_mut: *mut lir_ir::Package,
    pub(package) os: i32,
    pub(package) isa: i32,
    pub(package) fs: *const Vector<u32>,
    pub(package) ds: *const Vector<u32>,
    pub(package) text: *const String,
    pub(package) bytes: *mut Vector<u8>,
    pub(package) why: *mut String,
    pub(package) ok: *mut bool,
    pub(package) base: u64,
    pub(package) key: *mut u128,
    pub(package) want: u128,
    pub(package) want_h: u64,
    pub(package) path: *const String,
    pub(package) chash: *mut u64,
    pub(package) reuse: *mut u8,
    pub(package) written: *mut bool,
    pub(package) pub_rc: *mut i32,
    pub(package) stream_write: bool,
    pub(package) obj_dir: *const String,
    pub(package) share_obj: bool,
    pub(package) ipra_ptr: *mut u64,
    pub(package) ipra_len: usize,
    pub(package) piece: u32,
    pub(package) my_scc: u32,
    pub(package) my_part: u32,
}

const SHARED_OBJ_MAGIC: u32 = 0x53434F32u32;
const SHARED_OBJ_LZ4: u32 = 1u32;

fn nat_shared_obj_path(dir: str, cgid: u64, key: u128) String {
    let mut name = String::with_capacity(52);
    ocache::hex64(cgid, &mut name);
    name.push_byte(b'_');
    ocache::hex64((key >> 64) as u64, &mut name);
    ocache::hex64(key as u64, &mut name);
    name.push_str(".o");
    return loader::join2(dir, &name);
}

const fn rd_u32_le(b: &Vector<u8>, at: usize) u32 {
    return b[at] as u32 | b[at + 1] as u32 << 8 | b[at + 2] as u32 << 16 | b[at + 3] as u32 << 24;
}

const fn rd_u64_le(b: &Vector<u8>, at: usize) u64 {
    return rd_u32_le(b, at) as u64 | rd_u32_le(b, at + 4) as u64 << 32;
}

fn wr_u32_le(out: &mut Vector<u8>, v: u32) {
    out.push((v & 0xFF) as u8);
    out.push((v >> 8 & 0xFF) as u8);
    out.push((v >> 16 & 0xFF) as u8);
    out.push((v >> 24 & 0xFF) as u8);
}

fn wr_u64_le(out: &mut Vector<u8>, v: u64) {
    wr_u32_le(out, v as u32);
    wr_u32_le(out, (v >> 32) as u32);
}

fn nat_shared_obj_read(
    path: str,
    fs: &Vector<u32>,
    ipra_ptr: *mut u64,
    ipra_len: usize,
    out: &mut Vector<u8>,
    chash: &mut u64,
) bool {
    let raw = switch lku::read(path) {
        Some(v) => v,
        None => {
            return false;
        },
    };
    if raw.len() < 24 || rd_u32_le(&raw, 0) != SHARED_OBJ_MAGIC {
        return false;
    }
    let want_ipra: u32 = if ipra_ptr != null {
        fs.len() as u32
    } else {
        0u32
    };
    let n_ipra = rd_u32_le(&raw, 4);
    let obj_len = rd_u32_le(&raw, 8) as usize;
    let flags = rd_u32_le(&raw, 12);
    let obj_hash = rd_u64_le(&raw, 16);
    let hdr_end = 24usize + n_ipra as usize * 8usize;
    if n_ipra != want_ipra || hdr_end > raw.len() {
        return false;
    }
    let mut obj = Vector::<u8>::new();
    if (flags & SHARED_OBJ_LZ4) != 0 {
        obj.truncate(0);
        if lz4::decompress_block_into(raw[hdr_end..raw.len()], obj_len, &mut obj).is_err() {
            return false;
        }
    } else {
        if hdr_end + obj_len != raw.len() {
            return false;
        }
        obj.reserve(obj_len);
        if obj_len != 0 {
            obj.extend_from_slice(raw[hdr_end..hdr_end + obj_len]);
        }
    }
    if nat_bytes_hash(&obj) != obj_hash {
        return false;
    }
    if ipra_ptr != null {
        for i in 0..fs.len() {
            let s = fs[i] as usize;
            if s < ipra_len {
                unsafe ipra_ptr[s] = rd_u64_le(&raw, 24 + i * 8);
            }
        }
    }
    *out = obj;
    *chash = obj_hash;
    return true;
}

fn nat_shared_obj_write(
    path: str,
    wid: usize,
    fs: &Vector<u32>,
    ipra_ptr: *mut u64,
    ipra_len: usize,
    obj: &Vector<u8>,
    obj_hash: u64,
) {
    let n_ipra: u32 = if ipra_ptr != null {
        fs.len() as u32
    } else {
        0u32
    };
    let mut comp = Vector::<u8>::new();
    let mut flags: u32 = 0u32;
    if obj.len() >= 64 {
        comp.reserve(obj.len() / 2 + 16);
        lz4::compress_block_into(obj[0..obj.len()], &mut comp);
        if comp.len() < obj.len() {
            flags = SHARED_OBJ_LZ4;
        }
    }
    let pay_len = if flags != 0 {
        comp.len()
    } else {
        obj.len()
    };
    let mut buf = Vector::<u8>::with_capacity(24 + n_ipra as usize * 8 + pay_len);
    wr_u32_le(&mut buf, SHARED_OBJ_MAGIC);
    wr_u32_le(&mut buf, n_ipra);
    wr_u32_le(&mut buf, obj.len() as u32);
    wr_u32_le(&mut buf, flags);
    wr_u64_le(&mut buf, obj_hash);
    if ipra_ptr != null {
        for i in 0..fs.len() {
            let s = fs[i] as usize;
            let mask = if s < ipra_len {
                unsafe ipra_ptr[s]
            } else {
                0u64
            };
            wr_u64_le(&mut buf, mask);
        }
    }
    if flags != 0 {
        buf.extend_from_slice(comp[0..comp.len()]);
    } else if obj.len() != 0 {
        buf.extend_from_slice(obj[0..obj.len()]);
    }
    let tmp = format("{}.{}.{}.tmp", path, process::pid().unwrap_or(0), wid);
    let _ = settle(&tmp, path, write_file_bytes(&tmp, &buf, str_bytes("")));
}

const fn nat_cg_base(p: &loader::Package, pk: &lir_ir::Package, use_ipra: bool) u64 {
    let mut h = p.build_cfg as u64 << 40 ^ p.features.w[0].wrapping_mul(0x9E3779B97F4A7C15) ^ p.features.w[1];
    h = h ^ p.build_target as u64 << 8 ^ p.arch as u64 ^ p.pic as u64 << 7 ^ p.lib_build as u64 << 6 ^ p.lib_exports_c as u64 << 57;
    h = h ^ (p.opt as u64 & 0xFF) << 48 ^ p.cg.wrapping_mul(0xFF51AFD7ED558CCD) ^ (p.simd_width as u64).wrapping_mul(
        0xBF58476D1CE4E5B9,
    );
    h = h ^ pk.debug as u64 << 16 ^ pk.omit_fp as u64 << 17 ^ pk.no_plt as u64 << 18 ^ use_ipra as u64 << 19;
    h = h ^ pk.protect as u64 << 20 ^ pk.split as u64 << 24 ^ pk.fmath as u64 << 32 ^ pk.ptr_bytes as u64 << 40;
    h = h ^ (pk.vec_regs as u64 | pk.vec_max as u64 << 16 | pk.dit as u64 << 32 | pk.vops as u64 << 40 | pk.vec_mulh as u64 << 48 | pk.vec_sat as u64 << 56).wrapping_mul(
        0x9E3779B97F4A7C15,
    );
    h = h ^ (pk.no_coro_migrate as u64 | pk.no_unwind as u64 << 1 | pk.tail as u64 << 2 | pk.sve_byte as u64 << 3 | pk.vfloat as u64 << 4 | pk.vround_away as u64 << 5 | pk.mul_high as u64 << 6 | pk.bswap as u64 << 7 | pk.bitrev as u64 << 8 | pk.vucmp as u64 << 9 | pk.ccmp as u64 << 10 | pk.postinc as u64 << 11 | pk.store_pairs as u64 << 12 | pk.fill_inline as u64 << 13 | pk.wide_ivs as u64 << 14 | pk.hfa_regs as u64 << 15 | pk.apairs as u64 << 16 | pk.sum_trees as u64 << 17 | pk.pairs as u64 << 18 | pk.align_loops as u64 << 19 | pk.fit_lines as u64 << 20 | pk.mask_bits as u64 << 21 | pk.cmp_bits as u64 << 22 | pk.lane_insert as u64 << 23 | pk.lane_mem as u64 << 24 | pk.sw_prefetch as u64 << 25 | pk.switch_tree as u64 << 26 | pk.switch_tables as u64 << 27 | pk.vec_absd as u64 << 32 | pk.vec_sumw as u64 << 40 | pk.vec_ld3 as u64 << 56).wrapping_mul(
        0xD1B54A32D192ED03,
    );
    h = h ^ (pk.vec_reduce as u64 | pk.vminnum as u64 << 8 | pk.arg_copy as u64 << 16 | pk.ret_regs as u64 << 24 | pk.c_ret_regs as u64 << 32).wrapping_mul(
        0x94D049BB133111EB,
    );
    for k in 0..p.simd_levels.len() {
        let l = p.simd_levels[k];
        h = h ^ (l.w[0] ^ l.w[1].rotate_left(29) ^ k as u64 + 1).wrapping_mul(0xD1B54A32D192ED03);
    }
    for k in 0..pk.copy_flags.len() {
        h = h ^ (pk.copy_flags[k] as u64 ^ k as u64 + 1).wrapping_mul(0x94D049BB133111EB);
    }
    for k in 0..pk.simd_tiers.len() {
        let t = pk.simd_tiers[k];
        let w0 = t.cpu.vector as u64 | t.cpu.flags() as u64 << 16 | t.cpu.half as u64 << 56 | t.cmp_eq as u64 << 63;
        let w1 = t.cpu.vec_bits as u64 | t.cpu.vec_mulw as u64 << 32 | t.cpu.vec_dot as u64 << 48 ^ t.cpu.vec_perm3 as u64 << 7;
        h = h ^ (w0 ^ w1.rotate_left(17) ^ k as u64 + 1).wrapping_mul(0x9E3779B97F4A7C15);
    }
    return h;
}

unsafe extend NatTask as Send {}

// Per-worker `ObjScratch` and reusable `.o` output-buffer pool for parallel native object emitters.
struct NatSyms {
    pub(package) slots: UnsafeCell<Vector<Option<nat::ObjScratch>>>,
    pub(package) out_bufs: UnsafeCell<Vector<Vector<u8>>>,
}

fn nat_task_emit(t: NatTask, syms: &NatSyms, wid: usize, key: u128, out: &mut Vector<u8>) {
    let pk = unsafe &*t.pk;
    let fs = unsafe &*t.fs;
    let ds = unsafe &*t.ds;
    let text = unsafe (*t.text).as_str();
    let chash = unsafe &mut *t.chash;
    let ok = unsafe &mut *t.ok;
    let odir = if t.share_obj && t.obj_dir != null {
        unsafe (*t.obj_dir).as_str()
    } else {
        ""
    };
    let cgid = codegen_id();
    let spath = if key != 0 && cgid != 0 && odir.len() != 0 {
        nat_shared_obj_path(odir, cgid, key)
    } else {
        String::new()
    };
    if spath.len() != 0 && nat_shared_obj_read(&spath, fs, t.ipra_ptr, t.ipra_len, out, chash) {
        unsafe *t.reuse = 2;
        *ok = true;
        if t.stream_write && out.len() != 0 {
            unsafe *t.pub_rc = publish_bytes(unsafe (*t.path).as_str(), out[0..out.len()]);
            unsafe *t.written = true;
        }
        nat_evict_piece(t.pk_mut, fs);
        return;
    }
    let slot = unsafe &mut *((*syms.slots.get()).as_mut_ptr() + wid);
    let mut sc = replace(slot, Option::<nat::ObjScratch>::None).unwrap_or(nat::ObjScratch::new());
    *ok = nat::object_with_scratch(
        pk,
        t.os,
        t.isa,
        fs[0..fs.len()],
        ds[0..ds.len()],
        text,
        out,
        unsafe &mut *t.why,
        &mut sc,
        t.ipra_ptr,
        t.ipra_len,
        t.piece,
        t.my_scc,
    );
    sc.shrink_if_large();
    *slot = Some(sc);
    let ch = nat_bytes_hash(out);
    *chash = ch;
    if *ok {
        if spath.len() != 0 && out.len() != 0 {
            nat_shared_obj_write(&spath, wid, fs, t.ipra_ptr, t.ipra_len, out, ch);
        }
        if t.stream_write && out.len() != 0 {
            unsafe *t.pub_rc = publish_bytes(unsafe (*t.path).as_str(), out[0..out.len()]);
            unsafe *t.written = true;
        }
        nat_evict_piece(t.pk_mut, fs);
    }
}

fn nat_task(t: NatTask, syms: &NatSyms, wid: usize) {
    let pk = unsafe &*t.pk;
    let fs = unsafe &*t.fs;
    let ds = unsafe &*t.ds;
    let text = unsafe (*t.text).as_str();
    let bytes = unsafe &mut *t.bytes;
    let chash = unsafe &mut *t.chash;
    let ok = unsafe &mut *t.ok;
    prt::preempt_mask_enter();
    let key = nat_piece_key(pk, t.os, t.isa, fs, ds, text, t.base, t.my_scc, t.my_part);
    unsafe *t.key = key;
    if key != 0 && key == t.want {
        if let Some(b) = lku::read(unsafe (*t.path).as_str()) {
            if nat_bytes_hash(&b) == t.want_h {
                if !t.stream_write {
                    *bytes = b;
                }
                *chash = t.want_h;
                unsafe *t.reuse = 1;
                *ok = true;
                nat_evict_piece(t.pk_mut, fs);
                prt::preempt_mask_exit();
                return;
            }
        }
    }
    if t.stream_write {
        let has_buf = wid < unsafe (*syms.out_bufs.get()).len();
        let mut tmp_buf = if has_buf {
            let bslot = unsafe &mut *((*syms.out_bufs.get()).as_mut_ptr() + wid);
            let mut b = replace(bslot, Vector::<u8>::new());
            b.truncate(0);
            b
        } else {
            Vector::<u8>::new()
        };
        nat_task_emit(t, syms, wid, key, &mut tmp_buf);
        if has_buf {
            if tmp_buf.capacity() > 2 * 1024 * 1024 {
                tmp_buf = Vector::<u8>::new();
            }
            unsafe *((*syms.out_bufs.get()).as_mut_ptr() + wid) = tmp_buf;
        }
    } else {
        nat_task_emit(t, syms, wid, key, bytes);
    }
    prt::preempt_mask_exit();
}

fn nat_evict_piece(pk_mut: *mut lir_ir::Package, fs: &Vector<u32>) {
    if pk_mut == null {
        return;
    }
    let pkm = unsafe &mut *pk_mut;
    for i in 0..fs.len() {
        let sy = pkm.syms[fs[i] as usize];
        if sy.def != lir_ir::NONE && sy.unit != lir_ir::NONE {
            pkm.bodies.index_mut(sy.def as usize).release_code();
        }
    }
}

const fn nat_bytes_hash(b: &Vector<u8>) u64 {
    let mut h = ch::Hash128 { a: 0x2545F4914F6CDD1Du64, b: b.len() as u64 };
    h.bytes(b.as_ptr(), b.len());
    let k = h.key();
    return (k >> 64) as u64 ^ k as u64;
}

pub(module) const NAT_RECORD: str = "__sc_native";

pub(module) const NAT_KEYS: str = "__sc_native_keys";
const NAT_IPRA: str = "__sc_native_ipra";

fn nat_ipra_read(path: str) Map<String, (u64, String)> {
    let mut m = Map::<String, (u64, String)>::new();
    let rt = loader::read_file(path).unwrap_or(String::new());
    for line in rt.as_str().split("\n") {
        if line.len() < 18 || line.byte_at(16) != b' ' {
            continue;
        }
        if let Some(v) = parse_hex64(line.slice(0, 16)) {
            let rest = line.slice(17, line.len());
            let tab = rest.find("\t");
            if tab >= 0 {
                let mp = String::from_str(rest.slice(0, tab as usize));
                let nm = String::from_str(rest.slice(tab as usize + 1, rest.len()));
                m.insert(nm, (v, mp));
            } else {
                m.insert(String::from_str(rest), (v, String::new()));
            }
        }
    }
    return m;
}

fn nat_ipra_write(path: str, prev: &Map<String, (u64, String)>, pk: &lir_ir::Package, mods: &Vector<loader::Module>) {
    let mut merged = Map::<String, (u64, String)>::new();
    let mut it = prev.keys();
    loop {
        switch it.next() {
            Some(k) => {
                let ent = prev.get(k).unwrap();
                merged.insert(k.clone(), (ent.0, ent.1.clone()));
            },
            None => {
                break;
            },
        }
    }
    for s in 0..pk.syms.len() {
        let y = pk.syms[s];
        if y.kind != lir_ir::SK_FUNC || y.def == lir_ir::NONE || pk.ipra_owner[s] == lir_ir::NONE {
            continue;
        }
        let m = pk.ipra_clob[s];
        let nm = String::from_str(pk.spell(y.name));
        if m != ~0u64 || y.pkg_internal {
            let mp = if y.unit != lir_ir::NONE && y.unit as usize < mods.len() {
                mods[y.unit as usize].path.clone()
            } else {
                String::new()
            };
            merged.insert(nm, (m, mp));
        }
    }
    let mut ks = Vector::<String>::with_capacity(merged.len());
    let mut mk = merged.keys();
    loop {
        switch mk.next() {
            Some(k) => {
                ks.push(k.clone());
            },
            None => {
                break;
            },
        }
    }
    ks.sort();
    let mut text = String::new();
    for i in 0..ks.len() {
        let ent = merged.get(&ks[i]).unwrap();
        if ent.1.len() != 0 {
            text.format_into("{:016x} {}\t{}\n", ent.0, ent.1.as_str(), ks[i].as_str());
        } else {
            text.format_into("{:016x} {}\n", ent.0, ks[i].as_str());
        }
    }
    if text.len() != 0 {
        let _ = write_file_atomic(path, &text);
    }
}

// Shared worker context pairing the `NatTask` array with the per-worker `NatSyms` scratch pool.
struct NatJobCtx {
    pub(package) tasks: *const NatTask,
    pub(package) syms: *const NatSyms,
}

fn nat_job_w(ctx: *mut void, q: u32, wid: usize) {
    let c = unsafe &*(ctx as *const NatJobCtx);
    nat_task(unsafe c.tasks[q as usize], unsafe &*c.syms, wid);
}

const fn nat_sig_hash(h: &mut ch::Hash128, b: &lir_ir::Body, sig: u32) {
    let np = b.pool[sig as usize];
    h.w(np as u64 | b.pool[sig as usize + 1] as u64 << 32);
    for k in 0..np + 1 {
        let pt = if k == np {
            b.pool[sig as usize + 2]
        } else {
            b.pool[(sig + 3 + k) as usize]
        };
        if (pt & lir_ir::AGG) == 0 {
            h.w(pt);
            continue;
        }
        let l = (pt & ~lir_ir::AGG) as usize;
        let nleaf = b.pool[l + 2];
        h.w(0xFFFFFFFF00000000u64 | nleaf as u64);
        h.w(b.pool[l] as u64 | b.pool[l + 1] as u64 << 32);
        for j in 0..2 * nleaf as usize {
            h.w(b.pool[l + 3 + j]);
        }
    }
}

pub(module) fn nat_key_line(key: u128, h: u64, rel: str) String {
    return format("{:016x}{:016x} {:016x} {}\n", (key >> 64) as u64, key as u64, h, rel);
}

pub(module) fn write_nat_keys(path: str, root: str, prev: &Map<String, NatKey>, lines: &mut Map<String, String>) {
    let mut pk = prev.keys();
    loop {
        switch pk.next() {
            Some(op) => {
                if !lines.contains_key(op) && fs::stat(op.as_str()).is_ok() {
                    let e = prev.get(op).unwrap();
                    lines.insert(op.clone(), nat_key_line(e.key, e.hash, op.as_str().slice(root.len() + 1, op.len())));
                }
            },
            None => {
                break;
            },
        }
    }
    let mut paths = Vector::<String>::with_capacity(lines.len());
    let mut lk = lines.keys();
    loop {
        switch lk.next() {
            Some(op) => {
                paths.push(op.clone());
            },
            None => {
                break;
            },
        }
    }
    paths.sort();
    let mut text = String::new();
    for k in 0..paths.len() {
        text.push_string(lines.get(&paths[k]).unwrap());
    }
    if text.len() != 0 {
        let _ = write_file_atomic(path, &text);
    }
}

// Cached native object lookup entry pairing a 128-bit compilation key with its 64-bit content hash.
pub(module) struct NatKey {
    pub(package) key: u128,
    pub(package) hash: u64,
}

pub(module) fn nat_keys(path: str, root: str) Map<String, NatKey> {
    let mut keys = Map::<String, NatKey>::new();
    let rt = loader::read_file(path).unwrap_or(String::new());
    for line in rt.as_str().split("\n") {
        if line.len() < 51 || line.byte_at(32) != b' ' || line.byte_at(49) != b' ' {
            continue;
        }
        switch (parse_hex64(line.slice(0, 16)), parse_hex64(line.slice(16, 32)), parse_hex64(line.slice(33, 49))) {
            (Some(a), Some(b), Some(f)) => {
                keys.insert(
                    format("{}/{}", root, line.slice(50, line.len())),
                    NatKey { key: a as u128 << 64 | b, hash: f },
                );
            },
            _ => {},
        }
    }
    return keys;
}
pub(module) const NAT_OBJ: u64 = 1;
pub(module) const NAT_FLAGS: u64 = 0xFF;

pub(module) fn nat_record(path: str) Map<String, u64> {
    let mut rec = Map::<String, u64>::new();
    let rt = loader::read_file(path).unwrap_or(String::new());
    let mut rest = rt.as_str();
    for _ in 0..rt.len() {
        let nl = rest.find_byte(b'\n');
        let sp = rest.find_byte(b' ');
        if nl < 0 || sp < 0 || sp > nl {
            break;
        }
        let k = rest.slice(0, sp as usize).parse_u64().unwrap_or(0);
        rec.insert(String::from_str(rest.slice(sp as usize + 1, nl as usize)), k);
        rest = rest.slice(nl as usize + 1, rest.len());
    }
    return rec;
}

pub(module) fn nat_trust(
    p: &loader::Package,
    t: &mut tuc::Tuc,
    held: &mut Vector<Option<lhold::Rec>>,
    rec: &mut Map<String, u64>,
) {
    held.resize_default(p.modules.len());
    if !t.on || !p.native {
        return;
    }
    *rec = nat_record(build_out_path(&p.gen_root, NAT_RECORD, "").as_str());
    let base = nat_base(p);
    for m in 0..p.modules.len() {
        if !t.hit[m] {
            continue;
        }
        let r = switch rec.get(&p.modules[m].path) {
            Some(v) => *v,
            None => 0,
        };
        let nk = t.keys[m] ^ base;
        if r == 0 || (r & ~NAT_FLAGS) != (nk & ~NAT_FLAGS) {
            t.hit.set(m, false);
        }
    }
    let mut ok = Vector::<bool>::new();
    ok.resize_default(p.modules.len());
    let oc_view = if p.lir_opt {
        oc::View::open_read(&t.opt)
    } else {
        Option::<oc::View>::None
    };
    let oc_ptr: *const oc::View = switch &oc_view {
        Some(v) => v,
        None => null,
    };
    let mut x = TrustCtx {
        p: p,
        t: t,
        base: base,
        pb: lay::target_for(p.arch).ptr as u32,
        oc: oc_ptr,
        held: held.as_mut_ptr(),
        ok: ok.as_mut_ptr(),
    };
    par::chunks(p.modules.len(), p.jobs, trust_one, (&mut x) as *mut TrustCtx);
    for m in 0..p.modules.len() {
        t.hit.set(m, ok[m]);
    }
}

// Worker context for validating cached LIR/native object records against `.tu_cache` hashes in parallel.
struct TrustCtx {
    p: *const loader::Package,
    t: *const tuc::Tuc,
    base: u64,
    pb: u32,
    oc: *const oc::View,
    held: *mut Option<lhold::Rec>,
    ok: *mut bool,
}

fn trust_one(ctx: *mut void, m: usize) {
    let x = unsafe &*(ctx as *const TrustCtx);
    let p = unsafe &*x.p;
    let t = unsafe &*x.t;
    if !t.hit[m] {
        return;
    }
    let img = tuc::held_of(t, m, t.keys[m] ^ x.base);
    if p.lir_opt {
        unsafe x.held[m] = lhold::read(img, x.pb, x.oc);
        unsafe x.ok[m] = unsafe x.held[m].is_some();
    } else {
        unsafe x.ok[m] = lhold::defs_ok(img);
    }
}

pub(module) fn nat_base(p: &loader::Package) u64 {
    let mut h = p.build_cfg as u64 << 40 ^ p.features.w[0].wrapping_mul(0x9E3779B97F4A7C15) ^ p.features.w[1];
    h = h ^ p.build_target as u64 << 8 ^ p.arch as u64 ^ p.pic as u64 << 7 ^ p.lib_build as u64 << 6 ^ p.lib_exports_c as u64 << 57;
    for k in 0..p.simd_levels.len() {
        let l = p.simd_levels[k];
        h = h ^ (l.w[0] ^ l.w[1].rotate_left(29) ^ k as u64 + 1).wrapping_mul(0xD1B54A32D192ED03);
    }
    if p.debug_info {
        h = h ^ (fnv(process::current_dir().unwrap_or(String::new()).as_str()) | 1).wrapping_mul(0xC4CEB9FE1A85EC53);
    }
    h = h ^ (p.opt as u64 & 0xFF) << 48 ^ p.cg.wrapping_mul(0xFF51AFD7ED558CCD);
    h = h ^ p.lir_opt as u64 << 47 ^ fnv(stdlib::get_env("SC_LIR_INLINE").unwrap_or(String::from_str("1")).as_str()).wrapping_mul(
        0x94D049BB133111EB,
    );
    h = h ^ fnv(stdlib::get_env("SC_LIR_PROMOTE").unwrap_or(String::from_str("1")).as_str()).wrapping_mul(
        0xD6E8FEB86659FD93,
    );
    let mut ci = p.c_fns.iter();
    loop {
        switch ci.next() {
            Some(k) => {
                h = h ^ k.wrapping_mul(0xC2B2AE3D27D4EB4F);
            },
            None => {
                break;
            },
        }
    }
    let mut ot = p.opaque_cls.keys();
    loop {
        switch ot.next() {
            Some(k) => {
                let lay = switch p.opaque_lay.get(k) {
                    Some(l) => fnv(l.as_str()),
                    None => 0,
                };
                h = h ^ (k.wrapping_mul(0xD6E8FEB86659FD93) ^ (*p.opaque_cls.get(k).unwrap()) as u64 ^ lay).wrapping_mul(
                    0x100000001B3,
                );
            },
            None => {
                break;
            },
        }
    }
    let mut it = p.extern_ints.keys();
    loop {
        switch it.next() {
            Some(k) => {
                let v = (*p.extern_ints.get(k).unwrap()) as u64;
                h = h ^ (k.wrapping_mul(0x9E3779B97F4A7C15) ^ v).wrapping_mul(0x100000001B3);
            },
            None => {
                break;
            },
        }
    }
    let mut xo = p.extern_objs.keys();
    loop {
        switch xo.next() {
            Some(k) => {
                let v = fnv(p.extern_objs.get(k).unwrap().as_str());
                h = h ^ (k.wrapping_mul(0xBF58476D1CE4E5B9) ^ v).wrapping_mul(0x100000001B3);
            },
            None => {
                break;
            },
        }
    }
    return h;
}

// Partition LIR modules into native compilation pieces, build bottom-up IPRA call-graph dependencies,
// schedule parallel ISA codegen with object-cache reuse, and populate `objs` (and optional `asm_text`).
// Returns true when all pieces succeed natively (false triggers C-backend fallback for unsupported pieces).
pub(module) fn native_plan(
    p: &loader::Package,
    l: &mut lw::Lower,
    lm: &Vector<ModuleId>,
    iq: &Vector<ModuleId>,
    root: str,
    hit: &Vector<bool>,
    rec: &Map<String, u64>,
    keys: &Map<String, NatKey>,
    tuc_on: bool,
    asm_text: &mut Vector<String>,
    isnat: &mut Vector<bool>,
    objs: &mut Vector<NatObj>,
    ws_replayed_mods: u64,
    ws_reused_objs: u64,
) bool {
    let n = p.modules.len();
    let t0 = ticks_ms();
    isnat.truncate(0);
    isnat.resize_default(n);
    let mut unit = Vector::<bool>::new();
    unit.resize_default(n);
    for k in 0..lm.len() {
        unit.set(lm[k] as usize, true);
    }
    for k in 0..iq.len() {
        unit.set(iq[k] as usize, true);
    }
    let mut conly = Vector::<u32>::new();
    conly.resize_default(n);
    for k in 0..l.conly.len() {
        let u = l.conly[k] as usize;
        if u < n && conly[u] == 0 {
            conly.set(u, k as u32 + 1);
        }
    }
    let mut funcs = Vector::<Vector<u32>>::new();
    let mut datas = Vector::<Vector<u32>>::new();
    funcs.resize_default(2 * n);
    datas.resize_default(2 * n);
    for i in 0..l.pkg.syms.len() {
        let y = l.pkg.syms[i];
        if y.def == lir_ir::NONE || y.unit as usize >= n {
            continue;
        }
        let part = 2 * y.unit as usize + (!y.own) as usize;
        if y.kind == lir_ir::SK_FUNC {
            funcs.index_mut(part).push(i as u32);
        } else {
            datas.index_mut(part).push(i as u32);
        }
    }
    let mut key = Vector::<u128>::new();
    let mut ord_edges = Vector::<u32>::new();
    for q in 0..2 * n {
        nat_order_funcs(&l.pkg, funcs.index_mut(q), &mut key, &mut ord_edges);
        let v = datas.index_mut(q);
        if v.len() < 2 {
            continue;
        }
        key.truncate(0);
        for k in 0..v.len() {
            key.push(fnv(l.pkg.spell(l.pkg.syms[v[k] as usize].name)) as u128 << 32 | v[k]);
        }
        key.sort();
        for k in 0..v.len() {
            v.set(k, (key[k] & 0xFFFFFFFF) as u32);
        }
    }
    let stats = stdlib::getenv("SC_NATIVE_STATS") != null;
    let mut olds = Vector::<u32>::new();
    olds.resize_default(n);
    let mut whys = Vector::<String>::new();
    whys.resize_default(2 * n);
    let mut texts = Vector::<String>::new();
    texts.resize_default(2 * n);
    let mut done = Vector::<bool>::new();
    done.resize_default(2 * n);
    let mut ppart = Vector::<u32>::new();
    let mut pnum = Vector::<u32>::new();
    let mut pfs = Vector::<Vector<u32>>::new();
    let mut pds = Vector::<Vector<u32>>::new();
    let mut tf = Vector::<Vector<u32>>::new();
    let mut td = Vector::<Vector<u32>>::new();
    let mut chk_off = Vector::<usize>::new();
    let mut chk_ok = Vector::<bool>::new();
    if hit.len() >= 32 && bfs::active() {
        let mut chk_paths = Vector::<String>::new();
        chk_off.resize_default(n);
        for m in 0..n {
            if *unit.at(m) && conly[m] == 0 && hit[m] {
                let r = *rec.get(&p.modules[m].path).unwrap();
                if (r & NAT_OBJ) != 0 {
                    chk_off.set(m, chk_paths.len());
                    let no = (r >> 1 & NAT_PIECES_MAX) as u32 + 1;
                    for k in 0..no {
                        chk_paths.push(nat_obj_path(root, &p.modules[m].path, true, k));
                    }
                }
            }
        }
        if chk_paths.len() < 32 || !bfs::stat_exists(&chk_paths, &mut chk_ok) {
            chk_ok.clear();
        }
    }
    for m in 0..n {
        if !*unit.at(m) {
            continue;
        }
        let text = replace(asm_text.index_mut(m), String::new());
        if text.len() != 0 {
            texts.set(2 * m, text);
        }
        if conly[m] != 0 {
            whys.index_mut(2 * m).push_string(l.conly_why.at(conly[m] as usize - 1));
            continue;
        }
        for part in 2 * m..2 * m + 2 {
            if part == 2 * m && hit.len() != 0 && hit[m] {
                let r = *rec.get(&p.modules[m].path).unwrap();
                if (r & NAT_OBJ) != 0 {
                    let no = (r >> 1 & NAT_PIECES_MAX) as u32 + 1;
                    if chk_ok.len() != 0 {
                        let base_chk = chk_off[m];
                        for k in 0..no {
                            if !chk_ok[base_chk + k as usize] {
                                whys.index_mut(part).push_str("its cached emission has no native object");
                                break;
                            }
                        }
                    } else {
                        for k in 0..no {
                            if fs::stat(nat_obj_path(root, &p.modules[m].path, true, k).as_str()).is_err() {
                                whys.index_mut(part).push_str("its cached emission has no native object");
                                break;
                            }
                        }
                    }
                    olds.set(m, no);
                }
                done.set(part, true);
                continue;
            }
            if funcs.at(part).len() + datas.at(part).len() + texts.at(part).len() == 0 {
                done.set(part, true);
                continue;
            }
            nat_pieces(&l.pkg, funcs.at(part), datas.at(part), &mut tf, &mut td);
            for k in 0..tf.len() {
                ppart.push(part as u32);
                pnum.push(k as u32);
                pfs.push(replace(tf.index_mut(k), Vector::<u32>::new()));
                pds.push(replace(td.index_mut(k), Vector::<u32>::new()));
            }
        }
    }
    funcs = Vector::<Vector<u32>>::new();
    datas = Vector::<Vector<u32>>::new();
    tf = Vector::<Vector<u32>>::new();
    td = Vector::<Vector<u32>>::new();
    key = Vector::<u128>::new();
    ord_edges = Vector::<u32>::new();
    chk_off = Vector::<usize>::new();
    chk_ok = Vector::<bool>::new();
    let np = ppart.len();
    let mut bytes = Vector::<Vector<u8>>::new();
    bytes.resize_default(np);
    let mut pwhys = Vector::<String>::new();
    pwhys.resize_default(np);
    let mut oks = Vector::<bool>::new();
    oks.resize_default(np);
    let mut pkeys = Vector::<u128>::new();
    pkeys.resize_default(np);
    let mut reuse = Vector::<u8>::new();
    reuse.resize_default(np);
    let mut pwritten = Vector::<bool>::new();
    pwritten.resize_default(np);
    let mut ppub_rc = Vector::<i32>::new();
    ppub_rc.resize_default(np);
    let stream_write = root.len() != 0;
    let mut want = Vector::<u128>::with_capacity(np);
    let mut want_h = Vector::<u64>::with_capacity(np);
    let mut paths = Vector::<String>::with_capacity(np);
    let mut chash = Vector::<u64>::new();
    chash.resize_default(np);
    for q in 0..np {
        let part = ppart[q] as usize;
        let op = nat_obj_path(root, &p.modules[part / 2].path, part % 2 == 0, pnum[q]);
        switch keys.get(&op) {
            Some(e) => {
                want.push(e.key);
                want_h.push(e.hash);
            },
            None => {
                want.push(0);
                want_h.push(0);
            },
        }
        paths.push(op);
    }
    let use_ipra = (!p.lib_build || p.lib_exports_c) && p.opt >= 2 && nat::supports_ipra(p.build_target, p.arch) && np != 0;
    let base = nat_cg_base(p, &l.pkg, use_ipra);
    let shared_odir = if p.obj_dir.len() != 0 && stdlib::getenv("SC_NO_CACHE") == null && stdlib::getenv(
        "SC_NO_EMIT_CACHE",
    ) == null {
        p.obj_dir.clone()
    } else {
        String::new()
    };
    if shared_odir.len() != 0 {
        mkdir_p(&shared_odir);
    }
    let none = String::new();
    let ipra_path = build_out_path(root, NAT_IPRA, "");
    let mut ipra_prev = Map::<String, (u64, String)>::new();
    let mut ipra_seen = Vector::<u32>::new();
    if use_ipra {
        if tuc_on {
            ipra_prev = nat_ipra_read(&ipra_path);
        }
        let ns = l.pkg.syms.len();
        let scc_src = &p.idx().scc_of;
        let mut mod_scc = Vector::<u32>::with_capacity(n);
        for mi in 0..n {
            let ms = if mi < scc_src.len() {
                scc_src[mi]
            } else {
                0
            };
            mod_scc.push(ms);
        }
        l.pkg.ipra_owner.truncate(0);
        l.pkg.ipra_owner.reserve(ns);
        l.pkg.ipra_clob.truncate(0);
        l.pkg.ipra_clob.reserve(ns);
        for _ in 0..ns {
            l.pkg.ipra_owner.push(lir_ir::NONE);
            l.pkg.ipra_clob.push(~0u64);
        }
        let have_prev = ipra_prev.len() != 0;
        for q in 0..np {
            let fs = pfs.at(q);
            let mut all_saved = want[q] != 0 && have_prev;
            for i in 0..fs.len() {
                let s = fs[i] as usize;
                l.pkg.ipra_owner.set(s, q as u32);
                if all_saved && l.pkg.syms[s].pkg_internal {
                    let sname = String::from_str(l.pkg.spell(l.pkg.syms[s].name));
                    if let Some(m) = ipra_prev.get(&sname) {
                        l.pkg.ipra_clob.set(s, m.0);
                    } else {
                        all_saved = false;
                    }
                }
            }
            if !all_saved && want[q] != 0 {
                for i in 0..fs.len() {
                    l.pkg.ipra_clob.set(fs[i] as usize, ~0u64);
                }
                want.set(q, 0);
            }
        }
        let mut padj_at = Vector::<u32>::with_capacity(np + 1);
        let mut padj = Vector::<u32>::new();
        ipra_seen.truncate(0);
        ipra_seen.reserve(np);
        for _ in 0..np {
            ipra_seen.push(lir_ir::NONE);
        }
        for q in 0..np {
            padj_at.push(padj.len() as u32);
            let qpt = ppart[q];
            let fs = pfs.at(q);
            for i in 0..fs.len() {
                let d = l.pkg.syms[fs[i] as usize].def;
                if d == lir_ir::NONE {
                    continue;
                }
                let b = &l.pkg.bodies[d as usize];
                for j in 0..b.insts.len() {
                    let it = b.insts[j];
                    if it.op != lir_ir::O_CALL {
                        continue;
                    }
                    let ow = l.pkg.ipra_owner[b.syms[it.a as usize] as usize];
                    if ow == lir_ir::NONE || ow == q as u32 {
                        continue;
                    }
                    if ppart[ow as usize] == qpt && ipra_seen[ow as usize] != q as u32 {
                        ipra_seen.set(ow as usize, q as u32);
                        padj.push(ow);
                    }
                }
            }
        }
        padj_at.push(padj.len() as u32);
        let mut tidx = Vector::<u32>::with_capacity(np);
        tidx.resize_default(np);
        let mut tlow = Vector::<u32>::with_capacity(np);
        tlow.resize_default(np);
        let mut on_stk = Vector::<bool>::with_capacity(np);
        on_stk.resize_default(np);
        let mut sub_scc = Vector::<u32>::with_capacity(np);
        sub_scc.resize_default(np);
        let mut scc_cnt = Vector::<u32>::with_capacity(2 * n + 1);
        scc_cnt.resize_default(2 * n + 1);
        let mut tar_stk = Vector::<u32>::new();
        let mut dfs_n = Vector::<u32>::new();
        let mut dfs_e = Vector::<u32>::new();
        let mut timer: u32 = 0;
        for root in 0..np {
            if tidx[root] != 0 {
                continue;
            }
            timer += 1;
            tidx.set(root, timer);
            tlow.set(root, timer);
            on_stk.set(root, true);
            tar_stk.push(root as u32);
            dfs_n.push(root as u32);
            dfs_e.push(padj_at[root]);
            for _ in 0..2 * np + padj.len() + 1 {
                let sl = dfs_n.len();
                if sl == 0 {
                    break;
                }
                let u = dfs_n[sl - 1] as usize;
                let ei = dfs_e[sl - 1];
                if ei < padj_at[u + 1] {
                    dfs_e.set(sl - 1, ei + 1);
                    let v = padj[ei as usize] as usize;
                    if tidx[v] == 0 {
                        timer += 1;
                        tidx.set(v, timer);
                        tlow.set(v, timer);
                        on_stk.set(v, true);
                        tar_stk.push(v as u32);
                        dfs_n.push(v as u32);
                        dfs_e.push(padj_at[v]);
                    } else if on_stk[v] && tidx[v] < tlow[u] {
                        tlow.set(u, tidx[v]);
                    }
                } else {
                    let _ = dfs_n.pop();
                    let _ = dfs_e.pop();
                    if dfs_n.len() != 0 {
                        let par = dfs_n[dfs_n.len() - 1] as usize;
                        if tlow[u] < tlow[par] {
                            tlow.set(par, tlow[u]);
                        }
                    }
                    if tlow[u] == tidx[u] {
                        let pt = ppart[u] as usize;
                        let sid = scc_cnt[pt];
                        if sid < 0xFFFD {
                            scc_cnt.set(pt, sid + 1);
                        }
                        for _ in 0..np + 1 {
                            let w = tar_stk.pop().unwrap() as usize;
                            on_stk.set(w, false);
                            sub_scc.set(w, sid);
                            if w == u {
                                break;
                            }
                        }
                    }
                }
            }
        }
        l.pkg.ipra_scc.truncate(0);
        l.pkg.ipra_scc.reserve(n + np + 1);
        for mi in 0..n {
            l.pkg.ipra_scc.push(mod_scc[mi] << 16 | 0xFFFFu32);
        }
        for q in 0..np {
            let ms = mod_scc[(ppart[q] / 2) as usize];
            l.pkg.ipra_scc.push(ms << 16 | sub_scc[q] + 1);
        }
        l.pkg.ipra_scc.push(n as u32);
        if have_prev {
            let mut mod_by_path = Map::<String, u32>::new();
            for mi in 0..n {
                mod_by_path.insert(p.modules[mi].path.clone(), mi as u32);
            }
            for s in 0..ns {
                if l.pkg.ipra_owner[s] != lir_ir::NONE || l.pkg.syms[s].kind != lir_ir::SK_FUNC {
                    continue;
                }
                let sname = String::from_str(l.pkg.spell(l.pkg.syms[s].name));
                if let Some(m) = ipra_prev.get(&sname) {
                    l.pkg.ipra_clob.set(s, m.0);
                    if l.pkg.syms[s].unit == lir_ir::NONE && m.1.len() != 0 {
                        if let Some(mi) = mod_by_path.get(&m.1) {
                            l.pkg.syms.index_mut(s).unit = *mi;
                        }
                    }
                }
            }
        }
        let mut std_piece = Vector::<bool>::with_capacity(np);
        for q in 0..np {
            let mi = (ppart[q] / 2) as usize;
            std_piece.push(p.in_std(mi) || in_std_tree(p, mi));
        }
        let (gp_pool, fp_pool, min_free_gp) = nat::ipra_avoid_pool(p.build_target, p.arch);
        rgraph::compute(&mut l.pkg, gp_pool, fp_pool, min_free_gp, &std_piece, p.jobs);
    }
    let pk_mut: *mut lir_ir::Package = if nat::wasm32(p.build_target, p.arch) {
        null
    } else {
        &mut l.pkg
    };
    let pk = (&l.pkg) as *const lir_ir::Package;
    let ipra_ptr: *mut u64 = if use_ipra {
        l.pkg.ipra_clob.as_mut_ptr()
    } else {
        null
    };
    let ipra_len = l.pkg.ipra_clob.len();
    let nw_nat = p.jobs.max(1) as usize;
    let mut nat_slots = Vector::<Option<nat::ObjScratch>>::with_capacity(nw_nat);
    let mut nat_bufs = Vector::<Vector<u8>>::with_capacity(nw_nat);
    for _ in 0..nw_nat {
        nat_slots.push(Option::<nat::ObjScratch>::None);
        nat_bufs.push(Vector::<u8>::new());
    }
    let mut syms = NatSyms {
        slots: UnsafeCell::<Vector<Option<nat::ObjScratch>>>::new(nat_slots),
        out_bufs: UnsafeCell::<Vector<Vector<u8>>>::new(nat_bufs),
    };
    if stream_write && np != 0 {
        let _ = fs::unlink(build_out_path(root, NAT_KEYS, "").as_str());
    }
    let mut pcost = Vector::<u64>::with_capacity(np);
    for q in 0..np {
        let fs = pfs.at(q);
        let mut ic: u64 = 0;
        for i in 0..fs.len() {
            let d = l.pkg.syms[fs[i] as usize].def;
            if d != lir_ir::NONE {
                ic += l.pkg.bodies[d as usize].insts.len() as u64;
            }
        }
        pcost.push(ic + fs.len() as u64 + pds.at(q).len() as u64 + 1);
    }
    if use_ipra {
        let mut tasks = Vector::<NatTask>::with_capacity(np);
        for q in 0..np {
            let text: *const String = if pnum[q] == 0 {
                texts.at(ppart[q] as usize)
            } else {
                &none
            };
            let my_scc = l.pkg.ipra_scc[n + q];
            tasks.push(
                NatTask {
                    pk: pk,
                    pk_mut: pk_mut,
                    os: p.build_target,
                    isa: p.arch,
                    fs: pfs.at(q),
                    ds: pds.at(q),
                    text: text,
                    bytes: bytes.index_mut(q),
                    why: pwhys.index_mut(q),
                    ok: oks.index_mut(q),
                    base: base,
                    key: pkeys.index_mut(q),
                    want: want[q],
                    want_h: want_h[q],
                    path: paths.at(q),
                    chash: chash.index_mut(q),
                    reuse: reuse.index_mut(q),
                    written: pwritten.index_mut(q),
                    pub_rc: ppub_rc.index_mut(q),
                    stream_write: stream_write,
                    obj_dir: &shared_odir,
                    share_obj: shared_odir.len() != 0,
                    ipra_ptr: ipra_ptr,
                    ipra_len: ipra_len,
                    piece: q as u32,
                    my_scc: my_scc,
                    my_part: ppart[q],
                },
            );
        }
        let mut sk = Vector::<u128>::with_capacity(np);
        for q in 0..np {
            let sc = l.pkg.ipra_scc[n + q] as u128;
            let sz = (0xFFFFFFFFu64 - pcost[q].min(0xFFFFFFFFu64)) as u128;
            sk.push(sc << 64 | sz << 32 | q as u64);
        }
        sk.sort();
        let mut order = Vector::<u32>::with_capacity(np);
        for i in 0..np {
            order.push((sk[i] & 0xFFFFFFFF) as u32);
        }
        let mut edges = Vector::<u64>::new();
        for q in 0..np {
            let qscc = l.pkg.ipra_scc[n + q];
            let qmod = qscc >> 16;
            let qpart = ppart[q];
            let mark = (np + q) as u32;
            let fs = pfs.at(q);
            for i in 0..fs.len() {
                let d = l.pkg.syms[fs[i] as usize].def;
                if d == lir_ir::NONE {
                    continue;
                }
                let b = &l.pkg.bodies[d as usize];
                for j in 0..b.syms.len() {
                    let cs = b.syms[j] as usize;
                    let ow = l.pkg.ipra_owner[cs];
                    if ow == lir_ir::NONE || ow == q as u32 || ipra_seen[ow as usize] == mark {
                        continue;
                    }
                    let oscc = l.pkg.ipra_scc[n + ow as usize];
                    let omod = oscc >> 16;
                    if omod < qmod || omod == qmod && ppart[ow as usize] == qpart && oscc < qscc {
                        ipra_seen.set(ow as usize, mark);
                        edges.push(ow as u64 << 32 | q as u64);
                    }
                }
            }
            let ds = pds.at(q);
            for i in 0..ds.len() {
                let d = l.pkg.syms[ds[i] as usize].def;
                if d == lir_ir::NONE {
                    continue;
                }
                let dd = l.pkg.data[d as usize];
                for r in dd.relocs..dd.relocs + dd.nrelocs {
                    let cs = l.pkg.relocs[r as usize].sym as usize;
                    let ow = l.pkg.ipra_owner[cs];
                    if ow == lir_ir::NONE || ow == q as u32 || ipra_seen[ow as usize] == mark {
                        continue;
                    }
                    let oscc = l.pkg.ipra_scc[n + ow as usize];
                    let omod = oscc >> 16;
                    if omod < qmod || omod == qmod && ppart[ow as usize] == qpart && oscc < qscc {
                        ipra_seen.set(ow as usize, mark);
                        edges.push(ow as u64 << 32 | q as u64);
                    }
                }
            }
        }
        let mut g = sch::Jobs::from_edges(np, &edges, order);
        for q in 0..np {
            g.cost.set(q, pcost[q]);
        }
        g.sort_cost = true;
        let mut ctx = NatJobCtx { tasks: tasks.as_ptr(), syms: &syms };
        sch::run_jobs_workers(&mut g, p.jobs, nat_job_w, &mut ctx, null);
        *syms.slots.get_mut() = Vector::<Option<nat::ObjScratch>>::new();
        *syms.out_bufs.get_mut() = Vector::<Vector<u8>>::new();
        if tuc_on {
            nat_ipra_write(&ipra_path, &ipra_prev, &l.pkg, &p.modules);
        }
    } else if np != 0 {
        let mut part_cnt = Vector::<u32>::new();
        part_cnt.resize_default(2 * n);
        for q in 0..np {
            let pt = ppart[q] as usize;
            if pt < part_cnt.len() {
                part_cnt.set(pt, part_cnt[pt] + 1);
            }
        }
        let mut tasks = Vector::<NatTask>::with_capacity(np);
        for q in 0..np {
            let text: *const String = if pnum[q] == 0 {
                texts.at(ppart[q] as usize)
            } else {
                &none
            };
            let pt = ppart[q] as usize;
            let task_pk_mut: *mut lir_ir::Package = if pt < part_cnt.len() && part_cnt[pt] == 1 {
                pk_mut
            } else {
                null
            };
            tasks.push(
                NatTask {
                    pk: pk,
                    pk_mut: task_pk_mut,
                    os: p.build_target,
                    isa: p.arch,
                    fs: pfs.at(q),
                    ds: pds.at(q),
                    text: text,
                    bytes: bytes.index_mut(q),
                    why: pwhys.index_mut(q),
                    ok: oks.index_mut(q),
                    base: base,
                    key: pkeys.index_mut(q),
                    want: want[q],
                    want_h: want_h[q],
                    path: paths.at(q),
                    chash: chash.index_mut(q),
                    reuse: reuse.index_mut(q),
                    written: pwritten.index_mut(q),
                    pub_rc: ppub_rc.index_mut(q),
                    stream_write: stream_write,
                    obj_dir: &shared_odir,
                    share_obj: shared_odir.len() != 0,
                    ipra_ptr: null,
                    ipra_len: 0,
                    piece: lir_ir::NONE,
                    my_scc: 0,
                    my_part: lir_ir::NONE,
                },
            );
        }
        let mut g = sch::Jobs::independent(np);
        for q in 0..np {
            g.cost.set(q, pcost[q]);
        }
        g.sort_cost = true;
        let mut ctx = NatJobCtx { tasks: tasks.as_ptr(), syms: &syms };
        sch::run_jobs_workers(&mut g, p.jobs, nat_job_w, &mut ctx, null);
        *syms.slots.get_mut() = Vector::<Option<nat::ObjScratch>>::new();
        *syms.out_bufs.get_mut() = Vector::<Vector<u8>>::new();
    }
    ipra_prev = Map::<String, (u64, String)>::new();
    Global::trim();
    let mut first = Vector::<u32>::with_capacity(2 * n);
    for _ in 0..2 * n {
        first.push(lir_ir::NONE);
    }
    for q in 0..np {
        let part = ppart[q] as usize;
        if first[part] == lir_ir::NONE {
            first.set(part, q as u32);
        }
        if !oks[q] && whys.at(part).len() == 0 {
            whys.set(part, replace(pwhys.index_mut(q), String::new()));
        }
    }
    let mut nc: u64 = 0;
    let mut nn: u64 = 0;
    let mut nr: u64 = 0;
    let mut ok = true;
    for m in 0..n {
        if !*unit.at(m) {
            continue;
        }
        let mut good = whys.at(2 * m).len() == 0 && whys.at(2 * m + 1).len() == 0;
        for part in 2 * m..2 * m + 2 {
            if !done[part] && first[part] == lir_ir::NONE {
                good = false;
            }
        }
        if good {
            isnat.set(m, true);
            nn += 1;
            for k in 0..olds[m] {
                let op = nat_obj_path(root, &p.modules[m].path, true, k);
                let (key, ch) = switch keys.get(&op) {
                    Some(e) => (e.key, e.hash),
                    None => (0u128, 0u64),
                };
                objs.push(
                    NatObj {
                        m: m as ModuleId,
                        own: true,
                        piece: k,
                        bytes: Vector::<u8>::new(),
                        old: true,
                        written: false,
                        pub_rc: 0,
                        key: key,
                        chash: ch,
                    },
                );
            }
            for part in 2 * m..2 * m + 2 {
                if first[part] == lir_ir::NONE {
                    continue;
                }
                let mut q = first[part] as usize;
                while q < np && ppart[q] as usize == part {
                    if reuse[q] != 0 {
                        nr += 1;
                        let b = replace(bytes.index_mut(q), Vector::<u8>::new());
                        objs.push(
                            NatObj {
                                m: m as ModuleId,
                                own: part == 2 * m,
                                piece: pnum[q],
                                bytes: b,
                                old: reuse[q] == 1,
                                written: pwritten[q],
                                pub_rc: ppub_rc[q],
                                key: pkeys[q],
                                chash: chash[q],
                            },
                        );
                    } else if pwritten[q] || bytes.at(q).len() != 0 {
                        let b = replace(bytes.index_mut(q), Vector::<u8>::new());
                        objs.push(
                            NatObj {
                                m: m as ModuleId,
                                own: part == 2 * m,
                                piece: pnum[q],
                                bytes: b,
                                old: false,
                                written: pwritten[q],
                                pub_rc: ppub_rc[q],
                                key: pkeys[q],
                                chash: chash[q],
                            },
                        );
                    }
                    q += 1;
                }
            }
            if stats {
                eprint(
                    "native: {} {}\n",
                    p.modules[m].path.as_str(),
                    if hit.len() != 0 && hit[m] {
                        "replayed"
                    } else {
                        "native"
                    },
                );
            }
            continue;
        }
        nc += 1;
        ok = false;
        let w = if whys.at(2 * m).len() != 0 {
            whys.at(2 * m).as_str()
        } else {
            whys.at(2 * m + 1).as_str()
        };
        eprint("error: module '{}' does not compile: {}\n", p.modules[m].path.as_str(), w);
    }
    if stats {
        eprint(
            "native: {} modules compiled, {} refused, {} objects, {} of them reused, {} ms\n",
            nn + ws_replayed_mods,
            nc,
            np as u64 + ws_reused_objs,
            nr + ws_reused_objs,
            ticks_ms() - t0,
        );
    }
    return ok;
}

fn compile_lir_obj(p: &loader::Package, text: str, what: str, out: &mut Vector<u8>) bool {
    let mut err = String::new();
    let mut ok = false;
    switch lparse::parse(text, &mut err) {
        Some(pk0) => {
            let mut pk = pk0;
            let ready = nat::prepare(&mut pk, p.build_target, p.arch, &mut err);
            let mut fs = Vector::<u32>::new();
            let mut ds = Vector::<u32>::new();
            for i in 0..pk.syms.len() {
                if pk.syms[i].def != lir_ir::NONE {
                    if pk.syms[i].kind == lir_ir::SK_FUNC {
                        fs.push(i as u32);
                    } else {
                        ds.push(i as u32);
                    }
                }
            }
            ok = ready && nat::object(&pk, p.build_target, p.arch, fs[0..fs.len()], ds[0..ds.len()], "", out, &mut err);
        },
        None => {},
    }
    if !ok {
        eprintln("super-c: {} does not compile natively: {}", what, err.as_str());
    }
    return ok;
}

pub(module) fn native_test_main(p: &loader::Package, plan: &TestPlan, out: &mut Vector<u8>) bool {
    let mut text = String::new();
    test_main_lir(p, plan, lay::target_for(p.arch).ptr as u32, &mut text);
    return compile_lir_obj(p, &text, "the test runner's entry", out);
}

/// Native registry object stem (`__sc_registry_n.o`); replaces the C registry in all-native builds.
pub(package) const NAT_REGISTRY: str = "__sc_registry_n";

const fn ctor_section(p: &loader::Package) str<'static> {
    let f = tgt::obj_of(p.build_target).name;
    return if f == "macho" {
        "__DATA,__mod_init_func,mod_init_funcs"
    } else if f == "coff" {
        ".CRT$XCU"
    } else {
        ".init_array"
    };
}

pub(package) fn native_registry_lir(p: &loader::Package, zst: &Vector<u64>, roots: str, has_ct: bool) String {
    let ptr = lay::target_for(p.arch).ptr as u32;
    let int = pick(ptr == 4, "i32", "i64");
    let al: u32 = if ptr == 4 {
        2
    } else {
        3
    };
    let mut t = String::new();
    t.format_into("lir ptr {}\n", ptr);
    for i in 0..zst.len() {
        t.format_into("sym @__sc_zst_{} data global\n", zst[i]);
    }
    let mut names = Vector::<str>::new();
    let mut a: usize = 0;
    for i in 0..roots.len() + 1 {
        if i == roots.len() || roots.byte_at(i) == b' ' {
            if i > a {
                names.push(roots.slice(a, i));
            }
            a = i + 1;
        }
    }
    if names.len() != 0 {
        let sec = ctor_section(p);
        for i in 0..names.len() {
            t.format_into("sym @{} data global ext\n", names[i]);
        }
        t.push_str("sym @__sc_reflect_register fn global ext\nsym @__sc_reflect_roots data local\n");
        t.format_into("sym @__sc_reflect_init fn local\nsym @__sc_reflect_ctor data local used section \"{}\"\n", sec);
        t.push_str("fn @__sc_reflect_init\n  sig () -> void\nb0:\n  v0 = symaddr @__sc_reflect_roots\n");
        t.format_into("  v1 = iconst.{} {}\n", int, names.len());
        t.format_into("  call @__sc_reflect_register(v0, v1) : (ptr, {}) -> void\n  ret\n", int);
        t.format_into("data @__sc_reflect_roots size {} align {} ro", names.len() as u32 * ptr, al);
        for i in 0..names.len() {
            t.format_into(" reloc {} @{}", i as u32 * ptr, names[i]);
        }
        t.format_into("\ndata @__sc_reflect_ctor size {} align {} reloc 0 @__sc_reflect_init\n", ptr, al);
    }
    if tgt::obj_of(p.build_target).name == "coff" && (p.cg & (bman::CG_PROTECT | bman::CG_PROTECT_STRONG | bman::CG_PROTECT_ALL)) != 0 {
        t.push_str("sym @__stack_chk_guard data global ext\nsym @rand_s fn global ext\nsym @abort fn global ext\n");
        t.push_str("sym @__sc_ssp_init fn local\nsym @__sc_ssp_ctor data local used section \".CRT$XCU\"\n");
        t.push_str(
            "fn @__sc_ssp_init\n  sig () -> void\nb0:\n  v0 = symaddr @__stack_chk_guard\n  v1 = call.i32 @rand_s(v0) : (ptr) -> i32\n",
        );
        t.push_str(
            "  v2 = symaddr @__stack_chk_guard+4\n  v3 = call.i32 @rand_s(v2) : (ptr) -> i32\n  v4 = or.i32 v1, v3\n",
        );
        t.push_str("  v5 = iconst.i32 0\n  v6 = icmp.ne v4, v5\n  br v6, b2, b1\nb1:\n  v7 = load.i64 v0 align 3\n");
        t.push_str("  v8 = iconst.i64 -256\n  v9 = and.i64 v7, v8\n  store v9, v0 align 3\n  ret\nb2:\n");
        t.push_str(
            "  call @abort() : () -> void\n  unreachable\ndata @__sc_ssp_ctor size 8 align 3 reloc 0 @__sc_ssp_init\n",
        );
    }
    for i in 0..zst.len() {
        let mut lg: u32 = 0;
        while 1u64 << lg as u64 < zst[i] {
            lg += 1;
        }
        t.format_into("data @__sc_zst_{} size 1 align {}\n", zst[i], lg);
    }
    let levels = p.simd_levels.len() != 0;
    if levels {
        simd_level_init(p, int, &mut t);
    }
    let mut auxv = levels && p.simd_hwcap.len() != 0 && p.find("sc_cpu") < 0;
    if dit_byte(p, has_ct) {
        emit_hwcap_byte(&mut t, ctor_section(p), &mut auxv, "__sc_dit", tgt::DIT_HWCAP_BIT as i64, ptr, al);
    }
    if cbe::sve_byte(p) {
        emit_hwcap_byte(&mut t, ctor_section(p), &mut auxv, "__sc_sve", tgt::SVE_HWCAP_BIT as i64, ptr, al);
    }
    return t;
}

pub(module) fn native_registry(p: &loader::Package, zst: &Vector<u64>, roots: str, has_ct: bool, out: &mut Vector<u8>) bool {
    let t = native_registry_lir(p, zst, roots, has_ct);
    return compile_lir_obj(p, &t, "the registry", out);
}

fn emit_hwcap_byte(t: &mut String, sec: str, auxv: &mut bool, sym: str, bit: i64, ptr: u32, al: u32) {
    if !*auxv {
        t.push_str("sym @getauxval fn global ext\n");
        *auxv = true;
    }
    t.format_into(
        "sym @{} data global\nsym @{}_init fn local\nsym @{}_ctor data local used section \"{}\"\n",
        sym,
        sym,
        sym,
        sec,
    );
    t.format_into(
        "fn @{}_init\n  sig () -> void\nb0:\n  v0 = iconst.i64 16\n  v1 = call.i64 @getauxval(v0) : (i64) -> i64\n",
        sym,
    );
    t.format_into(
        "  v2 = iconst.i64 {}\n  v3 = and.i64 v1, v2\n  v4 = iconst.i64 0\n  v5 = icmp.ne v3, v4\n  v6 = zext.i8 v5\n",
        bit,
    );
    t.format_into("  v7 = symaddr @{}\n  store v6, v7 align 0\n  ret\ndata @{} size 1 align 0\n", sym, sym);
    t.format_into("data @{}_ctor size {} align {} reloc 0 @{}_init\n", sym, ptr, al, sym);
}

fn simd_level_init(p: &loader::Package, int: str, t: &mut String) {
    let n = p.simd_levels.len();
    let sec = ctor_section(p);
    let ptr = lay::target_for(p.arch).ptr as u32;
    let det = p.find("sc_cpu") >= 0;
    let hwcap = !det && p.simd_hwcap.len() != 0;
    let win_a64 = !det && !hwcap && !tgt::isa(p.arch).levels;
    let mut need: u64 = 0;
    for k in 0..n {
        need |= p.simd_levels[k].w[0];
    }
    let x86_rows: [(u8, u32, str<'static>, u8); 32] = [
        (0, 0, "sse3", 0),
        (0, 9, "ssse3", 0),
        (0, 19, "sse4.1", 0),
        (0, 20, "sse4.2", 0),
        (0, 23, "popcnt", 0),
        (0, 13, "cx16", 0),
        (4, 0, "lahf-sahf", 0),
        (0, 28, "avx", 1),
        (1, 5, "avx2", 1),
        (0, 12, "fma", 1),
        (1, 3, "bmi1", 0),
        (1, 8, "bmi2", 0),
        (0, 29, "f16c", 1),
        (4, 5, "lzcnt", 0),
        (0, 22, "movbe", 0),
        (1, 16, "avx512f", 2),
        (1, 30, "avx512bw", 2),
        (1, 28, "avx512cd", 2),
        (1, 17, "avx512dq", 2),
        (1, 31, "avx512vl", 2),
        (2, 1, "avx512vbmi", 2),
        (2, 6, "avx512vbmi2", 2),
        (2, 12, "avx512bitalg", 2),
        (2, 14, "avx512vpopcntdq", 2),
        (2, 11, "avx512vnni", 2),
        (3, 23, "avx512fp16", 2),
        (2, 8, "gfni", 0),
        (2, 9, "vaes", 1),
        (2, 10, "vpclmulqdq", 1),
        (0, 25, "aes", 0),
        (0, 1, "pclmulqdq", 0),
        (1, 21, "avx512ifma", 2),
    ];
    let mut need_zmm = false;
    if !det && !hwcap && !win_a64 {
        for q in 0..32usize {
            if x86_rows[q].3 == 2 {
                let fi = cf::find(x86_rows[q].2, p.arch);
                if fi >= 0 && (need >> fi as u64 & 1) != 0 {
                    need_zmm = true;
                    break;
                }
            }
        }
    }
    let darwin_zmm = need_zmm && tgt::os(p.build_target).darwin;
    t.push_str("sym @__sc_simd_lv data global\nsym @getenv fn global ext\n");
    if det {
        t.push_str("sym @sc_cpu_words fn global\n");
    } else if hwcap {
        t.push_str("sym @getauxval fn global ext\n");
    } else if win_a64 {
        t.push_str("sym @IsProcessorFeaturePresent fn global ext\n");
    } else if darwin_zmm {
        t.push_str("sym @sysctlbyname fn global ext\nsym @__sc_avx512_key data local\n");
    }
    t.format_into(
        "sym @__sc_simd_env data local\nsym @__sc_simd_init fn local\nsym @__sc_simd_ctor data local used section \"{}\"\n",
        sec,
    );
    let slot_sz: u32 = ast::pick(darwin_zmm, 32u32, 16u32);
    t.format_into(
        "fn @__sc_simd_init\n  sig () -> void\n  slot s0 size {} align 3\nb0:\n  v0 = symaddr @__sc_simd_lv\n",
        slot_sz,
    );
    t.format_into(
        "  v1 = symaddr @__sc_simd_env\n  v2 = call.ptr @getenv(v1) : (ptr) -> ptr\n  v3 = ptrtoint.{} v2\n  v4 = iconst.{} 0\n",
        int,
        int,
    );
    t.push_str("  v5 = icmp.ne v3, v4\n  br v5, b1, b3\n");
    t.push_str("b1:\n  v6 = load.i8 v2 align 0\n  v7 = zext.i32 v6\n  v8 = iconst.i32 48\n  v9 = sub.i32 v7, v8\n");
    t.push_str("  v10 = iconst.i32 10\n  v11 = icmp.ult v9, v10\n  br v11, b2, b3\n");
    t.format_into("b2:\n  v12 = iconst.i32 {}\n  v13 = icmp.ult v9, v12\n  v14 = select.i32 v13, v9, v12\n", n);
    t.push_str("  v15 = trunc.i8 v14\n  astore v15, v0 relaxed\n  ret\n");
    let (wa, wb, mut v, first) = if det {
        t.push_str(
            "b3:\n  v16 = slotaddr s0\n  call @sc_cpu_words(v16) : (ptr) -> void\n  v17 = load.i64 v16 align 3\n",
        );
        t.push_str("  v18 = load.i64 v16+8 align 3\n  jmp b4\n");
        (17usize, 18usize, 19usize, 4usize)
    } else if hwcap {
        t.push_str(
            "b3:\n  v16 = iconst.i64 16\n  v17 = call.i64 @getauxval(v16) : (i64) -> i64\n  v18 = iconst.i64 26\n",
        );
        t.push_str("  v19 = call.i64 @getauxval(v18) : (i64) -> i64\n  jmp b4\n");
        (17usize, 19usize, 20usize, 4usize)
    } else if win_a64 {
        let win_rows: [(u32, str<'static>); 9] = [
            (31, "crc"),
            (34, "lse"),
            (45, "rcpc"),
            (43, "dotprod"),
            (67, "fp16"),
            (46, "sve"),
            (47, "sve2"),
            (66, "i8mm"),
            (68, "bf16"),
        ];
        let rdm_fi = cf::find("rdm", p.arch);
        let need_rdm = rdm_fi >= 0 && (need >> rdm_fi as u64 & 1) != 0;
        let neon_fi = cf::find("neon", p.arch);
        let base_w = p.features.w[0] | ast::pick(neon_fi >= 0, 1u64 << neon_fi as u64, 0u64);
        t.format_into("b3:\n  v16 = iconst.i64 {}\n  v17 = iconst.i32 0\n", base_w as i64);
        let mut cur_w: usize = 16;
        let mut nv: usize = 18;
        let mut rdm_src: u64 = 0;
        for q in 0..9usize {
            let (pf, nm) = win_rows[q];
            let fi = cf::find(nm, p.arch);
            if fi < 0 {
                continue;
            }
            let rdm_implies = nm == "dotprod" || nm == "fp16" || nm == "i8mm" || nm == "rcpc";
            if rdm_implies {
                rdm_src |= 1u64 << fi as u64;
            }
            if (need >> fi as u64 & 1) == 0 && !(need_rdm && rdm_implies) {
                continue;
            }
            t.format_into(
                "  v{} = iconst.i32 {}\n  v{} = call.i32 @IsProcessorFeaturePresent(v{}) : (i32) -> i32\n  v{} = icmp.ne v{}, v17\n  v{} = iconst.i64 {}\n  v{} = or.i64 v{}, v{}\n  v{} = select.i64 v{}, v{}, v{}\n",
                nv,
                pf,
                nv + 1,
                nv,
                nv + 2,
                nv + 1,
                nv + 3,
                (1u64 << fi as u64) as i64,
                nv + 4,
                cur_w,
                nv + 3,
                nv + 5,
                nv + 2,
                nv + 4,
                cur_w,
            );
            cur_w = nv + 5;
            nv += 6;
        }
        if need_rdm && rdm_src != 0 {
            t.format_into(
                "  v{} = iconst.i64 {}\n  v{} = and.i64 v{}, v{}\n  v{} = iconst.i64 0\n  v{} = icmp.ne v{}, v{}\n  v{} = iconst.i64 {}\n  v{} = or.i64 v{}, v{}\n  v{} = select.i64 v{}, v{}, v{}\n",
                nv,
                rdm_src as i64,
                nv + 1,
                cur_w,
                nv,
                nv + 2,
                nv + 3,
                nv + 1,
                nv + 2,
                nv + 4,
                (1u64 << rdm_fi as u64) as i64,
                nv + 5,
                cur_w,
                nv + 4,
                nv + 6,
                nv + 3,
                nv + 5,
                cur_w,
            );
            cur_w = nv + 6;
            nv += 7;
        }
        t.format_into("  v{} = iconst.i64 0\n  jmp b4\n", nv);
        (cur_w, nv, nv + 1, 4usize)
    } else {
        t.push_str(
            "b3:\n  v16 = slotaddr s0\n  v17 = iconst.i32 0\n  sys.cpuid v16, v17, v17\n  v18 = load.i32 v16 align 2\n",
        );
        t.push_str("  v19 = iconst.i32 1\n  sys.cpuid v16, v19, v17\n  v20 = load.i32 v16+8 align 2\n");
        t.push_str(
            "  v21 = iconst.i32 7\n  sys.cpuid v16, v21, v17\n  v22 = load.i32 v16+4 align 2\n  v23 = load.i32 v16+8 align 2\n  v24 = load.i32 v16+12 align 2\n  v25 = icmp.uge v18, v21\n",
        );
        t.push_str(
            "  v26 = select.i32 v25, v22, v17\n  v27 = select.i32 v25, v23, v17\n  v28 = select.i32 v25, v24, v17\n",
        );
        t.push_str("  v29 = iconst.i32 -2147483648\n  sys.cpuid v16, v29, v17\n  v30 = load.i32 v16 align 2\n");
        t.push_str(
            "  v31 = iconst.i32 -2147483647\n  sys.cpuid v16, v31, v17\n  v32 = load.i32 v16+8 align 2\n  v33 = icmp.uge v30, v31\n  v34 = select.i32 v33, v32, v17\n",
        );
        t.push_str(
            "  v35 = iconst.i32 134217728\n  v36 = and.i32 v20, v35\n  v37 = icmp.ne v36, v17\n  br v37, b4, b5(v17, v17)\n",
        );
        t.push_str(
            "b4:\n  v38 = sys.xgetbv.i64 v17\n  v39 = trunc.i32 v38\n  v40 = iconst.i32 6\n  v41 = and.i32 v39, v40\n",
        );
        t.push_str("  v42 = icmp.eq v41, v40\n  v43 = zext.i32 v42\n");
        let mut nv: usize = 44;
        let zmm_v = if !need_zmm {
            17usize
        } else {
            t.format_into(
                "  v{} = iconst.i32 224\n  v{} = and.i32 v39, v{}\n  v{} = icmp.eq v{}, v{}\n  v{} = zext.i32 v{}\n",
                nv,
                nv + 1,
                nv,
                nv + 2,
                nv + 1,
                nv,
                nv + 3,
                nv + 2,
            );
            let mut zflag = nv + 3;
            nv += 4;
            if darwin_zmm {
                t.format_into(
                    "  store v17, v16+16 align 2\n  v{} = iconst.i64 4\n  store v{}, v16+24 align 3\n  v{} = symaddr @__sc_avx512_key\n  v{} = ptradd v16+16\n  v{} = ptradd v16+24\n  v{} = iconst.i64 0\n  v{} = inttoptr.ptr v{}\n  v{} = call.i32 @sysctlbyname(v{}, v{}, v{}, v{}, v{}) : (ptr, ptr, ptr, ptr, i64) -> i32\n  v{} = icmp.eq v{}, v17\n  v{} = load.i32 v16+16 align 2\n  v{} = icmp.ne v{}, v17\n  v{} = and.i8 v{}, v{}\n  v{} = zext.i32 v{}\n  v{} = or.i32 v{}, v{}\n",
                    nv,
                    nv,
                    nv + 1,
                    nv + 2,
                    nv + 3,
                    nv + 4,
                    nv + 5,
                    nv + 4,
                    nv + 6,
                    nv + 1,
                    nv + 2,
                    nv + 3,
                    nv + 5,
                    nv + 4,
                    nv + 7,
                    nv + 6,
                    nv + 8,
                    nv + 9,
                    nv + 8,
                    nv + 10,
                    nv + 7,
                    nv + 9,
                    nv + 11,
                    nv + 10,
                    nv + 12,
                    zflag,
                    nv + 11,
                );
                zflag = nv + 12;
                nv += 13;
            }
            t.format_into("  v{} = and.i32 v43, v{}\n", nv, zflag);
            nv += 1;
            nv - 1
        };
        let ymm_p = nv;
        let zmm_p = nv + 1;
        nv += 2;
        let sse2_fi = cf::find("sse2", p.arch);
        let base_w = p.features.w[0] | ast::pick(sse2_fi >= 0, 1u64 << sse2_fi as u64, 0u64);
        t.format_into(
            "  jmp b5(v43, v{})\nb5(v{}: i32, v{}: i32):\n  v{} = iconst.i64 {}\n  v{} = iconst.i32 1\n",
            zmm_v,
            ymm_p,
            zmm_p,
            nv,
            base_w as i64,
            nv + 1,
        );
        let mut cur_w = nv;
        let one_i32 = nv + 1;
        nv += 2;
        let reg_vs: [usize; 5] = [20, 26, 27, 28, 34];
        for q in 0..32usize {
            let (reg_i, bit, nm, st) = x86_rows[q];
            let fi = cf::find(nm, p.arch);
            if fi < 0 || (need >> fi as u64 & 1) == 0 {
                continue;
            }
            let rv = reg_vs[reg_i as usize];
            t.format_into(
                "  v{} = iconst.i32 {}\n  v{} = lshr.i32 v{}, v{}\n  v{} = and.i32 v{}, v{}\n",
                nv,
                bit,
                nv + 1,
                rv,
                nv,
                nv + 2,
                nv + 1,
                one_i32,
            );
            let mut bv = nv + 2;
            nv += 3;
            if st == 1 || st == 2 {
                let sv = ast::pick(st == 1, ymm_p, zmm_p);
                t.format_into("  v{} = and.i32 v{}, v{}\n", nv, bv, sv);
                bv = nv;
                nv += 1;
            }
            t.format_into(
                "  v{} = icmp.ne v{}, v17\n  v{} = iconst.i64 {}\n  v{} = or.i64 v{}, v{}\n  v{} = select.i64 v{}, v{}, v{}\n",
                nv,
                bv,
                nv + 1,
                (1u64 << fi as u64) as i64,
                nv + 2,
                cur_w,
                nv + 1,
                nv + 3,
                nv,
                nv + 2,
                cur_w,
            );
            cur_w = nv + 3;
            nv += 4;
        }
        t.format_into("  v{} = iconst.i64 0\n  jmp b6\n", nv);
        (cur_w, nv, nv + 1, 6usize)
    };
    for i in 0..n {
        let k = n - 1 - i;
        let m = if hwcap {
            [p.simd_hwcap[2 * k], p.simd_hwcap[2 * k + 1]]
        } else {
            p.simd_levels[k].w
        };
        let tb = first + 2 * i;
        let sb = first + 2 * i + 1;
        let nb = ast::pick(i + 1 == n, first + 2 * n, first + 2 * i + 2);
        t.format_into(
            "b{}:\n  v{} = iconst.i64 {}\n  v{} = and.i64 v{}, v{}\n  v{} = icmp.eq v{}, v{}\n",
            tb,
            v,
            m[0] as i64,
            v + 1,
            wa,
            v,
            v + 2,
            v + 1,
            v,
        );
        t.format_into(
            "  v{} = iconst.i64 {}\n  v{} = and.i64 v{}, v{}\n  v{} = icmp.eq v{}, v{}\n",
            v + 3,
            m[1] as i64,
            v + 4,
            wb,
            v + 3,
            v + 5,
            v + 4,
            v + 3,
        );
        t.format_into("  v{} = and.i8 v{}, v{}\n  br v{}, b{}, b{}\n", v + 6, v + 2, v + 5, v + 6, sb, nb);
        t.format_into("b{}:\n  v{} = iconst.i8 {}\n  astore v{}, v0 relaxed\n  ret\n", sb, v + 7, k + 1, v + 7);
        v += 8;
    }
    t.format_into("b{}:\n  ret\n", first + 2 * n);
    t.push_str("data @__sc_simd_lv size 1 align 0\n");
    t.push_str("data @__sc_simd_env size 14 align 0 ro bytes 53435f53494d445f4c4556454c00\n");
    if darwin_zmm {
        t.push_str("data @__sc_avx512_key size 20 align 0 ro bytes 68772e6f7074696f6e616c2e6176783531326600\n");
    }
    t.format_into("data @__sc_simd_ctor size {} align {} reloc 0 @__sc_simd_init\n", ptr, pick(ptr == 4, 2u32, 3u32));
}
