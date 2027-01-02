// Fast incremental workspace replay (`try_fast_package`, `borrowck_mods`).
import driver::emit::core as *;
import driver::emit::native as *;
import driver::emit::prove as *;
import driver::emit::borrowck_lint as *;
import driver::emit::cemit_workers as *;
import driver::emit::cemit_asm as *;
import driver::emit::cemit_pkg as *;
import driver::emit::entry as *;
import link::util as lku;
import stdio;
import stdlib;
import std::platform::clock;
import std::platform::fs;
import std::platform::process;
import graph::items as gitems;
import driver::audit as audit;
import driver::stats as bst;
import lexer::lexer as lex;
import lexer::token as tok;
import ast::ast as *;
import ast::parser as par_ast;
import ast::facts as facts;
import module::loader as loader;
import resolver::resolver as resolver;
import hir::lower as hirl;
import target::table as tgt;
import typechecker::typechecker as tc;
import typechecker::gen_struct as gs;
import borrowck::flow_ir as bfi;
import borrowck::facts as bfx;
import std::parallel::runtime as prt;
import std::parallel::sync as psync;
import std::parallel::atomics as atm;
import ir::core as irc;
import ir::chash as irch;
import ir::lower as irl;
import lir::ct as lct;
import ir::capture as cap;
import ir::inline as inl;
import ir::interp as iri;
import ir::recursion as recur;
import ir::layout as lay;
import ir::cpu_features as cf;
import prove::prove as prv;
import emit::cemit as cbe;
import lir::lower as lw;
import lir::ir as lir_ir;
import lir::config as lcfg;
import lir::chash as ch;
import lir::hold as lhold;
import lir::ocache as oc;
import target::native as nat;
import bindgen::ctarget as ct;
import build_system::manifest as bman;
import build_system::objcache as ocache;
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
import driver::prelude_image as pimg;
import driver::ws_image as wsim;
import driver::util as *;
import driver::extc as *;
import driver::test as *;
import utils::par as par;
import build_system::ext as ext;

fn borrowck_mods(p: &mut loader::Package, mods: &Vector<usize>, keep: *mut irl::Keep) bool {
    let n = p.modules.len();
    publish_checkpoint(p, keep);
    let mut is_in = Vector::<bool>::new();
    is_in.resize_default(n);
    let mut nb: usize = 0;
    let mut bodies = Vector::<usize>::new();
    bodies.resize_default(n);
    for i in 0..mods.len() {
        let m = mods[i];
        is_in.set(m, true);
        let c = irl::module_bodies(p, m);
        bodies.set(m, c);
        nb += c;
    }
    if keep != null {
        unsafe (&mut *keep).reserve_bodies(nb);
        let cirk = p.cir as *mut iri::Interp;
        if cirk != null {
            unsafe (*cirk).keep_view_set(keep);
        }
    }
    let mut jobs = Vector::<BcJob>::new();
    bc_jobs(p, &mut jobs);
    let mut w: usize = 0;
    for j in 0..jobs.len() {
        if is_in[jobs[j].m as usize] {
            jobs.set(w, jobs[j]);
            w += 1;
        }
    }
    jobs.truncate(w);
    if jobs.len() == 0 {
        return true;
    }
    let par = p.jobs != 1 && jobs.len() > 1;
    if par {
        set_stage_locks(p, true);
    }
    let ni = p.idx().items.len();
    let mut outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(ni);
    for _ in 0..ni {
        outs.push(Option::<Box<diag::Errors>>::None);
    }
    let nw_bc = p.jobs.max(1) as usize;
    let mut bc_slots_vec = Vector::<Option<BcSlot>>::with_capacity(nw_bc);
    for _ in 0..nw_bc {
        bc_slots_vec.push(Option::<BcSlot>::None);
    }
    let slots = UnsafeCell::<Vector<Option<BcSlot>>>::new(bc_slots_vec);
    let memos = if par {
        Some(bfx::SharedMemos::new(p))
    } else {
        Option::<bfx::SharedMemos>::None
    };
    let mut mod_left = Vector::<u32>::new();
    mod_left.resize_default(n);
    for j in 0..jobs.len() {
        let mj = jobs[j].m as usize;
        mod_left.set(mj, mod_left[mj] + 1);
    }
    let mut st = BcStage {
        p: p,
        jobs: &jobs,
        outs: outs.index_mut(0),
        slots: &slots,
        mod_left: mod_left.as_mut_ptr(),
        master: keep,
        nbodies: bodies.as_ptr(),
        validate: false,
        stream_release: false,
        memos: switch &memos {
            Some(m) => m,
            None => null,
        },
    };
    let mut gj = sch::Jobs::independent(jobs.len());
    for j in 0..jobs.len() {
        let mj = jobs[j].m as usize;
        let tot_it = (p.idx().mod_items[mj + 1] - p.idx().mod_items[mj]).max(1) as u64;
        let ch_it = (jobs[j].hi - jobs[j].lo).max(1) as u64;
        gj.cost.set(j, (p.modules[mj].source.len() as u64 * ch_it + tot_it - 1) / tot_it);
    }
    gj.sort_cost = true;
    sch::run_jobs_workers(
        &mut gj,
        if par {
            p.jobs
        } else {
            1
        },
        bc_job_w,
        &mut st,
        null,
    );
    if par {
        set_stage_locks(p, false);
    }
    let mut ok = true;
    for i in 0..ni {
        if let Some(e) = &outs[i] {
            if e.deref().has_errors() {
                ok = false;
                break;
            }
        }
    }
    return ok;
}

const fn vec_contains_usize(v: &Vector<usize>, x: usize) bool {
    for i in 0..v.len() {
        if v[i] == x {
            return true;
        }
    }
    return false;
}

const fn count_method_used(p: &loader::Package) u64 {
    let mut total: u64 = 0;
    for i in 0..p.method_used.len() {
        let row = p.method_used.at(i);
        for j in 0..row.len() {
            total += row[j] as u64;
        }
    }
    return total;
}

const fn vec_contains_u64_pair_at(v: &Vector<u64>, off: usize, key: u64) bool {
    let mut i: usize = off;
    while i < v.len() {
        if v[i] == key {
            return true;
        }
        i += 2;
    }
    return false;
}

fn ws_bail(tag: str) i32 {
    if stdlib::getenv("SC_WS_TRACE") != null {
        eprint("ws_fast bail: {}\n", tag);
    }
    return -1;
}

/// Attempt a surgical incremental rebuild from `<gen_root>/.ws_image` when only body-only edits
/// occurred in a small set of user modules. Returns `0` on success (leaving updated `p` ready for
/// `stamp_write`), or `-1` when the caller must fall back to the full compilation pipeline.
pub(package) fn try_fast_package(
    p_out: &mut loader::Package,
    std_dir: str,
    root_file: str,
    target: i32,
    lint: bool,
    ce_steps: u32,
    ce_mem: u64,
    sink: *mut EmitSink,
) i32 {
    if sink == null || p_out.gen_root.len() == 0 || !nat::supported(target, p_out.arch) {
        return -1;
    }
    let verbose = stdlib::getenv("SC_CEMIT_STATS") != null;
    let t0 = ticks_ms();
    let mut tp = t0;
    let mut p_cfg = p_out.settings_copy();
    p_cfg.native = true;
    p_cfg.lir_opt = false;
    p_cfg.cg = bman::cg_effective(p_cfg.opt, p_cfg.cg_on, p_cfg.cg_off);
    p_cfg.ce_steps = ce_steps;
    p_cfg.ce_mem = ce_mem;
    p_cfg.std_internals = p_out.std_internals;
    p_cfg.prove_steps = p_out.prove_steps;
    p_cfg.lib_build = p_out.lib_build;
    p_cfg.lib_exports_c = p_out.lib_exports_c;
    p_cfg.no_trusted_code = p_out.no_trusted_code.clone();
    p_cfg.forbid_capabilities = p_out.forbid_capabilities.clone();
    p_cfg.shard_rules.reserve(p_out.shard_rules.len());
    for i in 0..p_out.shard_rules.len() {
        let sr = p_out.shard_rules.at(i);
        p_cfg.shard_rules.push(loader::ShardRule { module: sr.module.clone(), tus: sr.tus, insts: sr.insts });
    }
    let key = wsim::ws_key(&p_cfg, std_dir, root_file, target, lint);
    let mut plan = switch wsim::probe_header(&p_out.gen_root, key, &mut p_cfg, target) {
        Some(pl) => pl,
        None => {
            return -1;
        },
    };
    let jobs = p_out.jobs;
    let mut p = p_out.settings_copy();
    p.native = true;
    p.lir_opt = false;
    p.cg = p_cfg.cg;
    p.std_internals = p_out.std_internals;
    p.prove_steps = p_out.prove_steps;
    p.lib_build = p_out.lib_build;
    p.lib_exports_c = p_out.lib_exports_c;
    p.no_trusted_code = p_out.no_trusted_code.clone();
    p.forbid_capabilities = p_out.forbid_capabilities.clone();
    p.shard_rules.reserve(p_out.shard_rules.len());
    for i in 0..p_out.shard_rules.len() {
        let sr = p_out.shard_rules.at(i);
        p.shard_rules.push(loader::ShardRule { module: sr.module.clone(), tus: sr.tus, insts: sr.insts });
    }
    p.gen_root = p_out.gen_root.clone();
    p.prove_dir = p_out.prove_dir.clone();
    p.obj_dir = p_out.obj_dir.clone();
    p.jobs = jobs;
    p.ce_steps = ce_steps;
    p.ce_mem = ce_mem;
    let mut cirv = iri::interp_master((&mut p) as *mut loader::Package, ce_steps, ce_mem);
    p.cir = &mut cirv;
    let mut extra = wsim::WsExtra::new();
    if !wsim::load_payload(&plan, &mut p, &mut cirv, &mut extra, jobs) {
        return ws_bail("load_payload");
    }
    defer {
        if jobs != 1 {
            prt::shutdown();
        }
    }
    let n = p.modules.len();
    // Gate 1: changed functions must not live in `__inst.o`, be kept inline callees, CTFE-read,
    // or have their body read by another module's proof.
    for c in 0..plan.parsed.len() {
        let pc = plan.parsed.at(c);
        let m = pc.m;
        if extra.prove_xmod.contains(&(m as u64 << 32 | NODE_NONE as u64)) {
            return ws_bail("gate1_prove_read");
        }
        for k in 0..pc.changed_fns.len() {
            let nid = pc.changed_fns[k];
            let fk = m as u64 << 32 | nid as u64;
            let d = DefId { module: m as ModuleId, node: nid };
            if extra.late_seeds.contains(&fk) || extra.inls.keeps(d) || extra.inls.vec_ix.contains_key(&fk) || p.gen_synth_items.contains(
                &fk,
            ) {
                return ws_bail("gate1_inline_or_late");
            }
            if extra.prove_xmod.contains(&fk) {
                return ws_bail("gate1_prove_read");
            }
            if vec_contains_u64_pair_at(p.ce_breads.get_ref(), 1, fk) || vec_contains_u64_pair_at(
                p.ce_vals.get_ref(),
                0,
                fk,
            ) {
                return ws_bail("gate1_ctfe");
            }
        }
    }
    bst::mark(bst::B_LOAD);
    stage_ms(verbose, &mut tp, "fast load");
    let old_stamp_hash = p.stamp_hash;
    let mut emit_mods = Vector::<usize>::with_capacity(plan.changed.len() + 1);
    for c in 0..plan.parsed.len() {
        let pc = plan.parsed.index_mut(c);
        let m = pc.m;
        emit_mods.push(m);
        let old_gt = p.modules[m].ast.get_ref().gt.p;
        let _ = replace(p.modules[m].ast.get_mut(), replace(&mut pc.ast, Ast::new(0)));
        p.modules[m].ast.get_mut().module = m as ModuleId;
        p.modules[m].ast.get_mut().gt.p = old_gt;
        p.modules[m].source = replace(&mut pc.source, String::new());
        p.modules[m].orig_src_len = 0xFFFFFFFF;
        p.modules[m].src_id = pc.src_id;
        p.modules[m].tok_id = pc.tok_id;
        p.modules[m].loc_tok_id = pc.loc_tok_id;
        p.modules[m].mtime = pc.mtime;
        gitems::refresh_body_hi(&mut p, m);
        p.reset_module_states(m);
    }
    p.lines = Vector::<Vector<u32>>::new();
    // Recompute stamped self-hashes when building the compiler itself; add `driver::util` if changed.
    stamp_source_hashes(&mut p);
    let mut stamp_added = false;
    if p.stamp_mod >= 0 && p.stamp_hash != old_stamp_hash {
        let u = p.stamp_mod as usize;
        if !vec_contains_usize(&emit_mods, u) {
            let mut src_u = p.modules[u].source.clone();
            let file_u = p.modules[u].file.clone();
            let mut lx = lex::Lexer::new(&mut src_u, &file_u);
            lx.scan_tokens();
            if lx.has_errors() {
                return -1;
            }
            let mut ps = par_ast::Parser::new(lx.take_tokens(), &src_u, &file_u);
            ps.build_ast();
            if ps.has_errors() {
                return -1;
            }
            let old_gt = p.modules[u].ast.get_ref().gt.p;
            let _ = replace(p.modules[u].ast.get_mut(), ps.take_ast());
            p.modules[u].ast.get_mut().module = u as ModuleId;
            p.modules[u].ast.get_mut().gt.p = old_gt;
            p.modules[u].source = src_u;
            p.platform_filter_module(u, target);
            gitems::refresh_body_hi(&mut p, u);
            p.reset_module_states(u);
            emit_mods.push(u);
            stamp_added = true;
        }
    }
    p.refresh_gen_syntax();
    if !audit::check_no_trusted_code(&mut p) || !audit::check_forbid_capabilities(&mut p) {
        return -1;
    }
    // Snapshot cross-module typecheck side effects before checking `emit_mods`.
    let mu0 = count_method_used(&p);
    let am0 = p.always_methods.len();
    let cs0 = p.c_shaped.len();
    let mut ra0 = Vector::<Vector<u8>>::with_capacity(emit_mods.len());
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        let i0 = p.idx().mod_items[m] as usize;
        let i1 = p.idx().mod_items[m + 1] as usize;
        let mut rv = Vector::<u8>::with_capacity(i1 - i0);
        for it in i0..i1 {
            rv.push(
                if it < p.sched.ret_attr.len() {
                    p.sched.ret_attr[it]
                } else {
                    0
                },
            );
        }
        ra0.push(rv);
    }
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        let want_lint = lint && lint_reported(&p, m, -1);
        if !resolve_module(&mut p, m, want_lint, null) {
            return -1;
        }
    }
    if p.lint_warnings != 0 {
        return -1;
    }
    bst::mark(bst::B_RESOLVE);
    stage_ms(verbose, &mut tp, "fast resolve");
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        let pkg = (&mut p) as *mut loader::Package;
        let want_lint = lint && lint_reported(&p, m, -1);
        {
            let mm = &mut p.modules[m];
            let mut t = tc::TypeChecker::new(mm.ast.get_mut(), &mm.source, pkg);
            t.lint = want_lint;
            t.check();
            t.bc_record_ret_attr();
            if t.has_errors() || t.errors.has_warnings() {
                return -1;
            }
        }
        let a = p.modules[m].ast.get_ref();
        if a.has_gen_syntax {
            return ws_bail("has_gen_syntax");
        }
        let mut ferrs = diag::Errors::new();
        feature_errors(&p, m, &mut ferrs);
        if ferrs.has_errors() {
            return ws_bail("feature_errs");
        }
        p.set_module_states(m, loader::IS_CHECKED);
    }
    // Discharge foreign, conformance, and demand-use obligations for `emit_mods`.
    {
        let mut starts = Vector::<u32>::new();
        starts.resize_default(n);
        let mut ends = Vector::<u32>::with_capacity(n);
        let mut any_emit_obs = false;
        for m in 0..n {
            ends.push(p.modules[m].ast.get_ref().proj_obs.len() as u32);
        }
        for i in 0..emit_mods.len() {
            let m = emit_mods[i];
            if ends[m] != 0 {
                any_emit_obs = true;
            }
            let pkg = (&mut p) as *mut loader::Package;
            let mm = &mut p.modules[m];
            let mut t = tc::TypeChecker::new(mm.ast.get_mut(), &mm.source, pkg);
            let _ = t.discharge_foreign_obligations(&starts);
            if t.has_errors() {
                return ws_bail("foreign_obs");
            }
        }
        if any_emit_obs {
            let mut starts_em = Vector::<u32>::with_capacity(n);
            for m in 0..n {
                starts_em.push(ends[m]);
            }
            for i in 0..emit_mods.len() {
                starts_em.set(emit_mods[i], 0);
            }
            for m in 0..n {
                if !p.modules[m].has_ast {
                    continue;
                }
                let pkg = (&mut p) as *mut loader::Package;
                let mm = &mut p.modules[m];
                let mut t = tc::TypeChecker::new(mm.ast.get_mut(), &mm.source, pkg);
                t.discharge_conformance_obligations(&starts_em, &ends);
                if t.has_errors() {
                    return ws_bail("conformance_obs");
                }
            }
        }
        for i in 0..emit_mods.len() {
            let m = emit_mods[i];
            if p.modules[m].ast.get_ref().dmd_uses.len() == 0 {
                continue;
            }
            let pkg = (&mut p) as *mut loader::Package;
            let mm = &mut p.modules[m];
            let mut t = tc::TypeChecker::new(mm.ast.get_mut(), &mm.source, pkg);
            t.run_dmd_uses();
            if t.has_errors() {
                return ws_bail("dmd_uses");
            }
        }
    }
    gs::materialize_caller_locations(&mut p);
    if cirv.body_miss_n != 0 || count_method_used(&p) != mu0 || p.always_methods.len() != am0 || p.c_shaped.len() != cs0 {
        return ws_bail("tc_side_effects");
    }
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        let i0 = p.idx().mod_items[m] as usize;
        let i1 = p.idx().mod_items[m + 1] as usize;
        for it in i0..i1 {
            let cur = if it < p.sched.ret_attr.len() {
                p.sched.ret_attr[it]
            } else {
                0
            };
            if cur != ra0.at(i)[it - i0] {
                return ws_bail("ret_attr");
            }
        }
    }
    bst::mark(bst::B_TYPECHECK);
    stage_ms(verbose, &mut tp, "fast typecheck");
    // Verify coroutine/cancellation scan summaries for `emit_mods` are unchanged and remap spans.
    {
        let cx = p.reach_ctx();
        for i in 0..emit_mods.len() {
            let m = emit_mods[i];
            let mh = plan.hdr.mods.at(m);
            let sc = p.co_scan(m, &cx);
            let new_h = wsim::co_scan_hash(&sc);
            if mh.co_scan_hash == 0 || new_h != mh.co_scan_hash {
                if stdlib::getenv("SC_WS_TRACE") != null {
                    eprint(
                        "ws_fast co_scan mismatch mod={} ({}): old={} new={} d_span={} c_row={}\n",
                        m,
                        p.modules[m].path.as_str(),
                        mh.co_scan_hash,
                        new_h,
                        sc.d_span.len(),
                        sc.c_row.len(),
                    );
                }
                return ws_bail("co_scan_hash");
            }
            let mut fi: usize = 0;
            for j in 0..p.co_fnv.len() {
                if (p.co_fnv[j] >> 32) as usize != m {
                    continue;
                }
                if fi >= mh.co_fnv_idx.len() {
                    return ws_bail("co_fnv_idx");
                }
                let di = mh.co_fnv_idx[fi] as usize;
                if di >= sc.d_node.len() {
                    return ws_bail("co_fnv_idx");
                }
                p.co_fnv.set(j, m as u64 << 32 | sc.d_node[di] as u64);
                fi += 1;
            }
            if fi != mh.co_fnv_idx.len() {
                return ws_bail("co_fnv_idx");
            }
            if m < p.co_spans.len() {
                let cs = p.co_spans.index_mut(m);
                cs.truncate(0);
                for j in 0..mh.co_mark_idx.len() {
                    let di = mh.co_mark_idx[j] as usize;
                    if di >= sc.d_span.len() {
                        return ws_bail("co_mark_idx");
                    }
                    cs.push(sc.d_span[di]);
                }
                cs.sort();
            }
            if m < p.cancel_marks.len() {
                let cm = p.cancel_marks.index_mut(m);
                cm.clear();
                for j in 0..mh.cancel_mark_idx.len() {
                    let di = mh.cancel_mark_idx[j] as usize;
                    if di >= sc.c_row.len() {
                        return ws_bail("cancel_mark_idx");
                    }
                    cm.insert(sc.c_row[di]);
                }
            }
        }
    }
    cirv.all_typed = true;
    cirv.record_folds = true;
    let mut irkeep = irl::Keep::new();
    if !borrowck_mods(&mut p, &emit_mods, &mut irkeep) {
        return -1;
    }
    bst::mark(bst::B_BORROWCK);
    stage_ms(verbose, &mut tp, "fast borrowck");
    // Flush any deferred asserts/consts triggered by `emit_mods`.
    let bm = cirv.body_mark();
    let pv = (&mut p) as *mut loader::Package;
    cirv.flush_asserts(flush_assert_err, pv);
    flush_inst_asserts(&mut p);
    cirv.flush_consts(flush_const_err, pv);
    if !p.ok || cirv.body_miss_n != 0 || cirv.fold_errs.len() != 0 {
        return -1;
    }
    // Check capture summaries and inline-store eligibility on kept bodies of `emit_mods`.
    let mut scratch_raw = Vector::<u8>::new();
    let mut scratch_body = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    for k in 0..irkeep.kept.len() {
        let own = irkeep.kept.at(k).owner;
        if own.node == NODE_NONE || Ast::in_body(own.node) {
            continue;
        }
        let kb = irkeep.body_or_unpack(k, &mut scratch_raw, &mut scratch_body);
        if !extra.caps.body_matches(&p, kb) {
            return ws_bail("capture_mismatch");
        }
    }
    for c in 0..plan.parsed.len() {
        let pc = plan.parsed.at(c);
        let m = pc.m;
        let a = p.module_ast_const(m as ModuleId);
        for k in 0..pc.changed_fns.len() {
            let nid = pc.changed_fns[k];
            if a.attr_of(nid, AttrKind::ATTR_PROVE_EXHAUSTIVE) != null || a.attr_of(nid, AttrKind::ATTR_REFINES) != null {
                return ws_bail("prove_attr");
            }
            if let Some(ix) = irkeep.ix.get(&skey_mix(0, m as u64 << 32 | nid as u64)) {
                let lw = irkeep.kept.at((*ix) as usize);
                let kb = irkeep.body_or_unpack((*ix) as usize, &mut scratch_raw, &mut scratch_body);
                for ci in 0..kb.contracts.len() {
                    if kb.contracts[ci].kind == ast::CT_DECREASES {
                        return ws_bail("decreases");
                    }
                }
                if inl::would_keep(&p, kb, lw.closures.len()) {
                    return ws_bail("inline_size_ok");
                }
            }
        }
    }
    // Recursion check on `emit_mods`.
    let mut comp = Vector::<u32>::new();
    {
        let mut rep = Vector::<bool>::new();
        rep.resize_default(n);
        for i in 0..emit_mods.len() {
            rep.set(emit_mods[i], true);
        }
        if !recur::check_kept(&p, &irkeep, &rep, &rep, &mut comp) {
            return -1;
        }
    }
    // Contract proving on `emit_mods`, checking and updating `__sc_prove` / `.prove/`.
    p.cap_store = &extra.caps;
    defer {
        p.cap_store = null;
    }
    if (p.cg & bman::CG_NO_PROVE) == 0 && prv::any_contracts(&p) {
        let mut skip = Vector::<bool>::with_capacity(n);
        let mut is_em = Vector::<bool>::with_capacity(n);
        for _ in 0..n {
            skip.push(true);
            is_em.push(false);
        }
        for i in 0..emit_mods.len() {
            skip.set(emit_mods[i], false);
            is_em.set(emit_mods[i], true);
        }
        let emit_kept_len = irkeep.kept.len();
        let mut facts = Vector::<u64>::new();
        let pid = prover_id();
        let p_cache = pid != 0 && extra.prove_base_k.len() == 2 * n && (p.gen_root.len() != 0 || p.prove_dir.len() != 0);
        let mut mnames = Vector::<String>::new();
        let mut by_file = Map::<u64, usize>::new();
        let mut em_k1 = Vector::<u64>::new();
        let mut em_k2 = Vector::<u64>::new();
        let mut p_path = String::new();
        let mut old_prove_txt = String::new();
        if p_cache {
            let cwd = process::current_dir().unwrap_or(String::new());
            let rcwd = if cwd.len() != 0 {
                loader::real_path_of(&cwd)
            } else {
                String::new()
            };
            let mut mh_id = Vector::<u64>::with_capacity(n);
            mnames.reserve(n);
            for m in 0..n {
                let nm = prove_mod_name(&p, m, &cwd, &rcwd);
                let h = fnv_cont(FNV_BASIS, &nm);
                by_file.insert(h, m);
                mh_id.push(h);
                mnames.push(nm);
            }
            let mut pre_n: usize = 0;
            if p.carry.prove_mh.len() > 0 && p.carry.prove_mh.len() <= n {
                let cand = p.carry.prove_mh.len();
                let mut ok_pre = true;
                for m in 0..cand {
                    if mh_id[m] != p.carry.prove_mh[m] {
                        ok_pre = false;
                        break;
                    }
                }
                if ok_pre {
                    pre_n = cand;
                }
            }
            let sym_map = irch::build_sym_table(&p, &mh_id, pre_n);
            let mut body_h = Vector::<u64>::with_capacity(emit_kept_len);
            let mut tcache = Map::<u32, u64>::new();
            for k in 0..emit_kept_len {
                body_h.push(
                    irch::body_hash(
                        &p,
                        irkeep.body_or_unpack(k, &mut scratch_raw, &mut scratch_body),
                        &mh_id,
                        &sym_map,
                        &mut tcache,
                    ),
                );
            }
            let mut members = Map::<u32, u64>::new();
            for k in 0..emit_kept_len {
                if k < comp.len() && comp[k] != recur::NONE {
                    let o = irkeep.kept.at(k).owner;
                    let h = ch::splitmix(skey_mix(mh_id[o.module as usize], o.node) ^ body_h[k] ^ 0x632BE59BD9B4E019u64);
                    let c = members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0);
                    members.insert(comp[k], c.wrapping_add(h));
                }
            }
            em_k1.resize_default(emit_mods.len());
            em_k2.resize_default(emit_mods.len());
            for i in 0..emit_mods.len() {
                let m = emit_mods[i];
                em_k1.set(i, extra.prove_base_k[2 * m]);
                em_k2.set(i, extra.prove_base_k[2 * m + 1]);
            }
            let mut seen_sc = Set::<u64>::new();
            for k in 0..emit_kept_len {
                let kb = irkeep.kept.at(k);
                let bm = kb.module as usize;
                let mut h = ch::splitmix(skey_mix(mh_id[kb.owner.module as usize], kb.owner.node) ^ body_h[k]);
                if k < comp.len() && comp[k] != recur::NONE {
                    h = h ^ ch::splitmix(members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0));
                }
                if extra.prove_std_ch.len() != 0 && kb.nblocks != 0 {
                    let b = irkeep.body_or_unpack(k, &mut scratch_raw, &mut scratch_body);
                    let mut sc: u64 = 0;
                    for bi in 0..b.blocks_len() {
                        let t = b.block_ref(bi as u32).term;
                        if t.kind == irc::TM_CALL && t.callee.node != NODE_NONE && (t.callee.node & NODE_BODY) == 0 {
                            let ck = t.callee.module as u64 << 32 | t.callee.node as u64;
                            if !seen_sc.contains(&ck) {
                                if let Some(sv) = extra.prove_std_ch.get(&ck) {
                                    seen_sc.insert(ck);
                                    sc = sc.wrapping_add(
                                        ch::splitmix(skey_mix(mh_id[t.callee.module as usize], t.callee.node) ^ *sv),
                                    );
                                }
                            }
                        }
                    }
                    if sc != 0 {
                        seen_sc.clear();
                        h = h ^ ch::splitmix(sc ^ 0x5354445F43543031u64);
                    }
                }
                for i in 0..emit_mods.len() {
                    if emit_mods[i] == bm {
                        em_k1.set(i, em_k1[i].wrapping_add(h));
                        em_k2.set(i, em_k2[i].wrapping_add(ch::splitmix(h ^ 0xC2B2AE3D27D4EB4Fu64)));
                        break;
                    }
                }
            }
            if p.gen_root.len() != 0 {
                p_path = build_out_path(&p.gen_root, PROVE_RECORD, "");
                let old_raw = loader::read_file(&p_path).unwrap_or(String::new());
                if let Some(old) = verify_record(&old_raw) {
                    old_prove_txt = String::from_str(old);
                    let mut have = Map::<u64, u64>::new();
                    let mut bad = Set::<u64>::new();
                    for line in old.split("\n") {
                        if line.len() == 0 || line.starts_with("p ") {
                            continue;
                        }
                        if line.starts_with("@d ") {
                            let r0 = line.slice(3, line.len());
                            let s0 = r0.find(" ");
                            if s0 < 0 {
                                continue;
                            }
                            let r1 = r0.slice(s0 as usize + 1, r0.len());
                            let s1 = r1.find(" ");
                            if s1 < 0 {
                                continue;
                            }
                            let r2 = r1.slice(s1 as usize + 1, r1.len());
                            let s2 = r2.find(" ");
                            if s2 < 0 {
                                continue;
                            }
                            let file = r2.slice(s2 as usize + 1, r2.len());
                            switch (
                                parse_hex64(r0.slice(0, s0 as usize)),
                                parse_hex64(r1.slice(0, s1 as usize)),
                                parse_hex64(r2.slice(0, s2 as usize))
                            ) {
                                (Some(k1), Some(node), Some(h)) => {
                                    let dm = lookup_mod_file(&by_file, &mnames, file);
                                    if dm == usize::MAX || is_em[dm] {
                                        bad.insert(k1);
                                        continue;
                                    }
                                    let dk = dm as u64 << 32 | node;
                                    let got = extra.prove_read_h.get(&dk).map(|x: &u64| *x).unwrap_or(0);
                                    if h == 0 || got != h {
                                        bad.insert(k1);
                                    }
                                },
                                _ => {},
                            }
                            continue;
                        }
                        let f = line.find(" ");
                        if f < 0 {
                            continue;
                        }
                        let at = f as usize;
                        switch (parse_hex64(line.slice(0, at)), parse_hex64(line.slice(at + 1, line.len()))) {
                            (Some(a), Some(b)) => {
                                have.insert(a, b);
                            },
                            _ => {},
                        }
                    }
                    let mut hit_keys = Set::<u64>::new();
                    for i in 0..emit_mods.len() {
                        if let Some(b) = have.get(&em_k1[i]) {
                            if *b == em_k2[i] && !bad.contains(&em_k1[i]) {
                                skip.set(emit_mods[i], true);
                                hit_keys.insert(em_k1[i]);
                            }
                        }
                    }
                    if hit_keys.len() != 0 {
                        for line in old.split("\n") {
                            if !line.starts_with("p ") {
                                continue;
                            }
                            let r0 = line.slice(2, line.len());
                            let s0 = r0.find(" ");
                            if s0 < 0 {
                                continue;
                            }
                            let r1 = r0.slice(s0 as usize + 1, r0.len());
                            let s1 = r1.find(" ");
                            if s1 < 0 {
                                continue;
                            }
                            let r2 = r1.slice(s1 as usize + 1, r1.len());
                            let s2 = r2.find(" ");
                            if s2 < 0 {
                                continue;
                            }
                            let file = r2.slice(s2 as usize + 1, r2.len());
                            switch (
                                parse_hex64(r0.slice(0, s0 as usize)),
                                parse_hex64(r1.slice(0, s1 as usize)),
                                parse_hex64(r2.slice(0, s2 as usize))
                            ) {
                                (Some(k1), Some(node), Some(pay)) => {
                                    if !hit_keys.contains(&k1) {
                                        continue;
                                    }
                                    let om = lookup_mod_file(&by_file, &mnames, file);
                                    if om == usize::MAX {
                                        continue;
                                    }
                                    if let Some(k) = irkeep.ix.get(&skey_mix(0, om as u64 << 32 | node)) {
                                        if (*k) as usize < emit_kept_len && fact_valid(
                                            irkeep.body_or_unpack((*k) as usize, &mut scratch_raw, &mut scratch_body),
                                            pay,
                                        ) {
                                            facts.push(*k << 32 | pay);
                                        }
                                    }
                                },
                                _ => {},
                            }
                        }
                    }
                }
            }
            if p.prove_dir.len() != 0 {
                for i in 0..emit_mods.len() {
                    let m = emit_mods[i];
                    if skip[m] {
                        continue;
                    }
                    let rec_p = shared_record(&p, em_k1[i], em_k2[i]);
                    if let Some(raw_t) = loader::read_file(&rec_p) {
                        if let Some(text) = verify_record(&raw_t) {
                            let mut ok_d = true;
                            for line in text.split("\n") {
                                if !line.starts_with("@d ") {
                                    continue;
                                }
                                let r0 = line.slice(3, line.len());
                                let s0 = r0.find(" ");
                                if s0 < 0 {
                                    ok_d = false;
                                    break;
                                }
                                let r1 = r0.slice(s0 as usize + 1, r0.len());
                                let s1 = r1.find(" ");
                                if s1 < 0 {
                                    ok_d = false;
                                    break;
                                }
                                let file = r1.slice(s1 as usize + 1, r1.len());
                                switch (parse_hex64(r0.slice(0, s0 as usize)), parse_hex64(r1.slice(0, s1 as usize))) {
                                    (Some(node), Some(h)) => {
                                        let dm = lookup_mod_file(&by_file, &mnames, file);
                                        if dm == usize::MAX || is_em[dm] {
                                            ok_d = false;
                                            break;
                                        }
                                        let dk = dm as u64 << 32 | node;
                                        let got = extra.prove_read_h.get(&dk).map(|x: &u64| *x).unwrap_or(0);
                                        if h == 0 || got != h {
                                            ok_d = false;
                                            break;
                                        }
                                    },
                                    _ => {
                                        ok_d = false;
                                        break;
                                    },
                                }
                            }
                            if ok_d {
                                skip.set(m, true);
                                shared_facts(&irkeep, &by_file, &mnames, text, &mut facts);
                            }
                        }
                    }
                }
            }
        }
        let mut to_prove: usize = 0;
        for i in 0..emit_mods.len() {
            if !skip[emit_mods[i]] {
                to_prove += 1;
            }
        }
        if verbose {
            eprint("prove: {} to prove, {} from the proof record, {} workers\n", to_prove, n - to_prove, p.jobs);
        }
        if to_prove != 0 {
            let mut omi = Map::<u64, bool>::new();
            if !wsim::unpack_prove_blob(&extra.prove_blob, &is_em, &mut irkeep, &mut omi) {
                return -1;
            }
            if !wsim::fill_prove_callees(&p, &is_em, emit_kept_len, &extra.inls, &mut irkeep) {
                return ws_bail("prove_missing_callee");
            }
            while comp.len() < irkeep.kept.len() {
                comp.push(0xFFFFFFFFu32);
            }
            let skip_body = Vector::<bool>::new();
            let mut held = Vector::<bool>::with_capacity(n);
            held.resize_default(n);
            let mut fresh = Vector::<u64>::new();
            let mut walked = Vector::<Vector<u64>>::new();
            let mut bread = Vector::<Vector<u64>>::new();
            let mut bheld = Vector::<bool>::new();
            let mut warned: u32 = 0;
            let mut pl = loader::ProofLint { spent: 0, hints: Vector::<loader::ProofHint>::new() };
            if !run_prove_kept(
                &mut p,
                &irkeep,
                &comp,
                &skip,
                skip_body.as_slice()[0..0],
                Some(&omi),
                &mut held,
                &mut fresh,
                &mut walked,
                false,
                &mut bread,
                &mut bheld,
                &mut warned,
                &mut pl,
            ) {
                return 1;
            }
            facts.extend_copy(&fresh);
            // Persist newly proved module records to `.prove/` and `__sc_prove` when all
            // cross-module reads have known hashes.
            if p_cache {
                let mut add_k1 = Set::<u64>::new();
                let mut add_tree = String::new();
                for i in 0..emit_mods.len() {
                    let m = emit_mods[i];
                    if skip[m] || !held[m] {
                        continue;
                    }
                    let mut own_r = Vector::<u64>::new();
                    let mut reads_ok = true;
                    if m < walked.len() {
                        for j in 0..walked[m].len() {
                            let r = walked[m][j];
                            if (r >> 32) as usize == m && (r & 0xFFFFFFFF) as NodeId != NODE_NONE {
                                continue;
                            }
                            if (r >> 32) as usize == m {
                                reads_ok = false;
                                break;
                            }
                            let rh = extra.prove_read_h.get(&r).map(|x: &u64| *x).unwrap_or(0);
                            if rh == 0 {
                                reads_ok = false;
                                break;
                            }
                            own_r.push(r);
                        }
                    }
                    if !reads_ok {
                        continue;
                    }
                    if own_r.len() > 1 {
                        own_r.sort();
                        own_r.dedup();
                    }
                    let mut flines = Vector::<String>::new();
                    for j in 0..fresh.len() {
                        let f = fresh[j];
                        let ki = (f >> 32) as usize;
                        if ki >= emit_kept_len {
                            continue;
                        }
                        let kb = irkeep.kept.at(ki);
                        if kb.module as usize == m {
                            flines.push(
                                format(
                                    "{:x} {:x} {}",
                                    kb.owner.node,
                                    f & 0xFFFFFFFFu64,
                                    mnames.at(kb.owner.module as usize).as_str(),
                                ),
                            );
                        }
                    }
                    flines.sort();
                    if p.prove_dir.len() != 0 {
                        mkdir_p(&p.prove_dir);
                        let mut dlines = Vector::<String>::new();
                        for j in 0..own_r.len() {
                            let r = own_r[j];
                            let rh = *extra.prove_read_h.get(&r).unwrap();
                            let mut dl = String::with_capacity(56);
                            dl.push_str("@d ");
                            push_hex64(&mut dl, r & 0xFFFFFFFF);
                            dl.push_byte(b' ');
                            push_hex64(&mut dl, rh);
                            dl.push_byte(b' ');
                            dl.push_str(mnames.at((r >> 32) as usize).as_str());
                            dlines.push(dl);
                        }
                        dlines.sort();
                        let mut body = String::new();
                        for j in 0..dlines.len() {
                            body.push_str(dlines.at(j).as_str());
                            body.push_byte(b'\n');
                        }
                        for j in 0..flines.len() {
                            body.push_str(flines.at(j).as_str());
                            body.push_byte(b'\n');
                        }
                        seal_record(&mut body);
                        let _ = write_file_atomic(shared_record(&p, em_k1[i], em_k2[i]).as_str(), &body);
                    }
                    if p_path.len() != 0 && old_prove_txt.len() != 0 {
                        add_k1.insert(em_k1[i]);
                        push_hex64(&mut add_tree, em_k1[i]);
                        add_tree.push_byte(b' ');
                        push_hex64(&mut add_tree, em_k2[i]);
                        add_tree.push_byte(b'\n');
                        for j in 0..own_r.len() {
                            let r = own_r[j];
                            let rh = *extra.prove_read_h.get(&r).unwrap();
                            add_tree.push_str("@d ");
                            push_hex64(&mut add_tree, em_k1[i]);
                            add_tree.push_byte(b' ');
                            push_hex64(&mut add_tree, r & 0xFFFFFFFF);
                            add_tree.push_byte(b' ');
                            push_hex64(&mut add_tree, rh);
                            add_tree.push_byte(b' ');
                            add_tree.push_str(mnames.at((r >> 32) as usize).as_str());
                            add_tree.push_byte(b'\n');
                        }
                        for j in 0..flines.len() {
                            add_tree.push_str("p ");
                            push_hex64(&mut add_tree, em_k1[i]);
                            add_tree.push_byte(b' ');
                            add_tree.push_str(flines.at(j).as_str());
                            add_tree.push_byte(b'\n');
                        }
                    }
                }
                if add_k1.len() != 0 && p_path.len() != 0 {
                    let mut out_p = String::with_capacity(old_prove_txt.len() + add_tree.len() + 64);
                    for line in old_prove_txt.as_str().split("\n") {
                        if line.len() == 0 {
                            continue;
                        }
                        let kstr = if line.starts_with("@d ") {
                            line.slice(3, line.len())
                        } else if line.starts_with("p ") {
                            line.slice(2, line.len())
                        } else {
                            line
                        };
                        let sp = kstr.find(" ");
                        let drop_line = if sp > 0 {
                            switch parse_hex64(kstr.slice(0, sp as usize)) {
                                Some(k1) => add_k1.contains(&k1),
                                None => false,
                            }
                        } else {
                            false
                        };
                        if !drop_line {
                            out_p.push_str(line);
                            out_p.push_byte(b'\n');
                        }
                    }
                    out_p.push_str(&add_tree);
                    seal_record(&mut out_p);
                    let _ = write_file_atomic(&p_path, &out_p);
                }
            }
            if irkeep.kept.len() != emit_kept_len {
                irkeep.kept.truncate(emit_kept_len);
                irkeep.ix.clear();
                for k in 0..emit_kept_len {
                    let d = irkeep.kept.at(k).owner;
                    irkeep.ix.insert(skey_mix(0, d.module as u64 << 32 | d.node as u64), k as u64);
                }
            }
        }
        let _ = apply_proved_facts(&mut irkeep, &facts);
    }
    skip_kept_contracts(&p, &mut irkeep, p.pat_checks_run());
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        let rd = replace(&mut cirv.reads, null);
        check_always_panics(&mut p, m as i32);
        cirv.reads = rd;
        if !p.ok {
            return -1;
        }
    }
    cirv.release_pass(bm);
    if lint {
        let removed = bc_removed_names(&p);
        let mut starts = Vector::<usize>::new();
        let mut total: usize = 0;
        for q in 0..n {
            starts.push(total);
            if p.modules[q].has_ast {
                total = total + p.modules[q].ast.get_ref().nnodes();
            }
        }
        let nw_bits = (total + 63) / 64;
        let mut used = Vector::<atm::Atomic<u64>>::with_capacity(nw_bits);
        let mut read = Vector::<atm::Atomic<u64>>::with_capacity(nw_bits);
        for _ in 0..nw_bits {
            used.push(atm::Atomic::<u64>::new(0));
            read.push(atm::Atomic::<u64>::new(0));
        }
        for i in 0..emit_mods.len() {
            let m = emit_mods[i];
            let urefs = &plan.hdr.mods.at(m).unique_lint_refs;
            if urefs.len() != 0 {
                let mut cur = Set::<u64>::new();
                collect_mod_lint_refs(&p, m, &mut cur);
                for j in 0..urefs.len() {
                    if !cur.contains(&urefs[j]) {
                        return ws_bail("lint_dropped_ref");
                    }
                }
            }
            if lint_reported(&p, m, -1) {
                lint_unused_members_scan_mod(&p, m, &starts, &used, &read);
                let mut errs = diag::Errors::new();
                lint_unused_members_mod(&p, m, &starts, &used, &read, &removed, &mut errs);
                if errs.has_warnings() || errs.has_errors() {
                    return ws_bail("lint_unused_member");
                }
            }
            lint_feature_unsafe(&mut p, m as i32, null);
        }
        if p.lint_warnings != 0 {
            return ws_bail("lint_warnings");
        }
    }
    bst::mark(bst::B_CHECKS);
    stage_ms(verbose, &mut tp, "fast checks");
    // Refresh cached InlineStore bodies owned by `emit_mods` from freshly lowered `irkeep` so
    // same-module inlining uses updated source byte spans instead of pre-edit offsets.
    {
        let mut is_em_inl = Vector::<bool>::new();
        is_em_inl.resize_default(n);
        for i in 0..emit_mods.len() {
            is_em_inl.set(emit_mods[i], true);
        }
        for i in 0..extra.inls.kept.len() {
            let d = extra.inls.kept.at(i).body.owner;
            if d.module as usize < n && is_em_inl[d.module as usize] {
                let key = skey_mix(0, d.module as u64 << 32 | d.node as u64);
                switch irkeep.ix.get(&key) {
                    Some(ix) => {
                        let b_tmp = irkeep.body_or_unpack((*ix) as usize, &mut scratch_raw, &mut scratch_body);
                        extra.inls.kept.index_mut(i).body = irc::CoreBody::compact_from(b_tmp);
                    },
                    None => {
                        return ws_bail("inl_refresh_miss");
                    },
                }
            }
        }
        for i in 0..extra.inls.vec_bodies.len() {
            let d = extra.inls.vec_bodies.at(i).owner;
            if d.module as usize < n && is_em_inl[d.module as usize] {
                let key = skey_mix(0, d.module as u64 << 32 | d.node as u64);
                switch irkeep.ix.get(&key) {
                    Some(ix) => {
                        let b_tmp = irkeep.body_or_unpack((*ix) as usize, &mut scratch_raw, &mut scratch_body);
                        extra.inls.vec_bodies.set(i, irc::CoreBody::compact_from(b_tmp));
                    },
                    None => {
                        return ws_bail("inl_vec_refresh_miss");
                    },
                }
            }
        }
    }
    // Emit LIR only for `emit_mods` using cached `InlineStore`, `CaptureStore`, and `pred`.
    lir_lines(&mut p);
    p.inl_store = &extra.inls;
    defer {
        p.inl_store = null;
    }
    let mut cem = cbe::CEmit::new(&mut p);
    cem.mg.fn_pred = &extra.pred;
    cem.collect_demand = true;
    cem.mg.agg_on = true;
    let _ = cem.mg.short_table();
    for i in 0..extra.env_defined.len() {
        cem.env_skip.insert(*extra.env_defined.at(i), 1);
    }
    for k in extra.ext_backed.iter() {
        cem.ext_backed.insert(*k);
    }
    let mut dow = DropCtx::new(&p);
    let mut g = ig::InstGraph::new(&mut p, null, extra.live.as_ptr());
    g.load_keep(&mut irkeep);
    let mut cl_cache = Map::<u64, u64>::new();
    let mut clws = Vector::<irl::Lowerer>::new();
    let mut acc = SeedAcc::new(TuBufs::new(n));
    let mut asm_text = Vector::<String>::new();
    asm_text.resize_default(n);
    bst::mark(bst::B_PLAN);
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        if !module_emits(&p, extra.live.as_ptr(), m) {
            continue;
        }
        if module_has_asm(&p, m) {
            asm_text.set(m, module_asm(&p, m));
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
        cem.mg.mark_ctx = m as i64;
        cemit_seed_module(&mut p, &mut cem, &mut g, &mut dow, &mut cl_cache, &mut clws, m, false, verbose, &mut acc);
        let mut mrefs_v = Vector::<u64>::new();
        collect_cem_ext(&cem, wd0, wf0, ws0, wg0, wy0, wt0, wc0, &mut mrefs_v);
        let mut mrefs = Set::<u64>::new();
        for j in 0..mrefs_v.len() {
            let k = mrefs_v[j];
            if !extra.ext_emitted.contains(&k) {
                return ws_bail("ext_new_demand");
            }
            mrefs.insert(k);
        }
        let uext = &plan.hdr.mods.at(m).unique_ext;
        for j in 0..uext.len() {
            if !mrefs.contains(&uext[j]) {
                return ws_bail("ext_dropped_unique");
            }
        }
    }
    for a in cem.sent_seen.iter() {
        if !extra.ext_emitted.contains(&wsim::ext_key(wsim::EXT_ZST, *a)) {
            return ws_bail("ext_new_zst");
        }
    }
    if cem.refused.len() != 0 || acc.seed_skip != 0 || acc.clos_skip != 0 {
        return -1;
    }
    let mut lir_opt_v = cem.lir_done();
    if lir_opt_v.is_none() {
        return -1;
    }
    stage_ms(verbose, &mut tp, "fast emit");
    let root = p.gen_root.as_str();
    let mut lm = Vector::<ModuleId>::with_capacity(emit_mods.len());
    for i in 0..emit_mods.len() {
        lm.push(emit_mods[i] as ModuleId);
    }
    let iq = Vector::<ModuleId>::new();
    let hit = Vector::<bool>::new();
    let empty_rec = Map::<String, u64>::new();
    let nat_kp = build_out_path(root, NAT_KEYS, "");
    let nat_prev = nat_keys(&nat_kp, root);
    let mut nat_mod = Vector::<bool>::new();
    let mut nat_objs = Vector::<NatObj>::new();
    let mut is_emit = Vector::<bool>::new();
    is_emit.resize_default(n);
    for i in 0..emit_mods.len() {
        is_emit.set(emit_mods[i], true);
    }
    let mut ws_replayed_mods: u64 = 0;
    let mut ws_reused_objs: u64 = 0;
    if stdlib::getenv("SC_NATIVE_STATS") != null {
        let mut has_obj = Vector::<bool>::new();
        has_obj.resize_default(n);
        for k in 0..plan.objs.objs.len() {
            let rec = plan.objs.objs.at(k);
            let mid = rec.mod_id as usize;
            if mid < n {
                if !(rec.own && is_emit[mid]) {
                    ws_reused_objs += 1;
                }
                if !is_emit[mid] {
                    has_obj.set(mid, true);
                }
            }
        }
        for m in 0..n {
            if has_obj[m] {
                ws_replayed_mods += 1;
                eprint("native: {} replayed\n", p.modules[m].path.as_str());
            }
        }
    }
    if let Some(l) = &mut lir_opt_v {
        let mut asm_has = Vector::<bool>::with_capacity(n);
        for m in 0..n {
            asm_has.push(module_has_asm(&p, m));
        }
        if !p.lib_build || p.lib_exports_c {
            lcfg::mark_pkg_internal(&mut l.pkg, &asm_has);
        }
        wsim::apply_lir_defs(&mut l.pkg, &extra.lir_defs);
        let mut why = String::new();
        if !nat::prepare(&mut l.pkg, p.build_target, p.arch, &mut why) {
            return -1;
        }
        if !native_plan(
            &p,
            l,
            &lm,
            &iq,
            root,
            &hit,
            &empty_rec,
            &nat_prev,
            true,
            &mut asm_text,
            &mut nat_mod,
            &mut nat_objs,
            ws_replayed_mods,
            ws_reused_objs,
        ) {
            return -1;
        }
    }
    for i in 0..emit_mods.len() {
        if !nat_mod[emit_mods[i]] {
            return -1;
        }
    }
    stage_ms(verbose, &mut tp, "fast native");
    // Publish updated `.o` files for `emit_mods` and notify `sink` of the full object set.
    let mut pr = prb::Probe::new(false, false);
    let mut mem_local = lku::Mem::new();
    let memp: *mut lku::Mem = if unsafe (*sink).objs != null {
        unsafe (*sink).objs
    } else {
        &mut mem_local
    };
    let mut nat_lines = Map::<String, String>::new();
    let mut new_objs = Vector::<wsim::WsObjRec>::with_capacity(plan.objs.objs.len() + nat_objs.len());
    let mut old_emit_paths = Set::<String>::new();
    let mut new_emit_paths = Set::<String>::new();
    let mut mod_emitted = Vector::<bool>::new();
    mod_emitted.resize_default(n);
    // Publish updated `.o` files on disk first so in-place notification order matches cold builds.
    let mut nat_pub_rc = Vector::<i32>::with_capacity(nat_objs.len());
    let mut nat_ops = Vector::<String>::with_capacity(nat_objs.len());
    let mut nat_rels = Vector::<String>::with_capacity(nat_objs.len());
    for k in 0..nat_objs.len() {
        let ob = nat_objs.at(k);
        let op = nat_obj_path(root, &p.modules[ob.m as usize].path, ob.own, ob.piece);
        new_emit_paths.insert(op.clone());
        let rel = if op.len() > root.len() + 1 {
            String::from_str(op.as_str().slice(root.len() + 1, op.len()))
        } else {
            op.clone()
        };
        let rc = if ob.old {
            0i32
        } else if ob.written {
            if ob.pub_rc < 0 {
                return -1;
            }
            ob.pub_rc
        } else {
            let body = unsafe str::from_raw(ob.bytes.as_ptr(), ob.bytes.len());
            let r = publish_file(&op, body);
            if r < 0 {
                return -1;
            }
            r
        };
        if ob.key != 0 {
            nat_lines.insert(op.clone(), nat_key_line(ob.key, ob.chash, &rel));
        }
        nat_pub_rc.push(rc);
        nat_ops.push(op);
        nat_rels.push(rel);
    }
    for k in 0..plan.objs.objs.len() {
        let rec = plan.objs.objs.at(k);
        if rec.own && rec.mod_id as usize < n && is_emit[rec.mod_id as usize] {
            old_emit_paths.insert(loader::join2(root, &rec.rel));
            let mid = rec.mod_id as usize;
            if !mod_emitted[mid] {
                mod_emitted.set(mid, true);
                for j in 0..nat_objs.len() {
                    if nat_objs.at(j).m as usize != mid || !nat_objs.at(j).own {
                        continue;
                    }
                    let ob = nat_objs.index_mut(j);
                    let op = nat_ops.at(j).clone();
                    let rel = nat_rels.at(j).clone();
                    let body = if ob.old || ob.written {
                        ""
                    } else {
                        unsafe str::from_raw(ob.bytes.as_ptr(), ob.bytes.len())
                    };
                    sink_notify(sink, &mut pr, &op, body, 3, !ob.old && nat_pub_rc[j] == 1);
                    if ob.bytes.len() != 0 {
                        unsafe (*memp).objs.insert(op, replace(&mut ob.bytes, Vector::<u8>::new()));
                    }
                    new_objs.push(wsim::make_obj_rec(root, rel, ob.m, ob.own, ob.piece, ob.chash));
                }
            }
            continue;
        }
        let op = loader::join2(root, &rec.rel);
        sink_notify(sink, &mut pr, &op, "", 3, false);
        new_objs.push(rec.clone());
    }
    for j in 0..nat_objs.len() {
        let mid = nat_objs.at(j).m as usize;
        if nat_objs.at(j).own && mid < n && mod_emitted[mid] {
            continue;
        }
        let ob = nat_objs.index_mut(j);
        let op = nat_ops.at(j).clone();
        let rel = nat_rels.at(j).clone();
        let body = if ob.old || ob.written {
            ""
        } else {
            unsafe str::from_raw(ob.bytes.as_ptr(), ob.bytes.len())
        };
        sink_notify(sink, &mut pr, &op, body, 3, !ob.old && nat_pub_rc[j] == 1);
        if ob.bytes.len() != 0 {
            unsafe (*memp).objs.insert(op, replace(&mut ob.bytes, Vector::<u8>::new()));
        }
        new_objs.push(wsim::make_obj_rec(root, rel, ob.m, ob.own, ob.piece, ob.chash));
    }
    // Remove any excess `.o` pieces if an edited module shrank in piece count.
    for old_p in old_emit_paths.iter() {
        if !new_emit_paths.contains(old_p) {
            let _ = fs::unlink(old_p.as_str());
        }
    }
    write_nat_keys(&nat_kp, root, &nat_prev, &mut nat_lines);
    // Invalidate `emit_mods` in `__sc_native` so any later full build re-emits them cleanly.
    let nat_rp = build_out_path(root, NAT_RECORD, "");
    let old_nat_rec = nat_record(&nat_rp);
    if old_nat_rec.len() != 0 {
        let mut emit_names = Set::<String>::new();
        for i in 0..emit_mods.len() {
            emit_names.insert(p.modules[emit_mods[i]].path.clone());
        }
        let mut rec_txt = String::new();
        for m in 0..n {
            if emit_names.contains(&p.modules[m].path) {
                continue;
            }
            if let Some(v) = old_nat_rec.get(&p.modules[m].path) {
                rec_txt.format_into("{} {}\n", *v, p.modules[m].path.as_str());
            }
        }
        let _ = write_file_atomic(&nat_rp, &rec_txt);
    }
    // Record dirty modules whose on-disk `.o` differs from `.ws_image`.
    let mut dirty_next = Vector::<usize>::new();
    for c in 0..plan.changed.len() {
        if plan.disk_changed[c] {
            dirty_next.push(plan.changed[c]);
        }
    }
    if stamp_added && p.stamp_mod >= 0 {
        dirty_next.push(p.stamp_mod as usize);
    }
    wsim::write_dirty(root, &dirty_next);
    p.unit_files = new_objs.len() as u64;
    let _ = wsim::publish_objs(root, key, plan.hdr.nonce, p.unit_files, &new_objs);
    if verbose {
        eprint("fast-path total: {} ms ({} modules re-emitted)\n", ticks_ms() - t0, emit_mods.len());
    }
    p.cir = null;
    *p_out = p;
    return 0;
}
