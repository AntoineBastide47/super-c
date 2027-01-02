// Codegen-free LSP analysis engine: loads packages with editor-buffer overlays, resolves and
// typechecks each module once its own import closure resolves, and harvests `DiagRec` records.
// One broken module does not block semantic diagnostics in unrelated modules; borrowck and proofs
// run in a separate cancelable round (`borrowck_pending`) so edits preempt background verification.
import borrowck::borrowck as bck;
import driver_shim as shim;
import std::platform::fs;
import std::platform::path;
import module::loader as loader;
import ast::ast as *;
import ast::parser as par;
import lexer::lexer as lex;
import resolver::resolver as resolver;
import hir::lower as hirl;
import target::table as tgt;
import typechecker::typechecker as tc;
import borrowck::facts as bfx;
import borrowck::flow_ir as bfi;
import ir::lower as irl;
import ir::core as core;
import ir::recursion as recur;
import ir::interp as iri;
import ir::cpu_features as cf;
import prove::prove as prv;
import utils::errors as diag;
import driver::emit as emit;
import driver::tuc as tuc;
import driver::util as dutil;
import graph::items as gitems;
import build_system::manifest as bman;
import build_system::build as bsys;
import build_system::objcache as ocache;
import std::parallel::runtime as prt;
import stdio;
import stdlib;
import utils::diag_codes as dc;

// Diagnostic producer phase (`DiagRec.phase`); each phase replaces only its own records.
pub(package) const PH_ANALYSIS: u8 = 0;
pub(package) const PH_BORROW: u8 = 1;
pub(package) const PH_UNUSED: u8 = 2;
pub(package) const PH_RECUR: u8 = 3;
pub(package) const PH_PROVE: u8 = 4;

/// Diagnostic record surfaced to LSP clients, carrying module/byte span, pipeline `phase`, and optional quick-fix edit.
pub(package) struct DiagRec {
    pub(package) code: u16,
    pub(package) module: u32,
    pub(package) start: u32,
    pub(package) len: u32,
    pub(package) severity: u8,
    pub(package) phase: u8,
    pub(package) msg: String,
    pub(package) fix_kind: i32,
    pub(package) fix_start: u32,
    pub(package) fix_end: u32,
    pub(package) fix_text: String,
    pub(package) rel_start: u32,
    pub(package) rel_len: u32,
    pub(package) rel_msg: String,
}

fn rec_msg(e: &diag::Errors, d: &diag::Diagnostic) String {
    let s = d.msg.as_str();
    let mut end: usize = 0;
    while end < s.len() && s[end] != b'\n' {
        end += 1;
    }
    let mut out = String::from_str(s.slice(0, end));
    let mut n = d.note_head;
    while n != diag::NOTE_NONE {
        let note = e.note_pool.at(n as usize);
        if note.has_span {
            n = note.next;
            continue;
        }
        let t = note.text.as_str();
        let mut le: usize = 0;
        while le < t.len() && t[le] != b'\n' {
            le += 1;
        }
        while le > 0 && (t[le - 1] == b' ' || t[le - 1] == b'\t') {
            le -= 1;
        }
        if le > 0 {
            out.push_byte(b'\n');
            out.push_str("= note: ");
            out.push_str(t.slice(0, le));
        }
        n = note.next;
    }
    return out;
}

fn drain_errors(e: &diag::Errors, m: u32, phase: u8, diags: &mut Vector<DiagRec>) {
    let mut wfix = Vector::<u32>::new();
    wfix.reserve(e.warns.len());
    for _ in 0..e.warns.len() {
        wfix.push(0xFFFFFFFF);
    }
    for j in 0..e.fixes.len() {
        let w = e.fixes.at(j).warn as usize;
        if w < wfix.len() && wfix[w] == 0xFFFFFFFF {
            wfix.set(w, j as u32);
        }
    }
    for severity in 1u8..3u8 {
        let records = if severity == 1 {
            &e.errors
        } else {
            &e.warns
        };
        for k in 0..records.len() {
            let mut fk: i32 = -1;
            let mut fs: u32 = 0;
            let mut fe: u32 = 0;
            let mut ftx = String::new();
            if severity == 2 && wfix[k] != 0xFFFFFFFF {
                let f = *e.fixes.at(wfix[k] as usize);
                fk = f.kind;
                fs = f.start;
                fe = f.end;
                if f.text != 0xFFFFFFFF && f.text as usize < e.fix_texts.len() {
                    ftx = e.fix_texts.at(f.text as usize).clone();
                }
            }
            let d = records.at(k);
            let mut rs: u32 = 0;
            let mut rl: u32 = 0;
            let mut rm = String::new();
            let mut nn = d.note_head;
            while nn != diag::NOTE_NONE {
                let note = e.note_pool.at(nn as usize);
                if note.has_span {
                    rs = note.start;
                    rl = if note.len > 0 {
                        note.len
                    } else {
                        1
                    };
                    rm = note.text.clone();
                    break;
                }
                nn = note.next;
            }
            diags.push(
                DiagRec {
                    code: d.code,
                    module: m,
                    start: d.start,
                    len: d.len,
                    severity: severity,
                    phase: phase,
                    msg: rec_msg(e, d),
                    fix_kind: fk,
                    fix_start: fs,
                    fix_end: fe,
                    fix_text: ftx,
                    rel_start: rs,
                    rel_len: rl,
                    rel_msg: rm,
                },
            );
        }
    }
}

fn harvest_parse_errors(p: &loader::Package, i: usize, diags: &mut Vector<DiagRec>) {
    let m = p.modules.at(i);
    let mut vsrc = String::from_str(m.orig_source());
    let mut lx = lex::Lexer::new(&mut vsrc, &m.file);
    lx.scan_tokens();
    if lx.has_errors() {
        drain_errors(&lx.errors, i as u32, PH_ANALYSIS, diags);
        return;
    }
    let toks = lx.take_tokens();
    let mut ps = par::Parser::new(toks, &vsrc, &m.file);
    ps.build_ast();
    drain_errors(&ps.errors, i as u32, PH_ANALYSIS, diags);
}

fn load_diags(p: &loader::Package, i: usize, diags: &mut Vector<DiagRec>) {
    for k in 0..p.load_errors.len() {
        let e = &p.load_errors[k];
        if e.module != i as i32 {
            continue;
        }
        let src = p.source_of(i);
        let mut start: u32 = 0;
        let mut end: u32 = 0;
        if e.off != loader::IMPORT_OFF_NONE && e.off as usize < src.len() {
            start = e.off;
            end = start;
            while end as usize < src.len() && src.byte_at(end as usize) != b';' && src.byte_at(end as usize) != b'\n' {
                end += 1;
            }
        }
        diags.push(
            DiagRec {
                code: dc::CANNOT_OPEN_MODULE,
                module: i as u32,
                start: start,
                len: end - start,
                severity: 1,
                phase: PH_ANALYSIS,
                msg: e.msg.clone(),
                fix_kind: -1,
            },
        );
    }
}

pub(package) fn canon_path(path: str) String {
    return fs::realpath(path).unwrap_or(String::from_str(path));
}

// Target/profile/codegen settings extracted from `build.toml` to configure an LSP analysis `Package`.
struct BuildSettings {
    pub(package) arch: i32,
    pub(package) features: cf::CpuFeatureSet,
    pub(package) profiles: Vector<String>,
    pub(package) ce_steps: u32,
    pub(package) ce_mem: u64,
    pub(package) std_internals: bool,
    pub(package) prove_steps: u32,
    pub(package) cg: u64,
}

fn lsp_build_settings(dir: str, target: i32) BuildSettings {
    let arch = target_arch(target);
    let abs = path::is_absolute(dir);
    let mut d = String::from_str(dir);
    for _ in 0..256 {
        let mut mp = String::from_str(&d);
        mp.push_str("/build.toml");
        let f = stdio::fopen(&mp, "rb");
        if f != null {
            unsafe stdio::fclose(f);
            if let Some(m) = bman::load(&mp, false) {
                let mut mm = m;
                mm.arch = arch;
                mm.target = target;
                return BuildSettings {
                    arch: arch,
                    features: bsys::features_for(&mm, "debug", ""),
                    profiles: bsys::profile_names(&mm),
                    ce_steps: mm.ce_steps,
                    ce_mem: mm.ce_mem,
                    std_internals: mm.std_internals,
                    prove_steps: mm.prove_steps,
                    cg: bsys::profile_codegen(&mm, "debug").1,
                };
            }
            break;
        }
        let up = String::from_str(loader::dirname_of(&d));
        if up.len() == 0 || up.len() >= d.len() || abs && up.as_str() == "." {
            break;
        }
        d = up;
    }
    let bi = bman::builtins_only();
    return BuildSettings {
        arch: arch,
        features: cf::close(tgt::baseline(target, arch)),
        profiles: bsys::profile_names(&bi),
    };
}

fn lsp_load_target(bs: &BuildSettings) {
    loader::set_load_target(bs.arch, bs.features);
}

fn lsp_apply_settings(p: &mut loader::Package, mut bs: BuildSettings) {
    p.profiles = replace(&mut bs.profiles, Vector::<String>::new());
    p.ce_steps = bs.ce_steps;
    p.ce_mem = bs.ce_mem;
    p.std_internals = bs.std_internals;
    p.prove_steps = bs.prove_steps;
    p.cg = bs.cg;
}

fn lsp_engine(p: &mut loader::Package) iri::Interp {
    let steps = p.ce_steps;
    let mem = p.ce_mem;
    let mut e = iri::interp_master(p as *mut loader::Package, steps, mem);
    e.dyn_rec = false;
    return e;
}

fn lsp_lint_wanted(p: &mut loader::Package, i: usize, root_file: str, lint_dir: str) bool {
    if p.lint_set.len() != 0 {
        return p.lint_set[i];
    }
    if !p.modules[i].prelude && !p.is_rt(i as i32) && !p.prelude_dep(i) {
        return true;
    }
    if dutil::same_file(&p.modules[i].file, root_file) {
        return true;
    }
    if lint_dir.len() == 0 {
        return false;
    }
    let cf = canon_path(&p.modules[i].file);
    return cf.len() > lint_dir.len() && cf.as_str().slice(0, lint_dir.len()) == lint_dir && cf.as_str()[lint_dir.len()] == b'/';
}

fn lsp_resolve_module(p: &mut loader::Package, i: usize, lint: bool, diags: &mut Vector<DiagRec>) bool {
    let pkg = p as *const loader::Package;
    let m = &mut p.modules[i];
    let src = m.source.as_str().ptr() as *const char;
    let len = m.source.len();
    let aptr = m.ast.get_mut() as *mut Ast;
    let mut r = resolver::Resolver::new(unsafe &mut *aptr, unsafe str::from_raw(src as *const u8, len), pkg);
    r.lint = lint;
    r.resolve();
    let had = r.has_errors();
    drain_errors(&r.errors, i as u32, PH_ANALYSIS, diags);
    hirl::lower_module(p, i);
    return !had;
}

fn lsp_typecheck_module(p: &mut loader::Package, i: usize, lint: bool, diags: &mut Vector<DiagRec>) bool {
    let pkg = p as *mut loader::Package;
    let m = &mut p.modules[i];
    let src = m.source.as_str().ptr() as *const char;
    let len = m.source.len();
    let mut t = tc::TypeChecker::new(m.ast.get_mut(), unsafe str::from_raw(src as *const u8, len), pkg);
    t.lint = lint;
    t.check();
    t.bc_record_ret_attr();
    let had = t.has_errors();
    drain_errors(&t.errors, i as u32, PH_ANALYSIS, diags);
    return !had;
}

fn record_item_edges(p: &mut loader::Package, i: usize, sps: &Vector<gitems::Spans>) {
    let mut ev = Vector::<u64>::new();
    gitems::module_edges(p, i, sps, &mut ev, 0);
    ev.sort();
    ev.dedup();
    let mut v = Vector::<loader::RefEdge>::with_capacity(ev.len());
    for k in 0..ev.len() {
        let o = p.idx().items.at((ev[k] >> 32) as usize);
        let t = p.idx().items.at((ev[k] & 0xFFFFFFFFu64) as usize);
        v.push(loader::RefEdge { key: t.module as u64 << 32 | t.node as u64, owner: o.node });
    }
    while p.item_edges.len() <= i {
        p.item_edges.push(Vector::<loader::RefEdge>::new());
    }
    p.item_edges.set(i, v);
}

pub(package) fn compile(
    root_file: str,
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    target: i32,
    ov_files: Vector<String>,
    ov_texts: Vector<String>,
    lint_dir: str,
    diags: &mut Vector<DiagRec>,
) loader::Package {
    return compile_keeping(root_file, root_dir, alt_dir, std_dir, target, ov_files, ov_texts, lint_dir, false, diags);
}

fn lsp_jobs() u32 {
    if let Some(e) = stdlib::get_env("SC_LSP_JOBS") {
        let v = e.as_str().parse_i32().unwrap_or(0);
        if v > 0 {
            return v as u32;
        }
    }
    if let Some(e) = stdlib::get_env("SC_JOBS") {
        let v = e.as_str().parse_i32().unwrap_or(0);
        if v > 0 {
            return v as u32;
        }
    }
    let n = bsys::cpu_count();
    if n > 8 {
        return 8;
    }
    if n == 0 {
        return 1;
    }
    return n;
}

const fn path_under_dir(cf: str, dir: str) bool {
    return dir.len() != 0 && (cf == dir || cf.len() > dir.len() && cf.slice(0, dir.len()) == dir && cf[dir.len()] == b'/');
}

fn can_use_prelude_img(root_file: str, std_dir: str, ov_files: &Vector<String>, extra_files: *const Vector<String>) bool {
    if std_dir.len() == 0 || loader::files_set() || stdlib::getenv("SC_NO_CACHE") != null {
        return false;
    }
    let sd = canon_path(std_dir);
    if sd.len() == 0 {
        return false;
    }
    if root_file.len() != 0 {
        let cr = canon_path(root_file);
        if path_under_dir(&cr, &sd) {
            return false;
        }
    }
    for i in 0..ov_files.len() {
        let co = canon_path(ov_files.at(i).as_str());
        if path_under_dir(&co, &sd) {
            return false;
        }
    }
    if extra_files != null {
        let ef = unsafe &*extra_files;
        for i in 0..ef.len() {
            let ce = canon_path(ef.at(i).as_str());
            if path_under_dir(&ce, &sd) {
                return false;
            }
        }
    }
    return true;
}

const fn lsp_restore_post_prelude(
    p: &mut loader::Package,
    ce_steps: u32,
    ce_mem: u64,
    std_internals: bool,
    prove_steps: u32,
    cg: u64,
    ov_files: Vector<String>,
    ov_texts: Vector<String>,
) {
    p.ce_steps = ce_steps;
    p.ce_mem = ce_mem;
    p.std_internals = std_internals;
    p.prove_steps = prove_steps;
    p.cg = cg;
    p.overlay_files = ov_files;
    p.overlay_texts = ov_texts;
}

pub(package) fn compile_keeping(
    root_file: str,
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    target: i32,
    ov_files: Vector<String>,
    ov_texts: Vector<String>,
    lint_dir: str,
    keep_bodies: bool,
    diags: &mut Vector<DiagRec>,
) loader::Package {
    let t0 = dutil::ticks_ms();
    let jobs = lsp_jobs();
    loader::set_load_jobs(jobs);
    defer {
        loader::set_load_jobs(1);
        if jobs != 1 {
            prt::shutdown();
        }
    }
    let bs = lsp_build_settings(
        if lint_dir.len() != 0 {
            lint_dir
        } else {
            root_dir
        },
        target,
    );
    lsp_load_target(&bs);
    let mut p = loader::Package::new();
    let mut pre_cir = iri::interp_master((&mut p) as *mut loader::Package, 0, 0);
    let mut used_pre = false;
    if can_use_prelude_img(root_file, std_dir, &ov_files, null) {
        let ce_steps = bs.ce_steps;
        let ce_mem = bs.ce_mem;
        let std_int = bs.std_internals;
        let pv_steps = bs.prove_steps;
        let cg = bs.cg;
        let mut q = loader::package_new(root_dir, alt_dir, std_dir);
        q.profiles = bs.profiles.clone();
        q.jobs = jobs;
        let cdir = ocache::prelude_dir();
        let mut qcir = iri::interp_master((&mut q) as *mut loader::Package, 0, 0);
        let spec_root = if ov_files.len() == 0 {
            root_file
        } else {
            ""
        };
        if emit::prelude_stage(&mut q, &mut qcir, std_dir, spec_root, target, jobs, &cdir) {
            lsp_restore_post_prelude(&mut q, ce_steps, ce_mem, std_int, pv_steps, cg, ov_files, ov_texts);
            q.jobs = jobs;
            q.keep_bodies = keep_bodies;
            q.load_user(root_file, std_dir, target);
            p = q;
            pre_cir = qcir;
            used_pre = true;
        } else {
            p = loader::package_load_overlaid(root_file, root_dir, alt_dir, std_dir, false, target, ov_files, ov_texts);
            p.keep_bodies = keep_bodies;
            lsp_apply_settings(&mut p, bs);
            p.jobs = jobs;
        }
    } else {
        p = loader::package_load_overlaid(root_file, root_dir, alt_dir, std_dir, false, target, ov_files, ov_texts);
        p.keep_bodies = keep_bodies;
        lsp_apply_settings(&mut p, bs);
        p.jobs = jobs;
    }
    let st = run_pipeline(
        &mut p,
        target,
        root_file,
        lint_dir,
        if used_pre {
            &mut pre_cir
        } else {
            null
        },
        diags,
    );
    p.jobs = 1;
    stats_line(&p, "compile", t0, &st);
    return p;
}

pub(package) fn compile_batch(
    files: &Vector<String>,
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    target: i32,
    ov_files: Vector<String>,
    ov_texts: Vector<String>,
    diags: &mut Vector<DiagRec>,
) loader::Package {
    let t0 = dutil::ticks_ms();
    let jobs = lsp_jobs();
    loader::set_load_jobs(jobs);
    defer {
        loader::set_load_jobs(1);
        if jobs != 1 {
            prt::shutdown();
        }
    }
    let bs = lsp_build_settings(root_dir, target);
    lsp_load_target(&bs);
    let mut p = loader::Package::new();
    let mut pre_cir = iri::interp_master((&mut p) as *mut loader::Package, 0, 0);
    let mut used_pre = false;
    if can_use_prelude_img("", std_dir, &ov_files, files) {
        let ce_steps = bs.ce_steps;
        let ce_mem = bs.ce_mem;
        let std_int = bs.std_internals;
        let pv_steps = bs.prove_steps;
        let cg = bs.cg;
        let mut q = loader::package_new(root_dir, alt_dir, std_dir);
        q.profiles = bs.profiles.clone();
        q.jobs = jobs;
        let cdir = ocache::prelude_dir();
        let mut qcir = iri::interp_master((&mut q) as *mut loader::Package, 0, 0);
        if emit::prelude_stage(&mut q, &mut qcir, std_dir, "", target, jobs, &cdir) {
            lsp_restore_post_prelude(&mut q, ce_steps, ce_mem, std_int, pv_steps, cg, ov_files, ov_texts);
            q.root_module = q.modules.len() as u32;
            q.jobs = jobs;
            p = q;
            pre_cir = qcir;
            used_pre = true;
        } else {
            p = loader::package_load_prelude(root_dir, alt_dir, std_dir, target, ov_files, ov_texts);
            lsp_apply_settings(&mut p, bs);
            p.jobs = jobs;
        }
    } else {
        p = loader::package_load_prelude(root_dir, alt_dir, std_dir, target, ov_files, ov_texts);
        lsp_apply_settings(&mut p, bs);
        p.jobs = jobs;
    }
    let mut mids = Vector::<i32>::new();
    let std_real = loader::real_path_of(&p.std_root);
    for k in 0..files.len() {
        if loader::poll_stop() {
            return loader::Package::new();
        }
        let fc = files.at(k).as_str();
        let mut mid: i32 = -1;
        for m in 0..p.modules.len() {
            if p.modules[m].has_ast && dutil::same_file(fc, &p.modules[m].file) {
                mid = m as i32;
                break;
            }
        }
        if mid < 0 {
            let (mp, mf) = loader::batch_module(fc, root_dir, alt_dir, &p.std_root, &std_real);
            mid = p.load_module(&mp, &mf, false, target);
        }
        mids.push(mid);
    }
    if used_pre {
        p.load_backend(std_dir, target, false);
    }
    let mut set = Vector::<bool>::new();
    for m in 0..p.modules.len() {
        set.push(false);
    }
    for k in 0..mids.len() {
        if mids[k] >= 0 {
            set.set(mids[k] as usize, true);
        }
    }
    p.lint_set = set;
    let st = run_pipeline(
        &mut p,
        target,
        "",
        "",
        if used_pre {
            &mut pre_cir
        } else {
            null
        },
        diags,
    );
    if loader::poll_stop() {
        return loader::Package::new();
    }
    p.jobs = 1;
    stats_line(&p, "batch", t0, &st);
    return p;
}

/// Incremental recompile telemetry counting reparsed, body-only, re-analyzed, and cached modules.
pub(package) struct RecompileStats {
    pub(package) reparsed: u32,
    pub(package) analyzed: u32,
    pub(package) body_only: u32,
    pub(package) bodies_back: u32,
    pub(package) passes: u32,
    pub(package) kept: u32,
}

fn import_surface(a: &Ast, src: str, out: &mut String) {
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let id = a.list(items)[i as usize];
        let n = a.at_const(id);
        if n.kind != NodeKind::NODE_IMPORT {
            continue;
        }
        let im = n.as_import();
        for k in 0..im.path.len {
            let sp = a.at_const(a.list(im.path)[k as usize]).as_data.name.text;
            out.push_str(src.slice(sp.start as usize, sp.end as usize));
            out.push_byte(b':');
        }
        if im.alias != NODE_NONE {
            let sp = a.at_const(im.alias).as_data.name.text;
            out.push_byte(b'=');
            out.push_str(src.slice(sp.start as usize, sp.end as usize));
        }
        if im.glob {
            out.push_byte(b'*');
        }
        out.push_byte(b';');
    }
}

fn stamp_shape(a: &mut Ast) {
    let nn = a.nodes.len();
    let nc = a.children.len();
    let mut h: u64 = 0xCBF29CE484222325u64;
    for i in 0..nn {
        h = (h ^ a.nodes.at(i).kind as u64).wrapping_mul(0x100000001B3u64);
    }
    h = (h ^ 0x9E3779B97F4A7C15u64).wrapping_mul(0x100000001B3u64);
    for i in 0..nc {
        h = (h ^ (*a.children.at(i)) as u64).wrapping_mul(0x100000001B3u64);
    }
    a.shape_hash = h;
    a.shape_nodes = nn as u32;
    a.shape_children = nc as u32;
}

const SLOT_NONE: u32 = 0xFFFFFFFF;

fn slot_of(p: &loader::Package, m: usize, node: NodeId) u32 {
    let mut lo = p.idx().mod_items[m] as usize;
    let end = p.idx().mod_items[m + 1] as usize;
    let mut hi = end;
    if Ast::in_body(node) || p.modules[m].ast.get_ref().past_decls(node) {
        lo = gitems::run_slot(p, m, node);
    } else {
        while lo < hi {
            let mid = (lo + hi) / 2;
            if p.idx().items.at(p.sched.by_node[mid] as usize).node < node {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
    }
    if lo >= end {
        return SLOT_NONE;
    }
    return lo as u32;
}

const fn slot_node(p: &loader::Package, k: u32) NodeId {
    return p.idx().items.at(p.sched.by_node[k as usize] as usize).node;
}

fn push_slot_range(p: &loader::Package, m: usize, k: u32, out: &mut Vector<u32>) {
    let lo = if k as usize > p.idx().mod_items[m] as usize {
        slot_node(p, k - 1) + 1
    } else {
        0u32
    };
    out.push(lo);
    out.push(slot_node(p, k));
}

const fn ref_edge_cmp(a: &loader::RefEdge, b: &loader::RefEdge) i32 {
    if a.key != b.key {
        return a.key.cmp(&b.key);
    }
    return a.owner.cmp(&b.owner);
}

fn record_refs(p: &mut loader::Package, i: usize) {
    let mut v = Vector::<loader::RefEdge>::new();
    {
        let a = p.modules[i].ast.get_ref();
        let nb = a.nodes.len();
        let nn = a.nnodes();
        let mut cur: u32 = SLOT_NONE;
        let mut cur_lo: u32 = 0;
        let mut cur_hi: u32 = 0;
        let mut cur_cls = 0u8;
        let mut last_key: u64 = 0;
        let mut last_owner: u32 = 0;
        for k in 0..nn {
            let n = Ast::nth_id_n(nb, k);
            let d = a.resolution_def(n);
            if d.node == NODE_NONE || d.module as usize == i && Ast::in_body(d.node) {
                continue;
            }
            let body = Ast::in_body(n);
            let cls = if body {
                1u8
            } else if a.past_decls(n) {
                2u8
            } else {
                0u8
            };
            let nv = n & NODE_BODY_MASK;
            if cur == SLOT_NONE || cls != cur_cls || nv <= cur_lo || nv > cur_hi {
                cur = slot_of(p, i, n);
                cur_cls = cls;
                if cur != SLOT_NONE {
                    let first = cur as usize == p.idx().mod_items[i] as usize;
                    if cls != 0 {
                        let his = if body {
                            &p.sched.body_hi
                        } else {
                            &p.sched.pin_hi
                        };
                        cur_lo = if first {
                            0u32
                        } else {
                            his[cur as usize - 1]
                        };
                        cur_hi = his[cur as usize];
                    } else {
                        cur_lo = if first {
                            0u32
                        } else {
                            slot_node(p, cur - 1)
                        };
                        cur_hi = slot_node(p, cur);
                    }
                }
            }
            let mut owner = if cur == SLOT_NONE {
                loader::REF_MODULE_WIDE
            } else {
                slot_node(p, cur)
            };
            if body {
                owner |= loader::REF_BODY_EDGE;
            }
            if d.module as usize == i && cur != SLOT_NONE && slot_of(p, i, d.node) == cur {
                continue;
            }
            let key = d.module as u64 << 32 | d.node as u64;
            if key != last_key || owner != last_owner {
                v.push(loader::RefEdge { key: key, owner: owner });
                last_key = key;
                last_owner = owner;
            }
        }
    }
    v.sort_by(|x: &loader::RefEdge, y: &loader::RefEdge| ref_edge_cmp(x, y));
    let mut w: usize = 0;
    for k in 0..v.len() {
        if w == 0 || v[k].key != v[w - 1].key || v[k].owner != v[w - 1].owner {
            v.set(w, v[k]);
            w += 1;
        }
    }
    v.truncate(w);
    v.shrink_to_fit();
    while p.def_refs.len() <= i {
        p.def_refs.push(Vector::<loader::RefEdge>::new());
    }
    p.def_refs.set(i, v);
}

const fn ref_lower_bound(v: &Vector<loader::RefEdge>, want: u64) usize {
    let mut a: usize = 0;
    let mut b: usize = v.len();
    while a < b {
        let mid = (a + b) / 2;
        if v.at(mid).key < want {
            a = mid + 1;
        } else {
            b = mid;
        }
    }
    return a;
}

pub(package) const fn refers(p: &loader::Package, m: usize, dm: u32, lo: u32, hi: u32) bool {
    if m >= p.def_refs.len() {
        return false;
    }
    let v = p.def_refs.at(m);
    let a = ref_lower_bound(v, dm as u64 << 32 | lo as u64);
    return a < v.len() && v.at(a).key <= (dm as u64 << 32 | hi as u64);
}

fn ref_owners(p: &loader::Package, m: usize, dm: u32, lo: u32, hi: u32, out: &mut Vector<u32>) {
    if m >= p.def_refs.len() {
        return;
    }
    let v = p.def_refs.at(m);
    let top = dm as u64 << 32 | hi as u64;
    let mut a = ref_lower_bound(v, dm as u64 << 32 | lo as u64);
    while a < v.len() && v.at(a).key <= top {
        out.push(v.at(a).owner);
        a += 1;
    }
}

fn touched_items(p: &loader::Package, i: usize, ws: u32, we: u32, out: &mut Vector<u32>) bool {
    let a = p.modules[i].ast.get_ref();
    let i0 = p.idx().mod_items[i] as usize;
    let i1 = p.idx().mod_items[i + 1] as usize;
    let mut order = Vector::<u64>::new();
    for k in i0..i1 {
        let it = p.idx().items.at(p.sched.by_node[k] as usize);
        order.push(a.at_const(it.node).span.start as u64 << 32 | (k - i0) as u64);
    }
    order.sort();
    let mut header = false;
    let mut prev_end: u32 = 0;
    let mut open_ext: u32 = SLOT_NONE;
    let mut open_end: u32 = 0;
    for q in 0..order.len() {
        let k = (order[q] & 0xFFFFFFFFu64) as u32 + i0 as u32;
        let it = p.idx().items.at(p.sched.by_node[k as usize] as usize);
        let sp = a.at_const(it.node).span;
        if open_ext != SLOT_NONE && it.owner == loader::ITEM_NONE {
            if ws <= open_end && we >= prev_end {
                header = true;
                out.push(open_ext);
            }
            prev_end = open_end;
            open_ext = SLOT_NONE;
        }
        let last = q + 1 == order.len();
        let mut end = sp.end;
        if it.kind == loader::ItemKind::IK_EXTEND as u8 {
            let mut first: u32 = sp.end;
            for j in i0..i1 {
                let mem = p.idx().items.at(j);
                if mem.owner == p.sched.by_node[k as usize] {
                    let ms = a.at_const(mem.node).span.start;
                    if ms < first {
                        first = ms;
                    }
                }
            }
            if first < sp.end {
                open_ext = k;
                open_end = sp.end;
                end = first;
            }
        }
        let ext_end = if last && open_ext == SLOT_NONE {
            0xFFFFFFFFu32
        } else {
            end
        };
        if ws <= ext_end && we >= prev_end {
            out.push(k);
            if it.kind == loader::ItemKind::IK_EXTEND as u8 {
                header = true;
            }
        }
        if end > prev_end {
            prev_end = end;
        }
    }
    if open_ext != SLOT_NONE && we >= prev_end {
        header = true;
        out.push(open_ext);
    }
    return header;
}

const ST_NONE: u8 = 0;
const ST_BODY: u8 = 1;
const ST_FULL: u8 = 2;

const fn plain_fn(p: &loader::Package, m: usize, k: u32) bool {
    let it = p.idx().items.at(p.sched.by_node[k as usize] as usize);
    if it.kind != loader::ItemKind::IK_FUNCTION as u8 && it.kind != loader::ItemKind::IK_METHOD as u8 {
        return false;
    }
    let nd = p.modules[m].ast.get_ref().at_const(it.node);
    return nd.kind == NodeKind::NODE_FUNCTION && !p.modules[m].ast.get_ref().ext(it.node).function.is_const();
}

fn propagate_touched(
    p: &loader::Package,
    seeds: &Vector<Vector<u32>>,
    bseeds: &Vector<Vector<u32>>,
    aff: &mut Vector<bool>,
) {
    let n = p.modules.len();
    let mut state = Vector::<u8>::new();
    state.resize_default(p.idx().items.len());
    let mut pend = Vector::<Vector<u32>>::new();
    let mut queued = Vector::<bool>::new();
    queued.resize_default(n);
    let mut work = Vector::<usize>::new();
    for m in 0..n {
        pend.push(Vector::<u32>::new());
        for q in 0..seeds.at(m).len() {
            let k = seeds.at(m)[q];
            if state[k as usize] != ST_FULL {
                state.set(k as usize, ST_FULL);
                push_slot_range(p, m, k, &mut pend[m]);
                pend[m].push(ST_FULL);
            }
        }
        for q in 0..bseeds.at(m).len() {
            let k = bseeds.at(m)[q];
            if state[k as usize] == ST_NONE {
                state.set(k as usize, ST_BODY);
                push_slot_range(p, m, k, &mut pend[m]);
                pend[m].push(ST_BODY);
            }
        }
        if pend[m].len() != 0 {
            aff.set(m, true);
            queued.set(m, true);
            work.push(m);
        }
    }
    let mut owners = Vector::<u32>::new();
    let mut steps: usize = 0;
    while work.len() != 0 {
        steps += 1;
        assert(steps <= 2 * p.idx().items.len() + n, "every module is queued once per state rise");
        let x = work.remove(work.len() - 1).unwrap();
        queued.set(x, false);
        let rg = replace(&mut pend[x], Vector::<u32>::new());
        for m in 0..n {
            if m >= p.def_refs.len() {
                continue;
            }
            let mut q: usize = 0;
            while q + 2 < rg.len() {
                let xs = rg[q + 2] as u8;
                owners.clear();
                ref_owners(p, m, x as u32, rg[q], rg[q + 1], &mut owners);
                q += 3;
                for o in 0..owners.len() {
                    let ow = owners[o];
                    let in_body = (ow & loader::REF_BODY_EDGE) != 0;
                    let node = ow & loader::REF_MODULE_WIDE;
                    let mut k0 = p.idx().mod_items[m];
                    let mut k1 = p.idx().mod_items[m + 1];
                    if node != loader::REF_MODULE_WIDE {
                        k0 = slot_of(p, m, node);
                        if k0 == SLOT_NONE {
                            continue;
                        }
                        k1 = k0 + 1;
                    }
                    for k in k0..k1 {
                        let plain = plain_fn(p, m, k);
                        let mut ns = ST_FULL;
                        if plain && in_body {
                            ns = if xs == ST_FULL {
                                ST_BODY
                            } else {
                                ST_NONE
                            };
                        } else if plain && xs != ST_FULL {
                            ns = ST_BODY;
                        }
                        if ns <= state[k as usize] {
                            continue;
                        }
                        state.set(k as usize, ns);
                        push_slot_range(p, m, k, &mut pend[m]);
                        pend[m].push(ns);
                    }
                }
            }
            if pend[m].len() != 0 {
                aff.set(m, true);
                if !queued[m] {
                    queued.set(m, true);
                    work.push(m);
                }
            }
        }
    }
}

fn overlay_slots(p: &loader::Package, ov_files: &Vector<str>) Vector<i64> {
    let n = p.modules.len();
    let mut out = Vector::<i64>::with_capacity(n);
    if ov_files.len() == 0 {
        for _ in 0..n {
            out.push(-1);
        }
        return out;
    }
    let no = ov_files.len();
    let vfs = loader::files_set();
    let mut ov_stats = Vector::<Option<fs::Metadata>>::new();
    let mut stats_ready = false;
    for i in 0..n {
        let mut slot: i64 = -1;
        let mf = p.modules.at(i).file.as_str();
        for k in 0..no {
            if ov_files[k] == mf {
                slot = k as i64;
                break;
            }
        }
        if slot < 0 && !vfs && mf.len() != 0 {
            if !stats_ready {
                ov_stats.reserve(no);
                for k in 0..no {
                    let st: Option<fs::Metadata> = switch fs::stat(ov_files[k]) {
                        Ok(m) => Some(m),
                        Err(_) => None,
                    };
                    ov_stats.push(st);
                }
                stats_ready = true;
            }
            if let Ok(mm) = fs::stat(mf) {
                for k in 0..no {
                    if let Some(om) = ov_stats.at(k) {
                        if om.same_file(&mm) {
                            slot = k as i64;
                            break;
                        }
                    }
                }
            }
        }
        out.push(slot);
    }
    return out;
}

fn body_candidate(a: &Ast, ws: u32, we: u32) NodeId {
    if a.b.released {
        return NODE_NONE;
    }
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let it = a.list(items)[i as usize];
        let n = a.at_const(it);
        if n.kind == NodeKind::NODE_INTERFACE {
            let sp = n.span;
            if sp.start <= ws && we <= sp.end {
                return NODE_NONE;
            }
        }
    }
    for id in 1..a.nodes.len() {
        let n = a.at_const(id as NodeId);
        if n.kind != NodeKind::NODE_FUNCTION {
            continue;
        }
        let fd = a.ext(id as NodeId).function;
        if fd.body == NODE_NONE || fd.is_const() {
            continue;
        }
        let bs = a.at_const(fd.body).span;
        if bs.start < ws && we < bs.end {
            return id as NodeId;
        }
    }
    return NODE_NONE;
}

fn publish_lsp_types(p: &mut loader::Package, force: bool) {
    if p.tt.deref().get_ref().len() == 0 {
        return;
    }
    let mut pool_bytes: usize = 0;
    let mut any = false;
    for i in 0..p.modules.len() {
        if p.modules[i].has_ast && p.modules[i].ast.get_ref().gt.p != null {
            let pb = p.modules[i].ast.get_ref().pool.retained();
            if pb != 0 {
                any = true;
                pool_bytes += pb;
            }
        }
    }
    if !any || !force && pool_bytes < 2 * 1024 * 1024 {
        return;
    }
    p.publish_types();
    if p.cir != null {
        let ci = unsafe &mut *(p.cir as *mut iri::Interp);
        ci.remap_types(p);
    }
    let mut pc = replace(&mut p.prove_cache, irl::Keep::new());
    let _ = pc.remap_types(p);
    p.prove_cache = pc;
    if p.prove_resume.owner != 0 {
        let mut pr = replace(&mut p.prove_resume.keep, irl::Keep::new());
        let _ = pr.remap_types(p);
        p.prove_resume.keep = pr;
    }
    Global::trim();
}

/// Incrementally re-analyze `p` against borrowed editor overlays (`ov_files`, `ov_texts`).
/// Returns false when outside the incremental domain (import surface or prelude changed, parse or
/// resolve error, broken prior state); the caller must fall back to full `compile` (`p` may be partial).
pub(package) fn recompile(
    p: &mut loader::Package,
    target: i32,
    root_file: str,
    lint_dir: str,
    ov_files: &Vector<str>,
    ov_texts: &Vector<str>,
    diags: &mut Vector<DiagRec>,
    st: &mut RecompileStats,
) bool {
    let empty_f = Vector::<str>::new();
    let empty_t = Vector::<str>::new();
    return recompile_with_disk(p, target, root_file, lint_dir, ov_files, ov_texts, &empty_f, &empty_t, diags, st);
}

/// Incrementally update `p` from open editor overlays (`ov_*`) and watched on-disk snapshots (`disk_*`):
/// reparse changed modules, classify signature vs body-only edits, invalidate downstream dependents,
/// and re-run resolution/typechecking into `diags`. Returns false when a full reload is required.
pub(package) fn recompile_with_disk(
    p: &mut loader::Package,
    target: i32,
    root_file: str,
    lint_dir: str,
    ov_files: &Vector<str>,
    ov_texts: &Vector<str>,
    disk_files: &Vector<str>,
    disk_texts: &Vector<str>,
    diags: &mut Vector<DiagRec>,
    st: &mut RecompileStats,
) bool {
    let t0 = dutil::ticks_ms();
    let n = p.modules.len();
    for i in 0..n {
        if p.modules[i].has_ast && p.modules[i].ast.get_ref().nodes.len() > 1 && p.modules[i].ast.get_ref().types.len() == 0 {
            return false;
        }
    }
    let ovk = overlay_slots(p, ov_files);
    let dsk = overlay_slots(p, disk_files);
    let mut ra_keys = Vector::<u64>::new();
    let mut ra_vals = Vector::<i32>::new();
    save_ret_attr(p, &mut ra_keys, &mut ra_vals);
    let mut changed = Vector::<usize>::new();
    let mut is_changed = Vector::<bool>::new();
    is_changed.resize_default(n);
    for i in 0..n {
        if ovk[i] >= 0 {
            if !p.orig_source_matches(i, ov_texts[ovk[i] as usize]) {
                changed.push(i);
                is_changed.set(i, true);
            }
        } else if dsk[i] >= 0 && !p.orig_source_matches(i, disk_texts[dsk[i] as usize]) {
            changed.push(i);
            is_changed.set(i, true);
        }
    }
    let mut opened = Vector::<usize>::new();
    for i in 0..n {
        if ovk[i] >= 0 {
            if !is_changed[i] {
                p.hydrate_source_from(i, ov_texts[ovk[i] as usize]);
            } else if !p.hydrate_source(i) {
                return false;
            }
            if p.modules[i].has_ast && p.modules[i].ast.get_ref().b.released {
                reparse_bodies(p, i);
                st.bodies_back += 1;
                if !is_changed[i] {
                    opened.push(i);
                }
            }
        }
    }
    if changed.len() == 0 && opened.len() == 0 {
        release_closed(p, &ovk);
        return true;
    }
    if changed.len() == 0 {
        p.prove_resume = loader::ProveResume::empty();
        let mut aff = Vector::<bool>::new();
        aff.resize_default(n);
        let mut scratch = Vector::<DiagRec>::new();
        for k in 0..opened.len() {
            let i = opened[k];
            if !p.hydrate_closure_sources(i) {
                return false;
            }
            if !lsp_resolve_module(p, i, false, &mut scratch) {
                return false;
            }
            aff.set(i, true);
            st.analyzed += 1;
        }
        for m in 0..n {
            if !aff[m] {
                p.set_module_states(m, loader::IS_CHECKED);
            }
        }
        typecheck_set(p, &mut aff, false, false, root_file, lint_dir, &mut scratch, st);
        if loader::poll_stop() {
            return false;
        }
        publish_lsp_types(p, false);
        release_closed(p, &ovk);
        stats_line(p, "round", t0, st);
        return true;
    }
    p.prove_resume = loader::ProveResume::empty();
    let mut body_sliced = Vector::<bool>::new();
    let mut body_fn = Vector::<NodeId>::new();
    let mut shaped = Vector::<bool>::new();
    let mut win_s = Vector::<u32>::new();
    let mut win_e = Vector::<u32>::new();
    let mut deltas = Vector::<i64>::new();
    for _ in 0..changed.len() {
        body_sliced.push(false);
        body_fn.push(NODE_NONE);
        shaped.push(false);
        win_s.push(0);
        win_e.push(0);
        deltas.push(0);
    }
    for c in 0..changed.len() {
        let i = changed[c];
        if p.modules[i].prelude || !p.modules[i].has_ast {
            return false;
        }
        if !p.hydrate_source(i) {
            return false;
        }
        let nv = if ovk[i] >= 0 {
            ov_texts[ovk[i] as usize]
        } else {
            disk_texts[dsk[i] as usize]
        };
        let file = p.modules[i].file.clone();
        let mut ws: u32 = 0;
        let mut we: u32 = 0;
        let mut delta: i64 = 0;
        {
            let os = p.modules[i].orig_source();
            let mut p0: usize = 0;
            let maxp = if os.len() < nv.len() {
                os.len()
            } else {
                nv.len()
            };
            while p0 < maxp && os[p0] == nv[p0] {
                p0 += 1;
            }
            let mut s0: usize = 0;
            while s0 < maxp - p0 && os[os.len() - 1 - s0] == nv[nv.len() - 1 - s0] {
                s0 += 1;
            }
            ws = p0 as u32;
            we = (os.len() - s0) as u32;
            delta = nv.len() as i64 - os.len() as i64;
        }
        let cand = body_candidate(p.modules[i].ast.get_ref(), ws, we);
        let mut ns9 = String::from_str(nv);
        let mut lx9 = lex::Lexer::new(&mut ns9, &file);
        lx9.scan_tokens();
        if lx9.has_errors() {
            return false;
        }
        let mut ps = par::Parser::new(lx9.take_tokens(), &ns9, &file);
        ps.build_ast();
        if ps.has_errors() {
            return false;
        }
        let na = ps.take_ast();
        let mut osur = String::new();
        let mut nsur = String::new();
        import_surface(p.modules[i].ast.get_ref(), &p.modules[i].source, &mut osur);
        import_surface(&na, &ns9, &mut nsur);
        if osur.as_str() != nsur.as_str() {
            return false;
        }
        let old_sh = p.modules[i].ast.get_ref().shape_hash;
        let old_sn = p.modules[i].ast.get_ref().shape_nodes;
        let old_sc = p.modules[i].ast.get_ref().shape_children;
        let old_gt = p.modules[i].ast.get_ref().gt.p;
        let _ = replace(p.modules[i].ast.get_mut(), na);
        p.modules[i].ast.get_mut().module = i as ModuleId;
        p.modules[i].ast.get_mut().gt.p = old_gt;
        p.refresh_gen_syntax();
        p.modules[i].src_id = dutil::str_id(&ns9);
        p.modules[i].tok_id = 0;
        p.modules[i].loc_tok_id = 0;
        p.modules[i].mtime = 0;
        p.modules[i].source = ns9;
        p.modules[i].orig_src_len = 0xFFFFFFFF;
        p.platform_filter_module(i, target);
        stamp_shape(p.modules[i].ast.get_mut());
        let new_a = p.modules[i].ast.get_ref();
        if old_sn != 0 && old_sh == new_a.shape_hash && old_sn == new_a.shape_nodes && old_sc == new_a.shape_children {
            if cand != NODE_NONE {
                body_sliced.set(c, true);
                body_fn.set(c, cand);
                win_s.set(c, ws);
                deltas.set(c, delta);
                st.body_only += 1;
            } else {
                shaped.set(c, true);
                win_s.set(c, ws);
                win_e.set(c, (we as i64 + delta) as u32);
            }
        }
        st.reparsed += 1;
    }
    let mut all_body = changed.len() != 0 && p.sched.built;
    for c in 0..changed.len() {
        if !body_sliced[c] {
            all_body = false;
            break;
        }
    }
    let mut fresh_ids = Vector::<bool>::new();
    fresh_ids.resize_default(n);
    if all_body {
        for c in 0..changed.len() {
            let m = changed[c];
            p.shift_mod_item_starts(m, win_s[c], deltas[c]);
            gitems::refresh_body_hi(p, m);
        }
    } else {
        if !p.hydrate_all_sources() {
            return false;
        }
        p.build_index();
        gitems::open(p);
        for c in 0..changed.len() {
            if !body_sliced[c] && !shaped[c] {
                fresh_ids.set(changed[c], true);
            }
        }
        for k in 0..ra_keys.len() {
            let m = (ra_keys[k] >> 32) as usize;
            if !fresh_ids[m] {
                p.set_item_ret_attr(m as ModuleId, (ra_keys[k] & 0xFFFFFFFFu64) as NodeId, ra_vals[k] != 0);
            }
        }
    }
    let mut erring = Vector::<bool>::new();
    erring.resize_default(n);
    for k in 0..diags.len() {
        let d = diags.at(k);
        if d.severity == 1 && d.module as usize < n {
            erring.set(d.module as usize, true);
        }
    }
    let mut aff = Vector::<bool>::new();
    for _ in 0..n {
        aff.push(false);
    }
    for k in 0..opened.len() {
        aff.set(opened[k], true);
    }
    let mut seeds = Vector::<Vector<u32>>::new();
    let mut bseeds = Vector::<Vector<u32>>::new();
    for _ in 0..n {
        seeds.push(Vector::<u32>::new());
        bseeds.push(Vector::<u32>::new());
    }
    let mut wide = Vector::<bool>::new();
    for c in 0..changed.len() {
        aff.set(changed[c], true);
        let mut w = !body_sliced[c] && !shaped[c];
        if shaped[c] && touched_items(p, changed[c], win_s[c], win_e[c], &mut seeds[changed[c]]) {
            w = true;
        }
        if body_sliced[c] {
            let k = slot_of(p, changed[c], body_fn[c]);
            if k != SLOT_NONE && slot_node(p, k) == body_fn[c] {
                bseeds[changed[c]].push(k);
            } else {
                w = true;
            }
        }
        wide.push(w);
    }
    let mut kept = Vector::<bool>::new();
    kept.resize_default(n);
    for m in 0..n {
        if aff[m] {
            continue;
        }
        let clo = unsafe &*p.module_closure(m as ModuleId);
        let mut hit = false;
        for j in 0..clo.len() {
            for c in 0..changed.len() {
                if clo[j] as usize != changed[c] || body_sliced[c] {
                    continue;
                }
                if wide[c] || erring[m] {
                    hit = true;
                } else {
                    kept.set(m, true);
                }
            }
        }
        if hit {
            aff.set(m, true);
        }
    }
    propagate_touched(p, &seeds, &bseeds, &mut aff);
    for m in 0..n {
        if kept[m] && !aff[m] {
            st.kept += 1;
        }
    }
    for m in 0..n {
        if aff[m] && !p.hydrate_closure_sources(m) {
            return false;
        }
        if aff[m] && p.modules[m].has_ast && p.modules[m].ast.get_ref().b.released {
            reparse_bodies(p, m);
            st.bodies_back += 1;
        }
    }
    let mut nd = Vector::<DiagRec>::new();
    for i in 0..n {
        if !aff[i] {
            continue;
        }
        let lw = lsp_lint_wanted(p, i, root_file, lint_dir);
        if !lsp_resolve_module(p, i, lw, &mut nd) {
            return false;
        }
        st.analyzed += 1;
    }
    for m in 0..n {
        if !aff[m] {
            p.set_module_states(m, loader::IS_CHECKED);
        }
    }
    typecheck_set(p, &mut aff, true, true, root_file, lint_dir, &mut nd, st);
    if loader::poll_stop() {
        return false;
    }
    if p.reach_scanned {
        rescan_reach(p, &aff);
    } else if any_reach_reader(p, root_file, lint_dir) {
        p.reach_stale = true;
    }
    while p.bc_pending.len() < n {
        p.bc_pending.push(false);
    }
    for m in 0..n {
        if aff[m] && p.modules[m].has_ast && lsp_lint_wanted(p, m, root_file, lint_dir) {
            p.bc_pending.set(m, true);
        }
    }
    let mut rebc = Vector::<bool>::new();
    rebc.resize_default(n);
    for k in 0..ra_keys.len() {
        let x = (ra_keys[k] >> 32) as usize;
        let node = (ra_keys[k] & 0xFFFFFFFFu64) as NodeId;
        if fresh_ids[x] || p.item_ret_attr(x as ModuleId, node) == ra_vals[k] {
            continue;
        }
        for q in 0..n {
            if aff[q] || rebc[q] || !p.modules[q].has_ast || !lsp_lint_wanted(p, q, root_file, lint_dir) || !refers(
                p,
                q,
                x as u32,
                node,
                node,
            ) {
                continue;
            }
            if p.modules[q].ast.get_ref().b.released {
                ensure_bodies(p, q);
                st.bodies_back += 1;
            }
            rebc.set(q, true);
            p.bc_pending.set(q, true);
        }
    }
    reach_settle(p, root_file, lint_dir, st);
    if loader::poll_stop() {
        return false;
    }
    {
        let mut gone = Vector::<bool>::with_capacity(n);
        for q in 0..n {
            gone.push(aff[q] || rebc[q]);
        }
        prove_cache_drop(p, &gone);
    }
    let affr = &aff;
    diags.retain(|d: &DiagRec| d.module as usize < n && !affr[d.module as usize]);
    for i in 0..n {
        if aff[i] {
            load_diags(p, i, diags);
        }
    }
    let rebr = &rebc;
    diags.retain(|d: &DiagRec| !rebr[d.module as usize] || d.phase != PH_BORROW);
    diags.reserve(nd.len());
    nd.reverse();
    loop {
        switch nd.pop() {
            Some(d) => {
                diags.push(d);
            },
            _ => {
                break;
            },
        }
    }
    lsp_unused_items(p, root_file, lint_dir, diags);
    publish_lsp_types(p, st.analyzed > 4);
    release_closed(p, &ovk);
    stats_line(p, "round", t0, st);
    return true;
}

// Run the incremental frontend pipeline (imports, resolution, typechecking, const-eval, and lints)
// on invalidated modules in `p` starting at `p.root_module`, appending diagnostics to `diags`.
fn run_pipeline(
    p: &mut loader::Package,
    target: i32,
    root_file: str,
    lint_dir: str,
    pre_cir: *mut iri::Interp,
    diags: &mut Vector<DiagRec>,
) RecompileStats {
    let mut st = RecompileStats {};
    p.tok_scratch.clear();
    p.tok_scratch.shrink_to_fit();
    let from = p.root_module as usize;
    let n = p.modules.len();
    for i in from..n {
        if !p.modules[i].has_ast {
            harvest_parse_errors(p, i, diags);
        }
        load_diags(p, i, diags);
    }
    p.platform_filter(target);
    if from > 0 {
        p.index_append();
    }
    for i in 0..n {
        if p.modules[i].has_ast && (i >= from || p.modules[i].ast.get_ref().shape_nodes == 0) {
            stamp_shape(p.modules[i].ast.get_mut());
        }
    }
    let mut lint_mask = Vector::<bool>::with_capacity(n);
    for i in 0..n {
        lint_mask.push(lsp_lint_wanted(p, i, root_file, lint_dir));
    }
    let mut res_ok = Vector::<bool>::new();
    let mut all_ok = true;
    let use_par = p.jobs != 1 && n > from + 1;
    if use_par || from > 0 {
        if loader::poll_stop() {
            return st;
        }
        let mut rs_errs = Vector::<diag::Errors>::new();
        emit::lsp_resolve_stage(p, &lint_mask, &mut rs_errs, &mut res_ok);
        for i in from..n {
            drain_errors(rs_errs.at(i), i as u32, PH_ANALYSIS, diags);
            all_ok = res_ok[i] && p.modules[i].has_ast && all_ok;
        }
    } else {
        for i in 0..n {
            if loader::poll_stop() {
                return st;
            }
            let ok = p.modules[i].has_ast && lsp_resolve_module(p, i, lint_mask[i], diags);
            res_ok.push(ok);
            all_ok = ok && all_ok;
        }
        gitems::open(p);
    }
    if loader::poll_stop() {
        return st;
    }
    let mut set = Vector::<bool>::new();
    set.resize_default(n);
    for i in 0..n {
        let mut gate = res_ok[i];
        if gate && !all_ok {
            let clo = unsafe &*p.module_closure(i as ModuleId);
            for j in 0..clo.len() {
                if !res_ok[clo[j] as usize] {
                    gate = false;
                }
            }
        }
        set.set(i, gate);
        if !gate && p.modules[i].has_ast {
            record_refs(p, i);
        }
    }
    if all_ok && (use_par || from > 0) {
        let pkg = p as *mut loader::Package;
        let mut cirv = lsp_engine(p);
        if pre_cir != null {
            let pc = unsafe &mut *pre_cir;
            cirv.pending = replace(&mut pc.pending, Vector::<u64>::new());
            cirv.pending_consts = replace(&mut pc.pending_consts, Vector::<u64>::new());
            cirv.pending_strict = replace(&mut pc.pending_strict, Vector::<bool>::new());
            cirv.inst_asserts = replace(&mut pc.inst_asserts, Vector::<iri::InstAssert>::new());
        }
        p.cir = &mut cirv;
        let mut tc_errs = Vector::<diag::Errors>::new();
        let _ = emit::lsp_typecheck_stage(p, &lint_mask, &mut tc_errs);
        if loader::poll_stop() {
            p.cir = null;
            return st;
        }
        let mut tc_bad = Vector::<bool>::new();
        tc_bad.resize_default(n);
        for i in from..n {
            tc_bad.set(i, tc_errs.at(i).has_errors());
            drain_errors(tc_errs.at(i), i as u32, PH_ANALYSIS, diags);
        }
        let sps = gitems::spans_all(p);
        let lint_prelude = unused_prelude(p, root_file, lint_dir);
        for i in 0..n {
            if p.modules[i].has_ast {
                record_refs(p, i);
                if !p.modules[i].prelude || lint_prelude {
                    record_item_edges(p, i, &sps);
                }
            }
        }
        for i in from..n {
            if loader::poll_stop() {
                p.cir = null;
                return st;
            }
            if !tc_bad[i] && lint_mask[i] {
                let mut errs = diag::Errors::new();
                emit::feature_errors(p, i, &mut errs);
                emit::feature_lints(p, i, &mut errs);
                if errs.errors.len() != 0 || errs.warns.len() != 0 {
                    errs.finalize(&p.modules[i].source, &p.modules[i].file);
                    drain_errors(&errs, i as u32, PH_ANALYSIS, diags);
                }
            }
        }
        cirv.all_typed = true;
        let bm = cirv.body_mark();
        for i in from..n {
            if loader::poll_stop() {
                p.cir = null;
                return st;
            }
            if !tc_bad[i] && lint_mask[i] {
                let mut errs = diag::Errors::new();
                emit::check_always_panics_module(p, i, &mut errs);
                if errs.errors.len() != 0 {
                    errs.finalize(&p.modules[i].source, &p.modules[i].file);
                    drain_errors(&errs, i as u32, PH_ANALYSIS, diags);
                }
                if (i & 7) == 7 {
                    cirv.release_pass(bm);
                }
            }
        }
        cirv.release_pass(bm);
        let mut fx = FlushCtx { p: pkg, nd: diags };
        let fxp = ((&mut fx) as *mut FlushCtx) as *mut void;
        cirv.flush_asserts(lsp_flush_assert, fxp);
        cirv.flush_consts(lsp_flush_const, fxp);
        p.cir = null;
    } else {
        if from > 0 {
            let sps = gitems::spans_all(p);
            let lint_prelude = unused_prelude(p, root_file, lint_dir);
            for i in 0..from {
                set.set(i, false);
                p.set_module_states(i, loader::IS_CHECKED);
                if p.modules[i].has_ast {
                    record_refs(p, i);
                    if !p.modules[i].prelude || lint_prelude {
                        record_item_edges(p, i, &sps);
                    }
                }
            }
        }
        typecheck_set(p, &mut set, all_ok, true, root_file, lint_dir, diags, &mut st);
        if from > 0 {
            for i in 0..from {
                set.set(i, true);
            }
        }
    }
    if loader::poll_stop() {
        return st;
    }
    publish_lsp_types(p, true);
    p.carry.prove_mh = Vector::<u64>::new();
    p.carry.prove_nonfn = Vector::<u64>::new();
    p.carry.prove_shell_h = Vector::<u64>::new();
    p.carry.prove_shells = Vector::<u64>::new();
    p.carry.prove_sym_off = Vector::<u32>::new();
    p.carry.prove_sym_len = Vector::<u32>::new();
    p.carry.prove_sids = Vector::<u64>::new();
    if any_reach_reader(p, root_file, lint_dir) {
        rescan_reach(p, &set);
        p.reach_scanned = true;
    } else {
        while p.reach_scans.len() < n {
            p.reach_scans.push(loader::ReachScan::new());
        }
    }
    p.bc_pending = Vector::<bool>::new();
    p.bc_pending.resize_default(n);
    p.recur.reported = Vector::<bool>::with_capacity(n);
    p.recur.mods = Vector::<recur::Sums>::with_capacity(n);
    for i in 0..n {
        let wanted = p.modules[i].has_ast && lint_mask[i];
        if set[i] && wanted {
            p.bc_pending.set(i, true);
        }
        p.recur.reported.push(wanted);
        p.recur.mods.push(recur::Sums::new());
    }
    reach_settle(p, root_file, lint_dir, &mut st);
    if loader::poll_stop() {
        return st;
    }
    lsp_unused_items(p, root_file, lint_dir, diags);
    let mut ovk = Vector::<i64>::new();
    {
        let mut views = Vector::<str>::new();
        for k in 0..p.overlay_files.len() {
            views.push(&p.overlay_files[k]);
        }
        ovk = overlay_slots(p, &views);
    }
    release_closed(p, &ovk);
    Global::trim();
    return st;
}

fn typecheck_set(
    p: &mut loader::Package,
    set: &mut Vector<bool>,
    panics: bool,
    lint: bool,
    root_file: str,
    lint_dir: str,
    nd: &mut Vector<DiagRec>,
    st: &mut RecompileStats,
) {
    let n = p.modules.len();
    let pkg = p as *mut loader::Package;
    let mut order = dep_order(p, set);
    let sps = gitems::spans_all(p);
    let lint_prelude = unused_prelude(p, root_file, lint_dir);
    for pass in 0..n + 1 {
        for k in 0..order.len() {
            p.reset_module_states(order[k]);
        }
        let mut cirv = lsp_engine(p);
        p.cir = &mut cirv;
        let mut again = Vector::<bool>::new();
        again.resize_default(n);
        let mut tc_bad = Vector::<bool>::new();
        tc_bad.resize_default(n);
        let mut prelude_pub = false;
        let mut prov_bytes: usize = 0;
        for k in 0..order.len() {
            if loader::poll_stop() {
                p.cir = null;
                return;
            }
            let i = order[k];
            if pass == 0 && !prelude_pub && !p.modules[i].prelude {
                prelude_pub = true;
                publish_lsp_types(p, true);
                prov_bytes = 0;
            }
            let lw = lint && lsp_lint_wanted(p, i, root_file, lint_dir);
            if pass != 0 {
                nd.retain(|d: &DiagRec| d.module as usize != i);
                if !lsp_resolve_module(p, i, lw, nd) {
                    continue;
                }
            }
            let miss0 = cirv.body_miss_n;
            tc_bad.set(i, !lsp_typecheck_module(p, i, lw, nd));
            record_refs(p, i);
            if !p.modules[i].prelude || lint_prelude {
                record_item_edges(p, i, &sps);
            }
            if cirv.body_miss_n != miss0 {
                again.set(i, true);
            }
            if p.modules[i].has_ast && p.modules[i].ast.get_ref().gt.p != null {
                prov_bytes += p.modules[i].ast.get_ref().pool.retained();
                if prov_bytes >= 16 * 1024 * 1024 {
                    publish_lsp_types(p, true);
                    prov_bytes = 0;
                }
            }
        }
        for k in 0..order.len() {
            if loader::poll_stop() {
                p.cir = null;
                return;
            }
            let i = order[k];
            if !tc_bad[i] && lsp_lint_wanted(p, i, root_file, lint_dir) {
                let mut errs = diag::Errors::new();
                emit::feature_errors(p, i, &mut errs);
                if lint {
                    emit::feature_lints(p, i, &mut errs);
                }
                if errs.errors.len() != 0 || errs.warns.len() != 0 {
                    errs.finalize(&p.modules[i].source, &p.modules[i].file);
                    drain_errors(&errs, i as u32, PH_ANALYSIS, nd);
                }
            }
        }
        if panics {
            cirv.all_typed = true;
            let bm = cirv.body_mark();
            for k in 0..order.len() {
                if loader::poll_stop() {
                    p.cir = null;
                    return;
                }
                let i = order[k];
                if !tc_bad[i] && lsp_lint_wanted(p, i, root_file, lint_dir) {
                    let miss0 = cirv.body_miss_n;
                    let mut errs = diag::Errors::new();
                    emit::check_always_panics_module(p, i, &mut errs);
                    if errs.errors.len() != 0 {
                        errs.finalize(&p.modules[i].source, &p.modules[i].file);
                        drain_errors(&errs, i as u32, PH_ANALYSIS, nd);
                    }
                    if cirv.body_miss_n != miss0 {
                        again.set(i, true);
                    }
                    if (k & 7) == 7 {
                        cirv.release_pass(bm);
                    }
                }
            }
            cirv.release_pass(bm);
            let mut deferred = Vector::<bool>::new();
            deferred.resize_default(n);
            for k in 0..cirv.pending.len() {
                deferred.set(cirv.pending_module(k) as usize, true);
            }
            for k in 0..cirv.pending_consts.len() {
                deferred.set((cirv.pending_consts[k] >> 32) as usize, true);
            }
            let miss0 = cirv.body_miss_n;
            let mut fx = FlushCtx { p: pkg, nd: nd };
            let fxp = ((&mut fx) as *mut FlushCtx) as *mut void;
            cirv.flush_asserts(lsp_flush_assert, fxp);
            cirv.flush_consts(lsp_flush_const, fxp);
            if cirv.body_miss_n != miss0 {
                for m in 0..n {
                    if deferred[m] {
                        again.set(m, true);
                    }
                }
            }
        }
        p.cir = null;
        let mut back = false;
        for m in 0..cirv.body_missing.len() {
            if cirv.body_missing[m] && p.modules[m].has_ast && p.modules[m].ast.get_ref().b.released {
                reparse_bodies(p, m);
                hold_bodies(p, m);
                st.bodies_back += 1;
                set.set(m, true);
                again.set(m, true);
                back = true;
            }
        }
        if !back {
            return;
        }
        st.passes += 1;
        order = dep_order(p, &again);
    }
}

fn drop_phase(nd: &mut Vector<DiagRec>, i: usize, phase: u8) bool {
    let before = nd.len();
    nd.retain(|d: &DiagRec| d.module as usize != i || d.phase != phase);
    return nd.len() != before;
}

// Callback state passed to diagnostic flushers converting compiler `diag::Errors` into `DiagRec`s.
struct FlushCtx {
    pub(package) p: *const loader::Package,
    pub(package) nd: *mut Vector<DiagRec>,
}

fn lsp_flush_assert(ctx: *mut void, m: ModuleId, cond: NodeId, msg: *const char) {
    flush_rec(ctx, dc::STATIC_ASSERTION_FAILED, m, cond, emit::flush_assert_text(msg));
}

fn lsp_flush_const(ctx: *mut void, m: ModuleId, decl: NodeId, msg: *const char) {
    flush_rec(ctx, dc::CONST_EVAL_FAILED, m, decl, emit::flush_const_text(msg));
}

fn flush_rec(ctx: *mut void, code: u16, m: ModuleId, id: NodeId, msg: String) {
    let fx = unsafe &*(ctx as *const FlushCtx);
    let mm = unsafe &(*fx.p).modules[m as usize];
    let mut errs = diag::Errors::new();
    errs.emit_span(code, mm.ast.get_ref().at_const(id).span, msg);
    errs.finalize(&mm.source, &mm.file);
    drain_errors(&errs, m, PH_ANALYSIS, unsafe &mut *fx.nd);
}

fn dep_order(p: &mut loader::Package, set: &Vector<bool>) Vector<usize> {
    let n = p.modules.len();
    let mut seen = Vector::<bool>::new();
    seen.resize_default(n);
    let mut out = Vector::<usize>::new();
    for pass in 0..2 {
        for i in 0..n {
            if set[i] && !seen[i] && p.modules[i].prelude == (pass == 0) && has_items(p, i) {
                dep_visit(p, set, &mut seen, &mut out, i);
            }
        }
    }
    for i in 0..n {
        if set[i] && !seen[i] {
            out.push(i);
        }
    }
    return out;
}

const fn has_items(p: &loader::Package, i: usize) bool {
    return p.idx().mod_items[i] != p.idx().mod_items[i + 1];
}

fn dep_visit(p: &mut loader::Package, set: &Vector<bool>, seen: &mut Vector<bool>, out: &mut Vector<usize>, i: usize) {
    seen.set(i, true);
    for j in 0..p.modules.len() {
        let clo = unsafe &*p.module_closure(i as ModuleId);
        if j >= clo.len() {
            break;
        }
        let c = clo[j] as usize;
        if set[c] && !seen[c] && has_items(p, c) {
            dep_visit(p, set, seen, out, c);
        }
    }
    out.push(i);
}

fn reparse_bodies(p: &mut loader::Package, i: usize) {
    let _ = p.hydrate_source(i);
    let file = p.modules[i].file.clone();
    let mut na = if p.modules[i].orig_src_len != 0xFFFFFFFF {
        let mut rsrc = String::from_str(p.modules[i].orig_source());
        let mut lx = lex::Lexer::new(&mut rsrc, &file);
        lx.scan_tokens();
        assert(!lx.has_errors(), "a parsed module lexes again");
        let toks = lx.take_tokens();
        let mut ps = par::Parser::new(toks, &rsrc, &file);
        ps.build_ast();
        assert(!ps.has_errors(), "a parsed module parses again");
        ps.take_ast()
    } else {
        let mut lx = lex::Lexer::new(&mut p.modules[i].source, &file);
        lx.scan_tokens();
        assert(!lx.has_errors(), "a parsed module lexes again");
        let toks = lx.take_tokens();
        let mut ps = par::Parser::new(toks, &p.modules[i].source, &file);
        ps.build_ast();
        assert(!ps.has_errors(), "a parsed module parses again");
        ps.take_ast()
    };
    let _ = replace(&mut p.modules[i].ast.get_mut().b, replace(&mut na.b, BodyArena::new()));
    p.prune_build_sites(i);
}

fn hold_bodies(p: &mut loader::Package, m: usize) {
    while p.body_hold.len() <= m {
        p.body_hold.push(false);
    }
    p.body_hold.set(m, true);
}

fn release_closed(p: &mut loader::Package, ovk: &Vector<i64>) {
    let n = p.modules.len();
    let mut any_bc = false;
    for i in 0..p.bc_pending.len().min(n) {
        if p.bc_pending[i] {
            any_bc = true;
            break;
        }
    }
    for i in 0..n {
        let held = kept(p, i) || i < p.bc_pending.len() && p.bc_pending[i] || resume_reads(p, i);
        if ovk[i] < 0 && p.modules[i].has_ast && !p.modules[i].ast.get_ref().b.released && !held {
            p.modules[i].ast.get_mut().release_bodies();
            p.modules[i].ast.get_mut().compact_closed();
        }
        if !p.keep_bodies && !any_bc && ovk[i] < 0 && !held {
            p.release_source(i);
        }
    }
    p.clear_src_cache();
    if !any_bc && !p.keep_bodies {
        trim_lsp_sched(&mut p.sched);
        if !p.lsp_packed {
            repack_closed(p, ovk);
            p.lsp_packed = true;
        }
    }
}

const fn kept(p: &loader::Package, m: usize) bool {
    return m < p.body_hold.len() && p.body_hold[m] || p.keep_bodies && p.modules[m].pkg != loader::PKG_STD && p.modules[m].pkg != loader::PKG_FFI;
}

pub(package) fn hydrate_refs(p: &mut loader::Package, d: DefId) {
    ensure_bodies(p, d.module as usize);
    if Ast::in_body(d.node) {
        return;
    }
    for m in 0..p.modules.len() {
        if m != d.module as usize && refers(p, m, d.module, d.node, d.node) {
            ensure_bodies(p, m);
        }
    }
}

pub(package) fn ensure_bodies(p: &mut loader::Package, i: usize) {
    if !p.modules[i].has_ast || !p.modules[i].ast.get_ref().b.released {
        return;
    }
    let mut was_rel = Vector::<u32>::new();
    for k in 0..p.src_released.len().min(p.modules.len()) {
        if p.src_released[k] {
            was_rel.push(k as u32);
        }
    }
    if !p.hydrate_closure_sources(i) {
        return;
    }
    if resume_reads(p, i) {
        p.prove_resume = loader::ProveResume::empty();
    }
    let mut gone = Vector::<bool>::new();
    gone.resize_default(p.modules.len());
    gone.set(i, true);
    prove_cache_drop(p, &gone);
    reparse_bodies(p, i);
    let typed = p.modules[i].ast.get_ref().types.len() != 0;
    let mut nd = Vector::<DiagRec>::new();
    let mut st = RecompileStats {};
    if lsp_resolve_module(p, i, false, &mut nd) && typed {
        let mut set = Vector::<bool>::new();
        set.resize_default(p.modules.len());
        set.set(i, true);
        typecheck_set(p, &mut set, false, false, "", "", &mut nd, &mut st);
    }
    for k in 0..was_rel.len() {
        let q = was_rel[k] as usize;
        if q != i {
            p.release_source(q);
        }
    }
}

fn save_ret_attr(p: &loader::Package, keys: &mut Vector<u64>, vals: &mut Vector<i32>) {
    if !p.sched.built {
        return;
    }
    for it in 0..p.idx().items.len() {
        let meta = p.idx().items.at(it);
        let v = p.item_ret_attr(meta.module, meta.node);
        if v == 0 || v == 1 {
            keys.push(meta.module as u64 << 32 | meta.node as u64);
            vals.push(v);
        }
    }
}

fn lsp_unused_items(p: &mut loader::Package, root_file: str, lint_dir: str, diags: &mut Vector<DiagRec>) {
    diags.retain(|d: &DiagRec| d.phase != PH_UNUSED);
    let n = p.modules.len();
    for k in 0..diags.len() {
        if diags.at(k).severity == 1 && diags.at(k).phase == PH_ANALYSIS {
            return;
        }
    }
    let prelude = unused_prelude(p, root_file, lint_dir);
    for m in 0..n {
        if p.modules[m].has_ast && (!p.modules[m].prelude || prelude) && (p.modules[m].ast.get_ref().types.len() == 0 || m >= p.item_edges.len()) {
            return;
        }
    }
    build_final_edges(p);
    let mut wanted = Vector::<bool>::with_capacity(n);
    for m in 0..n {
        wanted.push(lsp_lint_wanted(p, m, root_file, lint_dir));
    }
    let mut sink = Vector::<diag::Errors>::with_capacity(n);
    for _ in 0..n {
        sink.push(diag::Errors::new());
    }
    let sp = (&mut sink) as *mut Vector<diag::Errors>;
    if p.lint_set.len() != 0 || !prelude {
        emit::lint_unused_items(p, -1, sp);
    } else {
        let own = replace(&mut p.lint_set, wanted);
        emit::lint_unused_items(p, -1, sp);
        p.lint_set = own;
    }
    for m in 0..n {
        if sink[m].has_warnings() {
            let src = p.source_of(m);
            sink.index_mut(m).finalize(src, &p.modules[m].file);
            drain_errors(sink.at(m), m as u32, PH_UNUSED, diags);
        }
    }
    p.clear_src_cache();
    p.sched.fin_off = Vector::<u32>::new();
    p.sched.fin_edges = Vector::<u32>::new();
    p.sched.final_edges = false;
    trim_lsp_sched(&mut p.sched);
}

fn trim_lsp_sched(s: &mut loader::ItemSched) {
    s.ncomp = 0;
    s.pre_off = Vector::<u32>::new();
    s.pre_edges = Vector::<u32>::new();
    s.comp = Vector::<u32>::new();
    s.cdep_off = Vector::<u32>::new();
    s.cdep = Vector::<u32>::new();
    s.citem_off = Vector::<u32>::new();
    s.citem = Vector::<u32>::new();
    s.xoff = Vector::<u32>::new();
    s.xtgt = Vector::<u32>::new();
    s.shp_off = Vector::<u32>::new();
    s.shp_edges = Vector::<u32>::new();
    s.skey = Vector::<u64>::new();
    s.sig_hash = Vector::<u64>::new();
    s.pin_n = Vector::<u32>::new();
    s.bnames = Vector::<u64>::new();
    *s.dyn_edges.get_mut() = Set::<u64>::new();
}

fn repack_str(s: &mut String) {
    let n = s.len();
    if n == 0 {
        if s.capacity() != 0 {
            *s = String::new();
        }
        return;
    }
    if n <= 32640 {
        *s = String::from_str(s.as_str());
    }
}

fn repack_closed(p: &mut loader::Package, ovk: &Vector<i64>) {
    p.dir_cache = loader::DirCache {};
    p.tok_scratch.clear();
    p.tok_scratch.shrink_to_fit();
    Global::trim();
    let n = p.modules.len();
    for i in 0..n {
        repack_str(&mut p.modules[i].path);
        repack_str(&mut p.modules[i].file);
        repack_str(&mut p.modules[i].scope);
        let held = kept(p, i);
        if ovk[i] < 0 && p.modules[i].has_ast && !held {
            p.modules[i].ast.get_mut().repack_small();
        }
        if i < p.def_refs.len() {
            repack_small_vec(&mut p.def_refs[i]);
        }
        if i < p.item_edges.len() {
            repack_small_vec(&mut p.item_edges[i]);
        }
        if i < p.recur.mods.len() {
            p.recur.mods[i].repack_small();
        }
    }
    repack_small_vec(&mut p.sched.key);
    repack_small_vec(&mut p.sched.by_node);
    repack_small_vec(&mut p.sched.by_node_key);
    repack_small_vec(&mut p.sched.top_lo);
    repack_small_vec(&mut p.sched.body_hi);
    repack_small_vec(&mut p.sched.pin_hi);
    repack_small_vec(&mut p.sched.state);
    repack_small_vec(&mut p.sched.ret_attr);
    Global::trim();
}

fn unused_prelude(p: &mut loader::Package, root_file: str, lint_dir: str) bool {
    for m in 0..p.modules.len() {
        if p.modules[m].prelude && lsp_lint_wanted(p, m, root_file, lint_dir) {
            return true;
        }
    }
    return false;
}

fn build_final_edges(p: &mut loader::Package) {
    let mut total: usize = 0;
    let lim = p.modules.len().min(p.item_edges.len());
    for m in 0..lim {
        total += p.item_edges.at(m).len();
    }
    let mut ev = Vector::<u64>::with_capacity(total);
    for m in 0..lim {
        let es = p.item_edges.at(m);
        let mut last_ow: NodeId = NODE_NONE;
        let mut last_o: u32 = loader::ITEM_NONE;
        let mut last_key: u64 = 0xFFFFFFFFFFFFFFFFu64;
        let mut last_t: u32 = loader::ITEM_NONE;
        for k in 0..es.len() {
            let e = es.at(k);
            let o = if e.owner == last_ow {
                last_o
            } else {
                last_ow = e.owner;
                last_o = p.item_of(m as ModuleId, e.owner);
                last_o
            };
            let t = if e.key == last_key {
                last_t
            } else {
                last_key = e.key;
                last_t = p.item_of((e.key >> 32) as ModuleId, (e.key & 0xFFFFFFFFu64) as NodeId);
                last_t
            };
            assert(o != loader::ITEM_NONE && t != loader::ITEM_NONE, "a recorded item edge names two items");
            ev.push(o as u64 << 32 | t as u64);
        }
    }
    gitems::build_final_fin_only(p, &ev);
}

pub(package) fn lower_item(p: &mut loader::Package, d: DefId, out: &mut core::CoreBody) bool {
    let m = d.module as usize;
    if m >= p.modules.len() || !p.modules[m].has_ast || p.modules[m].ast.get_ref().types.len() == 0 {
        return false;
    }
    let mut was_rel = Vector::<u32>::new();
    for k in 0..p.src_released.len().min(p.modules.len()) {
        if p.src_released[k] {
            was_rel.push(k as u32);
        }
    }
    ensure_bodies(p, m);
    if !p.hydrate_closure_sources(m) {
        for k in 0..was_rel.len() {
            p.release_source(was_rel[k] as usize);
        }
        return false;
    }
    let pkg = p as *mut loader::Package;
    let mut ow = bfx::Owner::new(pkg);
    let mut ctx = bfi::BorrowCtx::new();
    ctx.elaborate = true;
    reach_for(p, m);
    let mut cirv = lsp_engine(p);
    cirv.all_typed = true;
    p.cir = &mut cirv;
    {
        let mm = &mut p.modules[m];
        let src = mm.source.as_str().ptr() as *const char;
        let len = mm.source.len();
        let mut t = tc::TypeChecker::new(mm.ast.get_mut(), unsafe str::from_raw(src as *const u8, len), pkg);
        let mut bodies = Vector::<irl::Lowerer>::new();
        t.bc_item(d.node, &mut ow, &mut ctx, &mut bodies);
    }
    p.cir = null;
    reach_off(p);
    for k in 0..was_rel.len() {
        p.release_source(was_rel[k] as usize);
    }
    for i in 0..ctx.lower_pool.len() {
        let b = &ctx.lower_pool[i].body;
        if b.owner.module == d.module && b.owner.node == d.node {
            *out = replace(&mut ctx.lower_pool.index_mut(i).body, core::CoreBody::new(d, d.module));
            return true;
        }
    }
    return false;
}

/// Outcome of one cooperative background borrowck/prover slice (`borrowck_pending`).
pub(package) struct BcRound {
    pub(package) canceled: bool, // interrupted early by incoming LSP input
    pub(package) changed: bool, // diagnostics changed and should be republished
    pub(package) checked: bool,
}

fn bc_ready(p: &mut loader::Package, m: usize, err: &Vector<bool>) bool {
    if err[m] {
        return false;
    }
    let clo = unsafe &*p.module_closure(m as ModuleId);
    for j in 0..clo.len() {
        let c = clo[j] as usize;
        if err[c] || p.modules[c].has_ast && p.modules[c].ast.get_ref().types.len() == 0 {
            return false;
        }
    }
    return true;
}

fn bc_module(
    p: &mut loader::Package,
    m: usize,
    ow: &mut bfx::Owner,
    ctx: &mut bfi::BorrowCtx,
    stop: fn(*mut void, bool) bool,
    sctx: *mut void,
) Option<diag::Errors> {
    let pkg = p as *mut loader::Package;
    let mut items = Vector::<NodeId>::new();
    {
        let a = p.modules[m].ast.get_ref();
        let pl = a.at_const(a.root).as_data.program.items;
        for i in 0..pl.len {
            items.push(a.list(pl)[i as usize]);
        }
    }
    let mm = &mut p.modules[m];
    let src = mm.source.as_str().ptr() as *const char;
    let len = mm.source.len();
    let file = mm.file.clone();
    let mut t = tc::TypeChecker::new(mm.ast.get_mut(), unsafe str::from_raw(src as *const u8, len), pkg);
    let mut bodies = Vector::<irl::Lowerer>::new();
    for k in 0..items.len() {
        if stop(sctx, false) {
            return None;
        }
        t.bc_item(items[k], ow, ctx, &mut bodies);
    }
    t.errors.finalize(unsafe str::from_raw(src as *const u8, len), &file);
    return Some(replace(&mut t.errors, diag::Errors::new()));
}

fn parse_back_demanded(p: &mut loader::Package, cirv: &iri::Interp) bool {
    let mut back = false;
    for m in 0..cirv.body_missing.len() {
        if cirv.body_missing[m] && m < p.modules.len() && p.modules[m].has_ast && p.modules[m].ast.get_ref().b.released {
            ensure_bodies(p, m);
            hold_bodies(p, m);
            back = true;
        }
    }
    return back;
}

/// Run owed borrow checks (`Package.bc_pending`) and proofs (`Package.prove_owed`) in module order.
/// Polls `stop(sctx, ...)` so an incoming edit cancels the round while preserving body syntax arenas.
pub(package) fn borrowck_pending(
    p: &mut loader::Package,
    diags: &mut Vector<DiagRec>,
    ov_files: &Vector<str>,
    stop: fn(*mut void, bool) bool,
    sctx: *mut void,
) BcRound {
    let mut out = BcRound { canceled: false, changed: false, checked: false };
    let n = p.modules.len();
    let ovk = overlay_slots(p, ov_files);
    while p.prove_owed.len() < n {
        p.prove_owed.push(false);
    }
    while p.bc_pending.len() < n {
        p.bc_pending.push(false);
    }
    let ro = p.prove_resume.owner as usize;
    if ro != 0 && (ro > n || ovk[ro - 1] < 0 || p.bc_pending[ro - 1]) {
        p.prove_resume = loader::ProveResume::empty();
    }
    for m in 0..n {
        if p.prove_owed[m] && ovk[m] >= 0 && p.prove_resume.owner as usize != m + 1 {
            p.bc_pending.set(m, true);
        }
    }
    let mut any = p.recur.stale || p.prove_resume.owner != 0;
    for m in 0..n {
        any = any || p.bc_pending[m];
    }
    if !any {
        return out;
    }
    let err = analysis_errors(p, diags);
    let pkg = p as *mut loader::Package;
    let mut ow = bfx::Owner::new(pkg);
    let mut ctx = bfi::BorrowCtx::new();
    let proves = (p.cg & bman::CG_NO_PROVE) == 0 && prv::any_contracts(p);
    if p.prove_resume.owner != 0 && !resume_proofs(p, diags, &err, stop, sctx, &mut out) {
        return out;
    }
    let mut sz = recur::Summarizer::new(&p.recur.reported);
    ctx.recur = &mut sz;
    for m in 0..p.bc_pending.len().min(n) {
        if !p.bc_pending[m] {
            continue;
        }
        if out.checked && stop(sctx, true) {
            out.canceled = true;
            reach_off(p);
            return out;
        }
        if err[m] {
            let _ = drop_phase(diags, m, PH_BORROW);
            let _ = drop_phase(diags, m, PH_PROVE);
            p.bc_pending.set(m, false);
            p.prove_owed.set(m, false);
            p.recur.mods.set(m, recur::Sums::new());
            p.recur.stale = true;
            if ovk[m] < 0 && !kept(p, m) && !p.modules[m].ast.get_ref().b.released {
                p.modules[m].ast.get_mut().release_bodies();
                p.modules[m].ast.get_mut().compact_closed();
                p.modules[m].source.shrink_to_fit();
            }
            continue;
        }
        if !bc_ready(p, m, &err) {
            continue;
        }
        if !p.hydrate_closure_sources(m) {
            continue;
        }
        let proving = proves && ovk[m] >= 0;
        reach_for(p, m);
        let mut res = Option::<diag::Errors>::None;
        let mut proofs = Option::<diag::Errors>::None;
        let mut yielded = false;
        let mut tmp_hold = Vector::<usize>::new();
        for t in 0..n + 1 {
            if t != 0 {
                ow = bfx::Owner::new(pkg);
                ctx = bfi::BorrowCtx::new();
                ctx.recur = &mut sz;
            }
            let mut cirv = lsp_engine(p);
            cirv.all_typed = true;
            p.cir = &mut cirv;
            let _ = sz.take();
            let mut keep = irl::Keep::new();
            if proving {
                ctx.keep = &mut keep;
            }
            let r = bc_module(p, m, &mut ow, &mut ctx, stop, sctx);
            ctx.keep = null;
            p.cir = null;
            if r.is_none() {
                out.canceled = true;
                reach_off(p);
                release_tmp_hold(p, &tmp_hold, &ovk);
                return out;
            }
            let mut back = parse_back_demanded(p, &cirv);
            if !back && proving && r.is_some_and(|e: &diag::Errors| !e.has_errors()) {
                p.cir = &mut cirv;
                proofs = prove_module(p, m, &mut keep, &err, &mut ow, &mut ctx, stop, sctx, &mut back, &mut tmp_hold);
                p.cir = null;
                yielded = proofs.is_none();
                back = parse_back_demanded(p, &cirv) || back;
                if back {
                    p.prove_resume = loader::ProveResume::empty();
                }
            }
            if !back || yielded {
                res = r;
                break;
            }
            proofs = None;
            reach_for(p, m);
        }
        release_tmp_hold(p, &tmp_hold, &ovk);
        assert(res.is_some(), "a borrow check ends once no released body is demanded");
        let errs = res.unwrap();
        let had = drop_phase(diags, m, PH_BORROW);
        out.changed = out.changed || had || errs.has_errors() || errs.has_warnings();
        drain_errors(&errs, m as u32, PH_BORROW, diags);
        if !yielded {
            out.changed = drop_phase(diags, m, PH_PROVE) || out.changed;
        }
        if let Some(pe) = proofs {
            out.changed = out.changed || pe.has_errors() || pe.has_warnings();
            drain_errors(&pe, m as u32, PH_PROVE, diags);
        }
        p.bc_pending.set(m, false);
        p.prove_owed.set(m, proves && (!proving || yielded));
        p.recur.mods.set(m, sz.take());
        p.recur.stale = true;
        out.checked = true;
        if ovk[m] < 0 && !kept(p, m) && !p.modules[m].ast.get_ref().b.released {
            p.modules[m].ast.get_mut().release_bodies();
            p.modules[m].ast.get_mut().compact_closed();
            p.modules[m].source.shrink_to_fit();
        }
        if yielded {
            out.canceled = true;
            reach_off(p);
            return out;
        }
    }
    reach_off(p);
    if p.recur.stale {
        out.changed = recur_check(p, diags) || out.changed;
    }
    release_closed(p, &ovk);
    if out.checked {
        Global::trim();
    }
    return out;
}

fn release_tmp_hold(p: &mut loader::Package, tmp_hold: &Vector<usize>, ovk: &Vector<i64>) {
    if tmp_hold.len() == 0 {
        return;
    }
    publish_lsp_types(p, true);
    for k in 0..tmp_hold.len() {
        let q = tmp_hold[k];
        if q < ovk.len() && ovk[q] < 0 && !kept(p, q) && !(q < p.bc_pending.len() && p.bc_pending[q]) && !resume_reads(
            p,
            q,
        ) && p.modules[q].has_ast && !p.modules[q].ast.get_ref().b.released {
            p.modules[q].ast.get_mut().release_bodies();
            p.modules[q].ast.get_mut().compact_closed();
            p.modules[q].source.shrink_to_fit();
        }
    }
}

fn hydrate_prove_sources(p: &mut loader::Package, keep: &irl::Keep, mods: &Vector<bool>) bool {
    let n = p.modules.len();
    for q in 0..mods.len().min(n) {
        if mods[q] && !p.hydrate_closure_sources(q) {
            return false;
        }
    }
    for i in 0..keep.kept.len() {
        let q = keep.kept.at(i).module as usize;
        if q < n && !p.hydrate_closure_sources(q) {
            return false;
        }
    }
    return true;
}

fn prove_module(
    p: &mut loader::Package,
    m: usize,
    keep: &mut irl::Keep,
    err: &Vector<bool>,
    ow: &mut bfx::Owner,
    ctx: &mut bfi::BorrowCtx,
    stop: fn(*mut void, bool) bool,
    sctx: *mut void,
    back: &mut bool,
    tmp_hold: &mut Vector<usize>,
) Option<diag::Errors> {
    let n = p.modules.len();
    let mut mods = Vector::<bool>::with_capacity(n);
    for q in 0..n {
        mods.push(q == m || p.modules[q].prelude);
    }
    {
        let clo = unsafe &*p.module_closure(m as ModuleId);
        for j in 0..clo.len() {
            mods.set(clo[j] as usize, true);
        }
    }
    for q in 0..n {
        if mods[q] && p.modules[q].has_ast && p.modules[q].ast.get_ref().b.released && shell_owner(p, q) {
            ensure_bodies(p, q);
            hold_bodies(p, q);
            *back = true;
        }
    }
    if !prove_reach(p, keep, &mods, err, ow, ctx, stop, sctx, back, tmp_hold) {
        return None;
    }
    if *back {
        return Some(diag::Errors::new());
    }
    if !hydrate_prove_sources(p, keep, &mods) {
        return Some(diag::Errors::new());
    }
    let mut graph = Vector::<bool>::with_capacity(n);
    for q in 0..n {
        graph.push(
            q < p.recur.reported.len() && p.recur.reported[q] || p.modules[q].has_ast && p.modules[q].ast.get_ref().contracts.len() != 0,
        );
    }
    let comp = recur::kept_components(p, keep, &graph);
    let mut next: usize = 0;
    let mut errs = diag::Errors::new();
    if !prv::check_module(p, keep, &comp, m, &mods, &mut next, &mut errs, stop, sctx) {
        p.prove_resume = loader::ProveResume {
            owner: m as u32 + 1,
            keep: replace(keep, irl::Keep::new()),
            comp: comp,
            mods: mods,
            next: next,
            errs: errs,
        };
        return None;
    }
    let src = p.source_of(m);
    errs.finalize(src, &p.modules[m].file);
    return Some(errs);
}

fn shell_owner(p: &loader::Package, q: usize) bool {
    let a = p.modules.at(q).ast.get_ref();
    for c in 0..a.contracts.len() {
        let o = a.contracts.at(c).owner;
        if (o & NODE_BODY) == 0 && a.at_const(o).kind == NodeKind::NODE_FUNCTION && a.ext(o).function.body == NODE_NONE {
            return true;
        }
    }
    return false;
}

const fn resume_reads(p: &loader::Package, q: usize) bool {
    let r = &p.prove_resume;
    if r.owner == 0 {
        return false;
    }
    if r.owner as usize == q + 1 || q < r.mods.len() && r.mods[q] {
        return true;
    }
    for i in 0..r.keep.kept.len() {
        if r.keep.kept.at(i).module as usize == q {
            return true;
        }
    }
    return false;
}

fn resume_proofs(
    p: &mut loader::Package,
    diags: &mut Vector<DiagRec>,
    err: &Vector<bool>,
    stop: fn(*mut void, bool) bool,
    sctx: *mut void,
    out: &mut BcRound,
) bool {
    let mut r = replace(&mut p.prove_resume, loader::ProveResume::empty());
    let m = (r.owner - 1) as usize;
    if err[m] {
        p.prove_owed.set(m, false);
        return true;
    }
    if !hydrate_prove_sources(p, &r.keep, &r.mods) {
        p.bc_pending.set(m, true);
        return true;
    }
    let mut cirv = lsp_engine(p);
    cirv.all_typed = true;
    p.cir = &mut cirv;
    let done = prv::check_module(p, &r.keep, &r.comp, m, &r.mods, &mut r.next, &mut r.errs, stop, sctx);
    p.cir = null;
    out.checked = true;
    if parse_back_demanded(p, &cirv) {
        p.bc_pending.set(m, true);
        return true;
    }
    if !done {
        p.prove_resume = r;
        out.canceled = true;
        return false;
    }
    let src = p.source_of(m);
    r.errs.finalize(src, &p.modules[m].file);
    out.changed = drop_phase(diags, m, PH_PROVE) || r.errs.has_errors() || r.errs.has_warnings() || out.changed;
    drain_errors(&r.errs, m as u32, PH_PROVE, diags);
    p.prove_owed.set(m, false);
    return true;
}

fn prove_reach(
    p: &mut loader::Package,
    keep: &mut irl::Keep,
    mods: &Vector<bool>,
    err: &Vector<bool>,
    ow: &mut bfx::Owner,
    ctx: &mut bfi::BorrowCtx,
    stop: fn(*mut void, bool) bool,
    sctx: *mut void,
    back: &mut bool,
    tmp_hold: &mut Vector<usize>,
) bool {
    let n = p.modules.len();
    let nitems = p.idx().items.len();
    let mut queued = Vector::<bool>::new();
    queued.resize_default(nitems);
    let mut round = Vector::<u32>::new();
    for q in 0..n {
        if !p.modules[q].has_ast || !mods[q] {
            continue;
        }
        let a = p.modules[q].ast.get_ref();
        for c in 0..a.contracts.len() {
            let r = *a.contracts.at(c);
            if r.kind == CT_TYPE_INVARIANT && r.binder != NODE_NONE {
                prove_queue(p, keep, &mut queued, &mut round, q as ModuleId, r.binder);
            }
        }
        for k in 0..a.attrs.len() {
            let at = a.attrs.at(k);
            if at.kind == AttrKind::ATTR_COUNTER as u8 {
                let sp = at.str_span;
                let g = p.lookup_own(q as ModuleId, p.source_of(q).slice(sp.start as usize, sp.end as usize), false);
                prove_queue(p, keep, &mut queued, &mut round, q as ModuleId, g);
            }
        }
    }
    let saved = ctx.recur;
    ctx.recur = null;
    ctx.keep = keep;
    let mut bodies = Vector::<irl::Lowerer>::new();
    let mut pc_bytes = p.prove_cache.retained_bytes();
    let mut scanned: usize = 0;
    let mut done = true;
    let mut s_raw = Vector::<u8>::new();
    let mut s_body = core::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    for _ in 0..nitems + 1 {
        for i in scanned..keep.kept.len() {
            let b = keep.body_or_unpack(i, &mut s_raw, &mut s_body);
            for k in 0..b.blocks_len() {
                let t = &b.block(k as u32).term;
                if t.kind == core::TM_CALL && t.callee.module as usize < n {
                    prove_queue(p, keep, &mut queued, &mut round, t.callee.module, t.callee.node);
                }
            }
            for k in 0..b.consts_len() {
                let c = b.constant(k as u32);
                if c.kind == core::CK_ITEM && c.item.module as usize < n {
                    prove_queue(p, keep, &mut queued, &mut round, c.item.module, c.item.node);
                }
            }
        }
        scanned = keep.kept.len();
        if round.len() == 0 {
            break;
        }
        round.sort();
        let mut i: usize = 0;
        while i < round.len() {
            let q = p.idx().items.at(round[i] as usize).module as usize;
            let mut j = i;
            while j < round.len() && p.idx().items.at(round[j] as usize).module as usize == q {
                j += 1;
            }
            if err[q] || p.modules[q].ast.get_ref().types.len() == 0 {
                i = j;
                continue;
            }
            let mut low = Vector::<NodeId>::new();
            for x in i..j {
                let node = p.idx().items.at(round[x] as usize).node;
                if !prove_cached(p, keep, q as ModuleId, node) {
                    low.push(node);
                }
            }
            i = j;
            if low.len() == 0 {
                continue;
            }
            if p.modules[q].ast.get_ref().b.released {
                ensure_bodies(p, q);
                tmp_hold.push(q);
                *back = true;
            }
            if !p.hydrate_closure_sources(q) {
                continue;
            }
            reach_for(p, q);
            let pkg = p as *mut loader::Package;
            let mm = &mut p.modules[q];
            let src = mm.source.as_str().ptr() as *const char;
            let len = mm.source.len();
            let mut t = tc::TypeChecker::new(mm.ast.get_mut(), unsafe str::from_raw(src as *const u8, len), pkg);
            for x in 0..low.len() {
                if stop(sctx, false) {
                    done = false;
                    break;
                }
                let k0 = keep.kept.len();
                t.bc_item(low[x], ow, ctx, &mut bodies);
                if pc_bytes < PROVE_CACHE_MAX {
                    for s2 in k0..keep.kept.len() {
                        let kb = keep.kept.at(s2);
                        pc_bytes += kb.retained_bytes();
                        unsafe (*pkg).prove_cache.insert(irl::KeptBody::clone_from(kb, keep.spill_ptr(), &mut s_raw));
                        if pc_bytes >= PROVE_CACHE_MAX {
                            break;
                        }
                    }
                }
            }
            if !done {
                break;
            }
        }
        round.truncate(0);
        if !done {
            break;
        }
    }
    reach_off(p);
    ctx.keep = null;
    ctx.recur = saved;
    return done;
}

const PROVE_CACHE_MAX: usize = 4 * 1024 * 1024;

pub(package) fn clear_prove_cache(p: &mut loader::Package) {
    if p.prove_cache.kept.len() != 0 {
        p.prove_cache = irl::Keep::new();
    }
}

fn prove_cached(p: &loader::Package, keep: &mut irl::Keep, q: ModuleId, node: NodeId) bool {
    let c = &p.prove_cache;
    let mut work = Vector::<u64>::new();
    switch c.ix.get(&skey_mix(0, q as u64 << 32 | node as u64)) {
        Some(v) => work.push(*v),
        None => {
            return false;
        },
    }
    let mut c_raw = Vector::<u8>::new();
    for _ in 0..c.kept.len() + 1 {
        if work.len() == 0 {
            break;
        }
        let kb = c.kept.at(work.pop().unwrap() as usize);
        keep.insert(irl::KeptBody::clone_from(kb, c.spill_ptr(), &mut c_raw));
        for k in 0..kb.closures.len() {
            if let Some(v) = c.ix.get(&skey_mix(0, q as u64 << 32 | kb.closures[k] as u64)) {
                work.push(*v);
            }
        }
    }
    return true;
}

fn prove_cache_drop(p: &mut loader::Package, gone: &Vector<bool>) {
    let mut old = replace(&mut p.prove_cache, irl::Keep::new());
    for i in 0..old.kept.len() {
        let q = old.kept.at(i).module as usize;
        if q >= gone.len() || !gone[q] {
            p.prove_cache.insert(replace(old.kept.index_mut(i), irl::KeptBody::empty(0, NODE_NONE)));
        }
    }
}

fn prove_queue(
    p: &loader::Package,
    keep: &irl::Keep,
    queued: &mut Vector<bool>,
    round: &mut Vector<u32>,
    m: ModuleId,
    node: NodeId,
) {
    if node == NODE_NONE || (node & NODE_BODY) != 0 || keep.ix.contains_key(&skey_mix(0, m as u64 << 32 | node as u64)) {
        return;
    }
    let it = p.item_of(m, node);
    if it == loader::ITEM_NONE || queued[it as usize] || !emit::bc_body_item(p, p.idx().items.at(it as usize)) {
        return;
    }
    queued.set(it as usize, true);
    round.push(it);
}

fn reach_reads(p: &loader::Package, m: usize) bool {
    let a = p.modules.at(m).ast.get_ref();
    for k in 0..a.attrs.len() {
        if a.attrs.at(k).kind == AttrKind::ATTR_TAIL_RECURSE as u8 || a.attrs.at(k).kind == AttrKind::ATTR_TAIL_CALL as u8 {
            return p.find("std::parallel::runtime") >= 0;
        }
    }
    return false;
}

fn reach_for(p: &mut loader::Package, m: usize) {
    if !reach_reads(p, m) {
        reach_off(p);
        return;
    }
    assert(!p.reach_stale, "every analysis round settles the reachability a borrow check reads");
    p.co_state = 1;
    p.cancel_state = 1;
}

fn any_reach_reader(p: &mut loader::Package, root_file: str, lint_dir: str) bool {
    if p.find("std::parallel::runtime") < 0 {
        return false;
    }
    for m in 0..p.modules.len() {
        if p.modules[m].has_ast && reach_reads(p, m) && lsp_lint_wanted(p, m, root_file, lint_dir) {
            return true;
        }
    }
    return false;
}

fn reach_settle(p: &mut loader::Package, root_file: str, lint_dir: str, st: &mut RecompileStats) {
    let n = p.modules.len();
    let mut readers = Vector::<usize>::new();
    for m in 0..n {
        if p.modules[m].has_ast && reach_reads(p, m) && lsp_lint_wanted(p, m, root_file, lint_dir) {
            readers.push(m);
        }
    }
    if readers.len() == 0 {
        return;
    }
    if !p.reach_scanned || p.reach_scans.len() < n {
        let mut all = Vector::<bool>::new();
        let mut temp = Vector::<bool>::new();
        all.resize_default(n);
        temp.resize_default(n);
        for m in 0..n {
            if p.modules[m].has_ast {
                if p.modules[m].ast.get_ref().b.released {
                    ensure_bodies(p, m);
                    temp.set(m, true);
                }
                all.set(m, true);
            }
        }
        rescan_reach(p, &all);
        p.reach_scanned = true;
        for m in 0..n {
            if temp[m] && !kept(p, m) && !(m < p.bc_pending.len() && p.bc_pending[m]) && !p.modules[m].ast.get_ref().b.released {
                p.modules[m].ast.get_mut().release_bodies();
                p.modules[m].ast.get_mut().compact_closed();
                p.modules[m].source.shrink_to_fit();
            }
        }
    }
    if !p.reach_stale {
        return;
    }
    let scans = replace(&mut p.reach_scans, Vector::<loader::ReachScan>::new());
    p.reach_solve(&scans);
    p.reach_scans = scans;
    p.reach_stale = false;
    let key = tuc::reach_fold(0, p);
    reach_off(p);
    if key == p.reach_key {
        return;
    }
    p.reach_key = key;
    while p.bc_pending.len() < n {
        p.bc_pending.push(false);
    }
    let mut gone = Vector::<bool>::new();
    gone.resize_default(n);
    for i in 0..readers.len() {
        let m = readers[i];
        gone.set(m, true);
        if p.bc_pending[m] {
            continue;
        }
        if p.modules[m].ast.get_ref().b.released {
            ensure_bodies(p, m);
            st.bodies_back += 1;
        }
        p.bc_pending.set(m, true);
    }
    prove_cache_drop(p, &gone);
}

const fn reach_off(p: &mut loader::Package) {
    p.co_state = 0;
    p.cancel_state = 0;
}

fn rescan_reach(p: &mut loader::Package, set: &Vector<bool>) {
    let n = p.modules.len();
    while p.reach_scans.len() < n {
        p.reach_scans.push(loader::ReachScan::new());
    }
    let cx = p.reach_ctx();
    if !cx.rt {
        return;
    }
    for m in 0..n {
        if loader::poll_stop() {
            return;
        }
        if set[m] {
            let sc = p.co_scan(m, &cx);
            p.reach_scans.set(m, sc);
            p.reach_stale = true;
        }
    }
}

fn recur_check(p: &mut loader::Package, diags: &mut Vector<DiagRec>) bool {
    let n = p.modules.len();
    let mut on = Vector::<bool>::with_capacity(n);
    for m in 0..n {
        on.push(p.recur.reported[m] && !(m < p.bc_pending.len() && p.bc_pending[m]));
    }
    let reps = recur::check(p, &p.recur.mods, &on);
    p.recur.stale = false;
    let before = diags.len();
    diags.retain(|d: &DiagRec| d.phase != PH_RECUR);
    let had = diags.len() != before;
    for i in 0..reps.len() {
        drain_errors(&reps.at(i).errs, reps.at(i).module, PH_RECUR, diags);
    }
    return had || reps.len() != 0;
}

pub(package) fn borrowck_runnable(p: &mut loader::Package, diags: &Vector<DiagRec>, ov_files: &Vector<str>) bool {
    if p.recur.stale {
        return true;
    }
    let n = p.modules.len();
    let mut any_pending = false;
    let np = p.bc_pending.len().min(n);
    for m in 0..np {
        if p.bc_pending[m] {
            any_pending = true;
            break;
        }
    }
    let mut any_owed = false;
    let no = ov_files.len();
    if !any_pending && no != 0 {
        let npo = p.prove_owed.len().min(n);
        for m in 0..npo {
            if p.prove_owed[m] {
                let mf = p.modules.at(m).file.as_str();
                for k in 0..no {
                    if dutil::same_file(ov_files[k], mf) {
                        any_owed = true;
                        break;
                    }
                }
                if any_owed {
                    break;
                }
            }
        }
    }
    if !any_pending && !any_owed {
        return false;
    }
    let err = analysis_errors(p, diags);
    for m in 0..n {
        let pending = m < p.bc_pending.len() && p.bc_pending[m];
        let mut owed = false;
        if !pending && no != 0 && m < p.prove_owed.len() && p.prove_owed[m] {
            let mf = p.modules.at(m).file.as_str();
            for k in 0..no {
                if dutil::same_file(ov_files[k], mf) {
                    owed = true;
                    break;
                }
            }
        }
        if (pending || owed) && (err[m] || bc_ready(p, m, &err)) {
            return true;
        }
    }
    return false;
}

/// Saved module AST and source snapshot stashed before speculative completion probing and restored afterward.
pub(package) struct ProbeSave {
    pub(package) ok: bool,
    pub(package) ast: Ast,
    pub(package) source: String,
    pub(package) orig_src_len: u32,
    pub(package) src_id: u64,
    pub(package) mtime: i64,
    pub(package) rel_restore: Vector<u32>,
}

/// Temporarily replace module `mi` with synthesized probe source `synth` for completion analysis.
/// Caller must always pair with `probe_end` to restore the original AST, source, and release state.
pub(package) fn probe_begin(p: &mut loader::Package, target: i32, mi: usize, synth: str) ProbeSave {
    let mut sv = ProbeSave {
        ok: false,
        ast: Ast::new(0),
        source: String::new(),
        orig_src_len: 0xFFFFFFFF,
        src_id: 0,
        mtime: 0,
        rel_restore: Vector::<u32>::new(),
    };
    if mi >= p.modules.len() || !p.modules[mi].has_ast || p.modules[mi].prelude {
        return sv;
    }
    if p.modules[mi].ast.get_ref().nodes.len() > 1 && p.modules[mi].ast.get_ref().types.len() == 0 {
        return sv;
    }
    if !p.hydrate_source(mi) {
        return sv;
    }
    let file = p.modules[mi].file.clone();
    let mut ns = String::from_str(synth);
    let mut lx = lex::Lexer::new(&mut ns, &file);
    lx.scan_tokens();
    if lx.has_errors() {
        return sv;
    }
    let mut ps = par::Parser::new(lx.take_tokens(), &ns, &file);
    ps.build_ast();
    if ps.has_errors() {
        return sv;
    }
    let na = ps.take_ast();
    let mut osur = String::new();
    let mut nsur = String::new();
    import_surface(p.modules[mi].ast.get_ref(), &p.modules[mi].source, &mut osur);
    import_surface(&na, &ns, &mut nsur);
    if osur.as_str() != nsur.as_str() {
        return sv;
    }
    for k in 0..p.src_released.len().min(p.modules.len()) {
        if p.src_released[k] {
            sv.rel_restore.push(k as u32);
        }
    }
    if !p.hydrate_closure_sources(mi) {
        for k in 0..sv.rel_restore.len() {
            p.release_source(sv.rel_restore[k] as usize);
        }
        sv.rel_restore.clear();
        return sv;
    }
    let old_sh = p.modules[mi].ast.get_ref().shape_hash;
    let old_sn = p.modules[mi].ast.get_ref().shape_nodes;
    let old_sc = p.modules[mi].ast.get_ref().shape_children;
    sv.ast = replace(p.modules[mi].ast.get_mut(), na);
    p.refresh_gen_syntax();
    sv.source = replace(&mut p.modules[mi].source, ns);
    sv.orig_src_len = p.modules[mi].orig_src_len;
    p.modules[mi].orig_src_len = 0xFFFFFFFF;
    sv.src_id = p.modules[mi].src_id;
    sv.mtime = p.modules[mi].mtime;
    p.modules[mi].ast.get_mut().module = mi as ModuleId;
    p.modules[mi].ast.get_mut().gt.p = sv.ast.gt.p;
    p.platform_filter_module(mi, target);
    stamp_shape(p.modules[mi].ast.get_mut());
    let new_a = p.modules[mi].ast.get_ref();
    let bad_shape = old_sn == 0 || old_sh != new_a.shape_hash || old_sn != new_a.shape_nodes || old_sc != new_a.shape_children;
    let mut scratch = Vector::<DiagRec>::new();
    if bad_shape || !lsp_resolve_module(p, mi, false, &mut scratch) {
        let _ = replace(p.modules[mi].ast.get_mut(), replace(&mut sv.ast, Ast::new(0)));
        p.modules[mi].source = replace(&mut sv.source, String::new());
        p.modules[mi].orig_src_len = sv.orig_src_len;
        p.refresh_gen_syntax();
        for k in 0..sv.rel_restore.len() {
            p.release_source(sv.rel_restore[k] as usize);
        }
        sv.rel_restore.clear();
        return sv;
    }
    p.reset_module_states(mi);
    let mut cirv = lsp_engine(p);
    p.cir = &mut cirv;
    let _ = lsp_typecheck_module(p, mi, false, &mut scratch);
    p.cir = null;
    sv.ok = true;
    return sv;
}

pub(package) fn probe_end(p: &mut loader::Package, mi: usize, mut sv: ProbeSave) {
    if sv.ok {
        let _ = replace(p.modules[mi].ast.get_mut(), replace(&mut sv.ast, Ast::new(0)));
        p.modules[mi].source = replace(&mut sv.source, String::new());
        p.modules[mi].orig_src_len = sv.orig_src_len;
        p.modules[mi].src_id = sv.src_id;
        p.modules[mi].mtime = sv.mtime;
        p.set_module_states(mi, loader::IS_CHECKED);
    }
    for k in 0..sv.rel_restore.len() {
        p.release_source(sv.rel_restore[k] as usize);
    }
}

fn analysis_errors(p: &loader::Package, diags: &Vector<DiagRec>) Vector<bool> {
    let n = p.modules.len();
    let mut err = Vector::<bool>::new();
    err.resize_default(n);
    for k in 0..diags.len() {
        let d = diags.at(k);
        if d.severity == 1 && d.phase == PH_ANALYSIS && d.module as usize < n {
            err.set(d.module as usize, true);
        }
    }
    return err;
}

const fn target_arch(target: i32) i32 {
    let d = tgt::os(target).isa_default;
    if d >= 0 {
        return d;
    }
    return unsafe shim::sc_host_arch();
}

fn stats_line(p: &loader::Package, what: str, t0: i64, st: &RecompileStats) {
    if stdlib::getenv("SC_LSP_STATS") == null {
        return;
    }
    let mut released: usize = 0;
    let mut held: usize = 0;
    for i in 0..p.modules.len() {
        if p.modules[i].has_ast && p.modules[i].ast.get_ref().b.released {
            released += 1;
        }
        if i < p.body_hold.len() && p.body_hold[i] {
            held += 1;
        }
    }
    eprintln(
        "lsp {}: {} modules, {} released, {} held, {} KiB retained, {} ms, {} parsed back, {} extra passes",
        what,
        p.modules.len(),
        released,
        held,
        p.retained_bytes() / 1024,
        dutil::ticks_ms() - t0,
        st.bodies_back,
        st.passes,
    );
}
