// CLI formatting, simplification, and lint batch drivers.
import cli::opts as *;
import stdio;
import ast::ast as *;
import std::platform::fs;
import std::platform::path;
import std::platform::process;
import std::parallel::atomics as atm;
import std::parallel::runtime as prt;
import std::parallel::sync as psync;
import module::loader as loader;
import typechecker::typechecker as tc;
import ir::interp as iri;
import utils::errors as diag;
import driver::util as *;
import driver::extc as *;
import driver::test as *;
import driver::emit as *;
import build_system::manifest as bman;
import build_system::build as bsys;
import build_system::objcache as ocache;
import ir::cpu_features as cf;
import typechecker::render as rnd;

fn read_stdin() String {
    let mut s = String::new();
    let cap: usize = 65536;
    let mut buf = Vector::<u8>::new();
    buf.resize_default(cap);
    let sin = stdio::stdin();
    loop {
        let n = unsafe stdio::fread(buf.as_mut_ptr(), 1, cap, sin);
        if n > 0 {
            s.push_bytes(buf[0..n]);
        }
        if n < cap {
            break;
        }
    }
    return s;
}

// Lint `paths` (or whole project when `whole` is set), resolving `build.toml` excludes and nested
// packages, then running doc, unsafe-pointer, and semantic lint passes under `jobs` workers.
pub(package) fn lint_project(
    paths: &Vector<String>,
    whole: bool,
    co: &CommonOpts,
    bo: &BuildOpts,
    cpu_set: cf::CpuFeatureSet,
    std_dir: str,
    fix: bool,
    sc: bool,
    jobs: u32,
) i32 {
    let mut lf = cpu_set;
    let mut lerr = String::new();
    let lm = if has_manifest(".") {
        let mo = bman::load("build.toml", false);
        if mo.is_none() {
            return 1;
        }
        mo
    } else {
        Option::<bman::Manifest>::None
    };
    if !lm.is_none() {
        let mut man = lm.unwrap();
        man.arch = co.arch;
        man.target = co.target;
        if co.target_cpu.len() != 0 {
            man.target_cpu = co.target_cpu.clone();
        }
        if !bsys::check_features(&man, &co.target_features) {
            return 1;
        }
        lf = bsys::features_for(&man, bo.profile, &co.target_features);
    } else if !cf::apply(&co.target_features, co.target, co.arch, true, &mut lf, &mut lerr) {
        eprintln("error: {}", lerr.as_str());
        return 1;
    }
    loader::set_load_target(co.arch, cf::close(lf));
    let mut rc = 0;
    let mut nested = Vector::<String>::new();
    if lint_alt().len() != 0 {
        let mut files = Vector::<String>::new();
        for k in 0..paths.len() {
            let pa = paths.at(k).as_str();
            if is_dir(pa) && pa != "." && has_manifest(pa) {
                nested.push(String::from_str(pa));
            } else if is_dir(pa) {
                if spc_collect_in(pa, "lint", &mut files, &mut nested) != 0 {
                    rc = 1;
                }
            } else {
                files.push(String::from_str(pa));
            }
        }
        let mut lpub = false;
        let mut tool_files = Vector::<String>::new();
        let mo = if has_manifest(".") {
            bman::load("build.toml", false)
        } else {
            Option::<bman::Manifest>::None
        };
        if whole && !mo.is_none() {
            let man = mo.unwrap();
            lpub = man.lib_name.len() == 0;
            tool_files = man.tools.clone();
            for k in 0..man.hooks.len() {
                tool_files.push(man.hooks[k].clone());
            }
            let ex = &man.lint_exclude;
            files.retain(|f: &String| !under_any(f.as_str(), ex));
            nested.retain(|d: &String| !under_any(d.as_str(), ex));
        }
        let mut alone_dirs = Vector::<String>::new();
        let mut alone_ix = Map::<String, usize>::new();
        let resolved = loader::imports_resolve_batch(&files, ".", lint_alt(), std_dir, jobs);
        for k in 0..files.len() {
            if !resolved[k] {
                let d = String::from_str(loader::dirname_of(files.at(k).as_str()));
                if !alone_ix.contains_key(&d) {
                    let idx = alone_dirs.len();
                    alone_ix.insert(d.clone(), idx);
                    alone_dirs.push(d);
                }
            }
        }
        let mut rooted = Vector::<String>::new();
        let mut tools = Vector::<String>::new();
        let mut alone = Vector::<Vector<String>>::new();
        alone.resize_default(alone_dirs.len());
        for k in 0..files.len() {
            let f = files.at(k).as_str();
            let mut tool = false;
            for t in 0..tool_files.len() {
                tool = tool || same_file(f, &tool_files[t]);
            }
            if tool {
                tools.push(String::from_str(f));
                continue;
            }
            let dk = String::from_str(loader::dirname_of(f));
            if let Some(g) = alone_ix.get(&dk) {
                alone.index_mut(*g).push(String::from_str(f));
            } else {
                rooted.push(String::from_str(f));
            }
        }
        if rooted.len() != 0 && lint_batch(
            &rooted,
            ".",
            lint_alt(),
            std_dir,
            co.ce_steps,
            co.ce_mem,
            co.target,
            fix,
            sc,
            lpub,
            jobs,
        ) != 0 {
            rc = 1;
        }
        if tools.len() != 0 && lint_batch(
            &tools,
            ".",
            lint_alt(),
            std_dir,
            co.ce_steps,
            co.ce_mem,
            co.target,
            fix,
            sc,
            false,
            jobs,
        ) != 0 {
            rc = 1;
        }
        for g in 0..alone_dirs.len() {
            if lint_batch(
                alone.at(g),
                alone_dirs.at(g).as_str(),
                "",
                std_dir,
                co.ce_steps,
                co.ce_mem,
                co.target,
                fix,
                sc,
                lpub,
                jobs,
            ) != 0 {
                rc = 1;
            }
        }
    } else {
        for k in 0..paths.len() {
            let pa = paths.at(k).as_str();
            if is_dir(pa) && pa != "." && has_manifest(pa) {
                nested.push(String::from_str(pa));
            } else if is_dir(pa) {
                let mut files = Vector::<String>::new();
                if spc_collect_in(pa, "lint", &mut files, &mut nested) != 0 {
                    rc = 1;
                }
                if lint_batch(&files, pa, "", std_dir, co.ce_steps, co.ce_mem, co.target, fix, sc, false, jobs) != 0 {
                    rc = 1;
                }
            } else if lint_one(pa, "", std_dir, co.ce_steps, co.ce_mem, co.target, fix, sc, jobs) != 0 {
                rc = 1;
            }
        }
    }
    let home = canon_cwd();
    for k in 0..nested.len() {
        let nd = nested.at(k).clone();
        if process::set_current_dir(&nd).is_err() {
            eprintln("lint: cannot enter '{}'", nd.as_str());
            rc = 1;
            continue;
        }
        let np = project_paths();
        if lint_project(&np, true, co, bo, cpu_set, std_dir, fix, sc, jobs) != 0 {
            eprintln("lint: the findings above are in the project '{}'", nd.as_str());
            rc = 1;
        }
        assert(process::set_current_dir(&home).is_ok(), "lint: cannot return to the working directory");
    }
    return rc;
}

// Per-file formatting outcome written by worker threads into their own disjoint result slot.
struct FmtFileResult {
    pub(package) rc: i32, // 0 clean, 1 needs formatting (`--check`), 2 error
    pub(package) print_path: bool,
    pub(package) read_err: bool,
    pub(package) needs_write: bool,
    pub(package) out: String,
    pub(package) errs: diag::Errors,
}

// Shared work-stealing batch for parallel `super-c fmt`; workers claim indices atomically via `next`.
struct FmtWork {
    pub(package) files: *const String,
    pub(package) results: *mut FmtFileResult,
    pub(package) next: *const atm::Atomic<usize>, // monotonic cursor over `0..n`
    pub(package) n: usize,
    pub(package) write: bool,
    pub(package) check: bool,
}

unsafe extend FmtWork as Send {}

// Workers claim disjoint indices via `next` and write only to `results[idx]`; caller keeps
// `files`, `results`, and `next` alive until `wg.wait_masked()` returns.
fn fmt_worker(w: FmtWork) {
    let next = unsafe &*w.next;
    loop {
        let idx = next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if idx >= w.n {
            break;
        }
        let path = unsafe (*(w.files + idx)).as_str();
        let res = unsafe &mut *(w.results + idx);
        let r = loader::read_file(path);
        if r.is_none() {
            res.read_err = true;
            res.rc = 1;
            continue;
        }
        let mut src = r.unwrap();
        let mut out = String::new();
        if !format_quiet(&mut src, path, 120, &mut out, &mut res.errs) {
            res.errs.finalize(&src, path);
            res.rc = 1;
            continue;
        }
        let same = out.len() == src.len() && out.as_str() == src.as_str();
        if w.check {
            if !same {
                res.print_path = true;
                res.rc = 1;
            }
        } else if w.write && !same {
            res.needs_write = true;
            res.out = out;
        }
    }
}

fn fmt_files(files: &Vector<String>, write: bool, check: bool, jobs: u32) i32 {
    let n = files.len();
    if n == 0 {
        return 0;
    }
    if jobs <= 1 || n == 1 {
        let mut rc = 0;
        for i in 0..n {
            if fmt_one(files.at(i).as_str(), false, write, check) != 0 {
                rc = 1;
            }
        }
        return rc;
    }
    let mut results = Vector::<FmtFileResult>::with_capacity(n);
    for _ in 0..n {
        results.push(
            FmtFileResult {
                rc: 0,
                print_path: false,
                read_err: false,
                needs_write: false,
                out: String::new(),
                errs: diag::Errors::new(),
            },
        );
    }
    let nw = if jobs as usize < n {
        jobs as usize
    } else {
        n
    };
    prt::set_stack_size(8usize << 20);
    prt::set_worker_count(nw - 1);
    let next = atm::Atomic::<usize>::new(0);
    let work = FmtWork {
        files: files.as_ptr(),
        results: results.as_mut_ptr(),
        next: &next,
        n: n,
        write: write,
        check: check,
    };
    let wg = psync::WaitGroup::new();
    for _ in 1..nw {
        wg.add(1);
        let wgc = wg.clone();
        launch || {
            fmt_worker(work);
            wgc.done();
        };
    }
    fmt_worker(work);
    wg.wait_masked();
    let mut rc = 0;
    for i in 0..n {
        let p = files.at(i).as_str();
        let r = results.index_mut(i);
        if r.read_err {
            eprintln("fmt: cannot read '{}'", p);
            rc = 1;
            continue;
        }
        if r.errs.has_errors() {
            r.errs.log();
            rc = 1;
            continue;
        }
        if r.print_path {
            print("{}\n", p);
            rc = 1;
        } else if r.needs_write && !write_source(p, &r.out) {
            eprintln("fmt: cannot write '{}'", p);
            rc = 1;
        }
        if r.rc != 0 {
            rc = 1;
        }
    }
    prt::shutdown();
    return rc;
}

const fn lint_fix_cmp(a: &diag::LintFix, b: &diag::LintFix) i32 {
    if a.start < b.start {
        return -1;
    }
    if a.start > b.start {
        return 1;
    }
    return 0;
}

fn apply_lint_fixes(src: str, fixes: &mut Vector<diag::LintFix>, texts: &Vector<String>) String {
    fixes.sort_by(lint_fix_cmp);
    let mut out = String::new();
    out.reserve(src.len() + fixes.len());
    let mut pos: usize = 0;
    for i in 0..fixes.len() {
        let f = fixes[i];
        if f.start as usize < pos {
            continue;
        }
        out.push_str(src.slice(pos, f.start as usize));
        if f.kind == 1 {
            out.push_byte(b'_');
            pos = f.start as usize;
        } else if f.kind == 2 {
            out.push_str("const ");
            pos = f.start as usize;
        } else if f.kind == 4 {
            if f.text as usize < texts.len() {
                out.push_str(texts.at(f.text as usize).as_str());
            }
            pos = f.end as usize;
        } else {
            pos = f.end as usize;
        }
    }
    out.push_str(src.slice(pos, src.len()));
    return out;
}

fn lint_test_dir() String {
    if has_manifest(".") {
        let mo = bman::load("build.toml", false);
        if !mo.is_none() {
            return mo.unwrap().test_dir.clone();
        }
    }
    return String::from_str("tests");
}

const fn in_dir(f: str, d: str) bool {
    let fp = pick(f.starts_with("./"), f.slice(2, f.len()), f);
    let dp = pick(d.starts_with("./"), d.slice(2, d.len()), d);
    return dp.len() != 0 && fp.len() > dp.len() && fp.starts_with(dp) && fp.byte_at(dp.len()) == b'/';
}

pub(package) fn lint_alt() str<'static> {
    if is_dir("src") {
        return "src";
    }
    return "";
}

fn lint_settings(p: &mut loader::Package) {
    p.lint_proofs = unsafe LINT_PROOFS;
    p.lint_docs = unsafe LINT_DOCS;
    let lntc = unsafe LINT_NTC;
    if lntc != null {
        let v = unsafe &*lntc;
        for k in 0..v.len() {
            p.no_trusted_code.push(v.at(k).clone());
        }
    }
    let lfcap = unsafe LINT_FCAP;
    if lfcap != null {
        let v = unsafe &*lfcap;
        for k in 0..v.len() {
            p.forbid_capabilities.push(v.at(k).clone());
        }
    }
    let manf = stdio::fopen("build.toml", "rb");
    if manf != null {
        unsafe stdio::fclose(manf);
        let mo = bman::load("build.toml", false);
        if !mo.is_none() {
            let man = mo.unwrap();
            p.profiles = bsys::profile_names(&man);
            p.std_internals = man.std_internals;
            p.prove_steps = man.prove_steps;
            for k in 0..man.no_trusted_code.len() {
                p.no_trusted_code.push(man.no_trusted_code.at(k).clone());
            }
            for k in 0..man.forbid_capabilities.len() {
                p.forbid_capabilities.push(man.forbid_capabilities.at(k).clone());
            }
            return;
        }
    }
    let bi = bman::builtins_only();
    p.profiles = bsys::profile_names(&bi);
}

fn lint_pass(
    p: &mut loader::Package,
    target: i32,
    lint_mod: usize,
    ce_steps: u32,
    ce_mem: u64,
    fix: bool,
    apply: bool,
    sc: bool,
    jobs: u32,
) i32 {
    let mut cirv = iri::interp_master(p as *mut loader::Package, ce_steps, ce_mem);
    return lint_pass_with_cir(p, &mut cirv, target, lint_mod, fix, apply, sc, jobs);
}

fn lint_pass_with_cir(
    p: &mut loader::Package,
    cirv: &mut iri::Interp,
    target: i32,
    lint_mod: usize,
    fix: bool,
    apply: bool,
    sc: bool,
    jobs: u32,
) i32 {
    p.jobs = jobs;
    if p.jobs == 1 {
        prt::shutdown();
    }
    lint_settings(p);
    p.cir = cirv;
    let mut rc = 0;
    let mut verified_clean = false;
    let mut fixes = Vector::<diag::LintFix>::new();
    let mut ftexts = Vector::<String>::new();
    if !fix {
        rc = lint_package(p, target, lint_mod, null, null, sc);
    } else {
        let lrc = lint_package(p, target, lint_mod, &mut fixes, &mut ftexts, sc);
        if lrc == 1 {
            rc = 1;
        } else if lrc == 0 {
            verified_clean = true;
        }
    }
    let mut written = false;
    let mut werr = false;
    for m in 0..p.modules.len() {
        if rc != 0 || !apply {
            break;
        }
        let orig = p.modules[m].orig_source();
        let mut mf = Vector::<diag::LintFix>::new();
        for k in 0..fixes.len() {
            if fixes[k].module as usize == m && fixes[k].start as usize <= orig.len() && fixes[k].end as usize <= orig.len() {
                mf.push(fixes[k]);
            }
        }
        if mf.len() == 0 {
            continue;
        }
        let out = apply_lint_fixes(orig, &mut mf, &ftexts);
        if write_source(&p.modules[m].file, &out) {
            fmt_one(&p.modules[m].file, false, true, false);
            written = true;
        } else {
            eprintln("lint: cannot write '{}'", p.modules[m].file.as_str());
            werr = true;
        }
    }
    p.cir = null;
    if werr {
        return 1;
    }
    if written {
        return 2;
    }
    if verified_clean && !unsafe LINT_PROOFS {
        return 3;
    }
    return rc;
}

fn lint_can_use_prelude(files: &Vector<String>, std_dir: str) bool {
    if std_dir.len() == 0 || files.len() == 0 {
        return false;
    }
    let std_root = loader::dirname_of(std_dir);
    let std_real = loader::real_path_of(std_root);
    if std_real.len() == 0 {
        return false;
    }
    for k in 0..files.len() {
        if loader::std_tree_file(files.at(k).as_str(), std_root, &std_real).len() != 0 {
            return false;
        }
    }
    return true;
}

fn lint_one(path: str, root: str, std_dir: str, ce_steps: u32, ce_mem: u64, target: i32, fix: bool, sc: bool, jobs: u32) i32 {
    if unsafe FMT_SIMPLIFY {
        let mut one = Vector::<String>::new();
        one.push(String::from_str(path));
        return simplify_batch(
            &one,
            pick(root.len() != 0, root, loader::dirname_of(path)),
            "",
            std_dir,
            ce_steps,
            ce_mem,
            target,
            false,
            jobs,
        );
    }
    if fix && unsafe LINT_PROOFS {
        let mut one = Vector::<String>::new();
        one.push(String::from_str(path));
        if proof_fix(
            &one,
            pick(root.len() != 0, root, loader::dirname_of(path)),
            "",
            std_dir,
            ce_steps,
            ce_mem,
            target,
            false,
            jobs,
        ) != 0 {
            return 1;
        }
    }
    let mut one_f = Vector::<String>::new();
    one_f.push(String::from_str(path));
    let use_pre = lint_can_use_prelude(&one_f, std_dir);
    let mut pass = 0;
    loop {
        let mut p = loader::Package::new();
        let mut cirv = iri::interp_master((&mut p) as *mut loader::Package, ce_steps, ce_mem);
        let mut lint_mod: usize = 0;
        let mut has_cir = false;
        if use_pre {
            let eff_root = pick(root.len() != 0, root, loader::dirname_of(path));
            let eff_alt = pick(root.len() != 0, lint_alt(), "");
            p = loader::package_new(eff_root, eff_alt, std_dir);
            lint_settings(&mut p);
            loader::set_load_jobs(jobs);
            let cdir = ocache::prelude_dir();
            if prelude_stage(&mut p, &mut cirv, std_dir, "", target, jobs, &cdir) {
                p.root = -1;
                p.root_module = p.modules.len() as u32;
                let mids = p.load_modules_batch(&one_f, eff_root, eff_alt, target);
                p.load_backend(std_dir, target, false);
                p.init_full_std();
                if mids.len() != 0 && mids[0] >= 0 {
                    lint_mod = mids[0] as usize;
                    p.root = mids[0];
                }
                has_cir = true;
            }
            loader::set_load_jobs(1);
        } else {
            // Std/ffi files must retain prelude identity and builtin seeding via `package_from_source`.
            loader::set_load_jobs(jobs);
            p = loader::package_from_source("", std_dir, target);
            lint_mod = p.modules.len();
            let mut found = false;
            for m in 0..p.modules.len() {
                if p.modules[m].has_ast && same_file(path, &p.modules[m].file) {
                    lint_mod = m;
                    found = true;
                    break;
                }
            }
            if !found {
                let sr = loader::real_path_of(&p.std_root);
                let mf = loader::std_tree_file(path, &p.std_root, &sr);
                if mf.len() != 0 {
                    let mp = loader::batch_mod_path(&mf, &p.std_root, "");
                    let mid = p.load_module(&mp, &mf, false, target);
                    if mid >= 0 {
                        lint_mod = mid as usize;
                        found = true;
                    }
                }
            }
            if !found {
                p = if root.len() != 0 {
                    loader::package_load_rooted(path, root, lint_alt(), std_dir, false, target)
                } else {
                    loader::package_load(path, std_dir, false, target)
                };
                lint_mod = 0;
            }
            loader::set_load_jobs(1);
        }
        if !p.ok {
            return 1;
        }
        let rc = if has_cir {
            lint_pass_with_cir(&mut p, &mut cirv, target, lint_mod, fix, pass < 8, sc, jobs)
        } else {
            lint_pass(&mut p, target, lint_mod, ce_steps, ce_mem, fix, pass < 8, sc, jobs)
        };
        if !fix && unsafe LINT_PROOFS && p.ok {
            let r = pick(root.len() != 0, root, loader::dirname_of(path));
            return rc.max(proof_hints(&p, r, "", std_dir, ce_steps, ce_mem, target, false, jobs));
        }
        if rc == 3 {
            return 0;
        }
        if rc == 1 || !fix {
            return rc;
        }
        if rc == 0 {
            break;
        }
        pass = pass + 1;
    }
    return lint_one(path, root, std_dir, ce_steps, ce_mem, target, false, sc, jobs);
}

fn lint_load_batch(files: &Vector<String>, root: str, alt: str, std_dir: str, target: i32, test_build: bool, jobs: u32) loader::Package {
    return lint_load_over(
        files,
        root,
        alt,
        std_dir,
        target,
        test_build,
        Vector::<String>::new(),
        Vector::<String>::new(),
        jobs,
    );
}

pub(package) fn lint_load_over(
    files: &Vector<String>,
    root: str,
    alt: str,
    std_dir: str,
    target: i32,
    test_build: bool,
    overlay_files: Vector<String>,
    overlay_texts: Vector<String>,
    jobs: u32,
) loader::Package {
    loader::set_load_jobs(jobs);
    defer {
        loader::set_load_jobs(1);
    }
    let mut p = loader::package_load_prelude_as(root, alt, std_dir, target, test_build, overlay_files, overlay_texts);
    let mids = p.load_modules_batch(files, root, alt, target);
    let mut set = Vector::<bool>::new();
    set.resize_default(p.modules.len());
    for k in 0..mids.len() {
        if mids[k] >= 0 {
            set.set(mids[k] as usize, true);
        }
    }
    p.lint_set = set;
    return p;
}

fn lint_batch(
    files: &Vector<String>,
    root: str,
    alt: str,
    std_dir: str,
    ce_steps: u32,
    ce_mem: u64,
    target: i32,
    fix: bool,
    sc: bool,
    lint_pub: bool,
    jobs: u32,
) i32 {
    let mut test_build = false;
    let td = lint_test_dir();
    let cwd = canon_cwd();
    for k in 0..files.len() {
        let f = files.at(k).as_str();
        let rel = if f.starts_with(&cwd) && f.len() > cwd.len() && f.byte_at(cwd.len()) == b'/' {
            f.slice(cwd.len() + 1, f.len())
        } else {
            f
        };
        test_build = test_build || in_dir(rel, &td);
    }
    if unsafe FMT_SIMPLIFY {
        return simplify_batch(files, root, alt, std_dir, ce_steps, ce_mem, target, test_build, jobs);
    }
    if fix && unsafe LINT_PROOFS && proof_fix(files, root, alt, std_dir, ce_steps, ce_mem, target, test_build, jobs) != 0 {
        return 1;
    }
    let use_pre = lint_can_use_prelude(files, std_dir);
    let mut pass = 0;
    loop {
        let mut p = loader::Package::new();
        let mut cirv = iri::interp_master((&mut p) as *mut loader::Package, ce_steps, ce_mem);
        let mut has_cir = false;
        if use_pre {
            p = loader::package_new(root, alt, std_dir);
            p.test_build = test_build;
            lint_settings(&mut p);
            loader::set_load_jobs(jobs);
            let cdir = ocache::prelude_dir();
            if prelude_stage(&mut p, &mut cirv, std_dir, "", target, jobs, &cdir) {
                p.root = -1;
                p.root_module = p.modules.len() as u32;
                let mids = p.load_modules_batch(files, root, alt, target);
                p.load_backend(std_dir, target, false);
                p.init_full_std();
                let mut set = Vector::<bool>::new();
                set.resize_default(p.modules.len());
                for k in 0..mids.len() {
                    if mids[k] >= 0 {
                        set.set(mids[k] as usize, true);
                    }
                }
                p.lint_set = set;
                has_cir = true;
            }
            loader::set_load_jobs(1);
        } else {
            p = lint_load_batch(files, root, alt, std_dir, target, test_build, jobs);
        }
        p.lint_pub = lint_pub;
        if !p.ok {
            return 1;
        }
        let rc = if has_cir {
            lint_pass_with_cir(&mut p, &mut cirv, target, 0, fix, pass < 8, sc, jobs)
        } else {
            lint_pass(&mut p, target, 0, ce_steps, ce_mem, fix, pass < 8, sc, jobs)
        };
        if !fix && unsafe LINT_PROOFS && p.ok {
            return rc.max(proof_hints(&p, root, alt, std_dir, ce_steps, ce_mem, target, test_build, jobs));
        }
        if rc == 3 {
            return 0;
        }
        if rc == 1 || !fix {
            return rc;
        }
        if rc == 0 {
            break;
        }
        pass = pass + 1;
    }
    return lint_batch(files, root, alt, std_dir, ce_steps, ce_mem, target, false, sc, lint_pub, jobs);
}

pub(package) static mut FMT_SIMPLIFY: bool = false;

pub(package) static mut LINT_PROOFS: bool = false;
pub(package) static mut LINT_DOCS: bool = false;
pub(package) static mut LINT_NTC: *const Vector<String> = null;
pub(package) static mut LINT_FCAP: *const Vector<String> = null;

const PROOF_FIX_MIN: u64 = 20000;

fn proof_fix(
    files: &Vector<String>,
    root: str,
    alt: str,
    std_dir: str,
    ce_steps: u32,
    ce_mem: u64,
    target: i32,
    test_build: bool,
    jobs: u32,
) i32 {
    let mut rc = 0;
    for k in 0..files.len() {
        let f = files.at(k).as_str();
        let text0 = loader::read_file(f).unwrap_or(String::new());
        let t = text0.as_str();
        if !t.contains("requires") && !t.contains("ensures") && !t.contains("assert ") && !t.contains("lemma ") {
            continue;
        }
        let mut one = Vector::<String>::new();
        one.push(String::from_str(f));
        let mut cands = Vector::<u64>::new();
        let mut claims = Vector::<u64>::new();
        let all = Vector::<u32>::new();
        let base = proof_probe(
            &one,
            root,
            alt,
            std_dir,
            ce_steps,
            ce_mem,
            target,
            test_build,
            "",
            &all,
            0,
            &mut cands,
            &mut claims,
            jobs,
        );
        if base.is_none() || base.unwrap() < PROOF_FIX_MIN {
            continue;
        }
        let mut none = Vector::<u64>::new();
        let mut none2 = Vector::<u64>::new();
        for c in 0..claims.len() {
            let (s0, e0) = ((claims[c] >> 32) as usize, (claims[c] & 0xFFFFFFFFu64) as usize);
            let mut t2 = String::from_str(t.slice(0, s0));
            t2.push_str(t.slice(e0, t.len()));
            if let Some(st) = proof_probe(
                &one,
                root,
                alt,
                std_dir,
                ce_steps,
                ce_mem,
                target,
                test_build,
                &t2,
                &all,
                0,
                &mut none,
                &mut none2,
                jobs,
            ) {
                if st <= base.unwrap() {
                    eprintln(
                        "lint: {}:{}: no proof needs this 'assert' ({} -> {} solver steps without it)\n  = help: delete it if it only served a proof; keep it if it states a property of the code that each build should check",
                        f,
                        line_of(t, s0),
                        base.unwrap(),
                        st,
                    );
                }
            }
        }
        let mut best = base.unwrap();
        let mut text = text0.clone();
        let mut removed: u32 = 0;
        cands.sort();
        let mut i = cands.len();
        while i > 0 {
            i -= 1;
            let (s0, e0) = ((cands[i] >> 32) as usize, (cands[i] & 0xFFFFFFFFu64) as usize);
            let mut t2 = String::from_str(text.as_str().slice(0, s0));
            t2.push_str(text.as_str().slice(e0, text.len()));
            if let Some(st) = proof_probe(
                &one,
                root,
                alt,
                std_dir,
                ce_steps,
                ce_mem,
                target,
                test_build,
                &t2,
                &all,
                0,
                &mut none,
                &mut none2,
                jobs,
            ) {
                if st <= base.unwrap() {
                    best = st;
                    text = t2;
                    removed += 1;
                    for j in 0..i {
                        let (s1, e1) = ((cands[j] >> 32) as usize, (cands[j] & 0xFFFFFFFFu64) as usize);
                        if e1 > s0 {
                            cands.set(j, s1 as u64 << 32 | (e1 - (e0 - s0)) as u64);
                        }
                    }
                }
            }
        }
        if removed == 0 {
            continue;
        }
        if !write_source(f, &text) {
            eprintln("lint: cannot write '{}'", f);
            rc = 1;
            continue;
        }
        fmt_one(f, false, true, false);
        eprintln(
            "lint: {}: removed the proof steps its proofs do not need ({}): {} -> {} solver steps",
            f,
            removed,
            base.unwrap(),
            best,
        );
    }
    return rc;
}

const PROOF_GAIN_PCT: u64 = 90;

fn proof_hints(
    p: &loader::Package,
    root: str,
    alt: str,
    std_dir: str,
    ce_steps: u32,
    ce_mem: u64,
    target: i32,
    test_build: bool,
    jobs: u32,
) i32 {
    let hs = &p.proof_lint.hints;
    let mut rc = 0;
    let mut k: usize = 0;
    while k < hs.len() {
        let mut e = k;
        while e < hs.len() && hs.at(e).module == hs.at(k).module {
            e += 1;
        }
        let m = hs.at(k).module as usize;
        let f = p.modules[m].file.as_str();
        let src = p.modules[m].orig_source();
        let mut one = Vector::<String>::new();
        one.push(String::from_str(f));
        let mut none = Vector::<u64>::new();
        let mut none2 = Vector::<u64>::new();
        let mut errs = diag::Errors::new();
        let mut last = u32::MAX;
        let mut cur = String::from_str(src);
        let mut edits = Vector::<u64>::new();
        let mut item = u32::MAX;
        let mut best: u64 = 0;
        let mut only = Vector::<u32>::new();
        for j in k..e {
            let h = hs.at(j);
            if h.start == last {
                continue;
            }
            last = h.start;
            let mut at = [h.start, h.end, h.item];
            for x in 0..3 {
                at[x] = moved(edits[0..edits.len()], at[x]);
            }
            if h.item != item {
                item = h.item;
                best = h.steps;
                only.clear();
                only.push(0);
            }
            let mut ed: [u64; 3] = [0, 0, 0];
            let t2 = hint_text(&cur, h, at[0], at[1], at[2], &mut ed);
            if t2.len() == 0 {
                continue;
            }
            let mut try_only = Vector::<u32>::new();
            try_only.push((at[0] as u64 + (ed[1] & 0xFFFFFFFFu64)) as u32);
            for q in 1..only.len() {
                try_only.push(moved(ed[0..3], only[q]));
            }
            try_only.push(ed[0] as u32);
            let cap = best * PROOF_GAIN_PCT / 100;
            if let Some(st) = proof_probe(
                &one,
                root,
                alt,
                std_dir,
                ce_steps,
                ce_mem,
                target,
                test_build,
                &t2,
                &try_only,
                cap,
                &mut none,
                &mut none2,
                jobs,
            ) {
                if st <= cap {
                    errs.warn(h.code, h.start, h.end - h.start, h.msg.clone());
                    let mut help = format(
                        "state the claim as a lemma before the function and call it in place of the 'assert': the function and its lemmas then prove in {} solver steps, not {}{} (a call adds the lemma's 'ensures' as one fact)\n",
                        st,
                        best,
                        pick(only.len() > 1, ", with the rewrites above", ""),
                    );
                    best = st;
                    cur = t2;
                    edits.extend_from_slice(ed[0..3]);
                    only = try_only;
                    for ln in h.lemma.as_str().split("\n") {
                        help.push_str("            ");
                        help.push_str(ln);
                        help.push_byte(b'\n');
                    }
                    help.push_str("        and in place of the 'assert':\n            ");
                    help.push_string(&h.call);
                    errs.warn_help(help);
                }
            }
        }
        if errs.warns.len() != 0 {
            errs.finalize(src, f);
            errs.log();
            rc = 1;
        }
        k = e;
    }
    return rc;
}

const fn moved(ed: []u64, v: u32) u32 {
    let mut x = v as u64;
    for q in 0..ed.len() / 3 {
        let grow = pick(x >= ed[3 * q + 2], ed[3 * q + 1] >> 32, 0);
        x = x + pick(x >= ed[3 * q], ed[3 * q + 1] & 0xFFFFFFFFu64, 0) + grow & 0xFFFFFFFFu64;
    }
    return x as u32;
}

fn hint_text(src: str, h: &loader::ProofHint, start: u32, end: u32, item: u32, ed: &mut [u64; 3]) String {
    let mut e = end as usize;
    while e < src.len() && (src.byte_at(e) == b' ' || src.byte_at(e) == b'\t' || src.byte_at(e) == b'\n') {
        e += 1;
    }
    if e >= src.len() || src.byte_at(e) != b';' {
        return String::new();
    }
    e += 1;
    let mut ls = (item as usize).min(src.len());
    while ls > 0 && src.byte_at(ls - 1) != b'\n' {
        ls -= 1;
    }
    while ls > 0 && (src.byte_at(ls) == b' ' || src.byte_at(ls) == b'\t') {
        ls -= 1;
        while ls > 0 && src.byte_at(ls - 1) != b'\n' {
            ls -= 1;
        }
    }
    while ls > 0 {
        let mut p = ls - 1;
        while p > 0 && src.byte_at(p - 1) != b'\n' {
            p -= 1;
        }
        let ln = src.slice(p, ls);
        if !ln.starts_with("///") && !ln.starts_with("@") {
            break;
        }
        ls = p;
    }
    let mut t = String::from_str(src.slice(0, ls));
    t.push_string(&h.lemma);
    t.push_str("\n\n");
    t.push_str(src.slice(ls, start as usize));
    t.push_string(&h.call);
    t.push_str(src.slice(e, src.len()));
    let grow = (h.call.len() as i64 - (e as i64 - start as i64)) as u64 & 0xFFFFFFFFu64;
    *ed = [ls as u64, grow << 32 | (h.lemma.len() + 2) as u64, e as u64];
    return t;
}

const fn line_of(text: str, at: usize) usize {
    let mut n: usize = 1;
    for i in 0..at.min(text.len()) {
        n += (text.byte_at(i) == b'\n') as usize;
    }
    return n;
}

fn proof_probe(
    files: &Vector<String>,
    root: str,
    alt: str,
    std_dir: str,
    ce_steps: u32,
    ce_mem: u64,
    target: i32,
    test_build: bool,
    text: str,
    only: &Vector<u32>,
    cap: u64,
    cands: &mut Vector<u64>,
    claims: &mut Vector<u64>,
    jobs: u32,
) Option<u64> {
    let mut ovf = Vector::<String>::new();
    let mut ovt = Vector::<String>::new();
    if text.len() != 0 {
        let real = loader::real_path_of(files.at(0).as_str());
        ovf.push(
            if real.len() != 0 {
                real
            } else {
                files.at(0).clone()
            },
        );
        ovt.push(String::from_str(text));
    }
    unsafe diag::SILENT = true;
    let mut q = lint_load_over(files, root, alt, std_dir, target, test_build, ovf, ovt, jobs);
    if q.ok {
        q.jobs = jobs;
        if q.jobs == 1 {
            prt::shutdown();
        }
        lint_settings(&mut q);
        q.proof_only = only.clone();
        q.proof_cap = cap;
        let mut cirv = iri::interp_master((&mut q) as *mut loader::Package, ce_steps, ce_mem);
        q.cir = &mut cirv;
        let _ = lint_package(&mut q, target, 0, null, null, false);
        q.cir = null;
    }
    unsafe diag::SILENT = false;
    if !q.ok {
        return None;
    }
    for m in 0..q.modules.len() {
        if m < q.lint_set.len() && q.lint_set[m] && q.modules[m].has_ast {
            proof_cands(&q, m, cands, claims);
        }
    }
    return Some(q.proof_lint.spent);
}

fn proof_cands(q: &loader::Package, m: usize, out: &mut Vector<u64>, claims: &mut Vector<u64>) {
    let a = q.module_ast_const(m as ModuleId);
    let src = q.modules[m].source.as_str();
    let mut steps_in = Vector::<u64>::new();
    for k in 1..a.nnodes() {
        let id = a.nth_id(k);
        let n = a.at_const(id);
        if n.kind == NodeKind::NODE_FUNCTION && a.ext(id).function.is_lemma() {
            steps_in.push(n.span.start as u64 << 32 | n.span.end as u64);
        } else if n.kind == NodeKind::NODE_BLOCK {
            let (cs, ce) = a.contracts_of(id);
            if ce > cs {
                let ck = a.contracts.at(cs as usize).kind;
                if ck == CT_ASSERT || ck == CT_CALC {
                    steps_in.push(a.contracts.at(cs as usize).at as u64 << 32 | n.span.end as u64);
                }
            }
        }
    }
    for k in 1..a.nnodes() {
        let id = a.nth_id(k);
        let n = a.at_const(id);
        let mut start = u32::MAX;
        let mut claim = false;
        if n.kind == NodeKind::NODE_BLOCK {
            let (cs, ce) = a.contracts_of(id);
            if ce > cs && a.contracts.at(cs as usize).kind == CT_ASSERT {
                start = a.contracts.at(cs as usize).at;
                claim = true;
                for j in 0..steps_in.len() {
                    let (s1, e1) = ((steps_in[j] >> 32) as u32, steps_in[j] as u32);
                    if s1 <= start && n.span.end <= e1 && !(s1 == start && e1 == n.span.end) {
                        claim = false;
                    }
                }
            }
        } else if n.kind == NodeKind::NODE_EXPRESSION_STATEMENT {
            let v = n.as_data.single.value;
            if v != NODE_NONE && a.at_const(v).kind == NodeKind::NODE_CALL {
                if let Some(ci) = a.call_info_of(v) {
                    let dm = (ci >> 40) as usize;
                    let dn = (ci >> 8 & 0xFFFFFFFFu64) as NodeId;
                    if dm < q.modules.len() && q.modules[dm].has_ast && !Ast::in_body(dn) {
                        let da = q.module_ast_const(dm as ModuleId);
                        if da.valid(dn) && da.at_const(dn).kind == NodeKind::NODE_FUNCTION && da.ext(dn).function.is_lemma() {
                            start = n.span.start;
                        }
                    }
                }
            }
        }
        if start == u32::MAX {
            continue;
        }
        let mut e = n.span.end as usize;
        if e == 0 || src.byte_at(e - 1) != b';' {
            while e < src.len() && (src.byte_at(e) == b' ' || src.byte_at(e) == b'\t') {
                e += 1;
            }
            if e >= src.len() || src.byte_at(e) != b';' {
                continue;
            }
            e += 1;
        }
        let mut e2 = e;
        while e2 < src.len() && (src.byte_at(e2) == b' ' || src.byte_at(e2) == b'\t') {
            e2 += 1;
        }
        let mut s = start as usize;
        if e2 < src.len() && src.byte_at(e2) == b'\n' {
            let mut s2 = s;
            while s2 > 0 && (src.byte_at(s2 - 1) == b' ' || src.byte_at(s2 - 1) == b'\t') {
                s2 -= 1;
            }
            if s2 == 0 || src.byte_at(s2 - 1) == b'\n' {
                s = s2;
                e = e2 + 1;
            }
        }
        if claim {
            claims.push(s as u64 << 32 | e as u64);
        } else {
            out.push(s as u64 << 32 | e as u64);
        }
    }
}

const fn simp_cand_cmp(a: &SimpCand, b: &SimpCand) i32 {
    return pick(a.start < b.start, -1, pick(a.start > b.start, 1, 0));
}

const fn simp_targs_end(src: str, at: u32) u32 {
    let mut i = at as usize;
    if !src.slice(i, src.len()).starts_with("::<") {
        return 0;
    }
    i += 3;
    let mut depth: u32 = 1;
    while i < src.len() {
        let c = src.byte_at(i);
        if c == b'<' {
            depth += 1;
        } else if c == b'>' {
            depth -= 1;
            if depth == 0 {
                return (i + 1) as u32;
            }
        } else if c == b';' || c == b'{' || c == b'}' {
            return 0;
        }
        i += 1;
    }
    return 0;
}

const fn simp_ann_end(src: str, at: u32) u32 {
    let mut i = at as usize;
    while i < src.len() {
        let c = src.byte_at(i);
        if c == b'=' {
            return i as u32;
        }
        if c == b';' || c == b'{' || c == b'}' {
            return 0;
        }
        i += 1;
    }
    return 0;
}

fn simp_lit_typed(a: &Ast, src: str, ty: NodeId, v: NodeId) bool {
    let n = a.at_const(v);
    if n.kind != NODE_LITERAL {
        return false;
    }
    let raw = n.as_data.literal.raw;
    let mut sfx: u32 = 0;
    if ast_numeric_suffix(src, raw.start, raw.end, &mut sfx) != BuiltinType::BT_COUNT {
        return false;
    }
    let tk = n.as_literal().token_type;
    let ts = a.at_const(ty).span;
    let t = src.slice(ts.start as usize, ts.end as usize);
    return tk == IntegerLiteral && t != "i32" || tk == FloatLiteral && t != "f64";
}

fn simp_cands(a: &Ast, src: str) Vector<SimpCand> {
    let nb = a.nodes.len();
    let mut all = Vector::<SimpCand>::new();
    for k in 1..a.nnodes() {
        let id = Ast::nth_id_n(nb, k);
        let n = a.at_const(id);
        let mut kind = SIMP_LET;
        let mut start: u32 = 0;
        let mut end: u32 = 0;
        if n.kind == NODE_LET && n.as_data.let_stmt.ty != NODE_NONE && n.as_data.let_stmt.value != NODE_NONE && !simp_lit_typed(
            a,
            src,
            n.as_data.let_stmt.ty,
            n.as_data.let_stmt.value,
        ) {
            start = a.at_const(n.as_data.let_stmt.name).span.end;
            end = simp_ann_end(src, a.at_const(n.as_data.let_stmt.ty).span.start);
        } else if n.kind == NODE_MEMBER && a.at_const(n.as_data.member.object).kind == NODE_GENERIC_SPECIALIZATION {
            kind = SIMP_OBJECT;
            start = a.at_const(a.at_const(n.as_data.member.object).as_data.specialization.expression).span.end;
            end = simp_targs_end(src, start);
        } else if n.kind == NODE_CALL && a.at_const(n.as_data.call.callee).kind == NODE_GENERIC_SPECIALIZATION {
            kind = SIMP_CALLEE;
            start = a.at_const(a.at_const(n.as_data.call.callee).as_data.specialization.expression).span.end;
            end = simp_targs_end(src, start);
        } else if n.kind == NODE_MEMBER && n.as_data.member.targs.len != 0 {
            kind = SIMP_TARGS;
            start = a.at_const(n.as_data.member.member).span.end;
            end = simp_targs_end(src, start);
        }
        if end > start {
            all.push(SimpCand { kind: kind, node: id, start: start, end: end, old: 0, ok: false });
        }
    }
    all.sort_by(simp_cand_cmp);
    let mut out = Vector::<SimpCand>::new();
    let mut last: u32 = 0;
    for i in 0..all.len() {
        if all[i].start >= last {
            out.push(all[i]);
            last = all[i].end;
        }
    }
    return out;
}

fn simp_apply(src: str, cs: &Vector<SimpCand>) String {
    let mut out = String::with_capacity(src.len());
    let mut pos: usize = 0;
    for i in 0..cs.len() {
        if cs[i].ok {
            out.push_str(src.slice(pos, cs[i].start as usize));
            pos = cs[i].end as usize;
        }
    }
    out.push_str(src.slice(pos, src.len()));
    return out;
}

// Type-checked candidate record for `fmt --simplify` binding a function index to an expression key and type.
@derive(Copy)
struct SimpRec {
    f: u32,
    key: u64,
    ty: u64,
}

// Per-module simplification state collecting AST candidates alongside checker-inferred type records.
struct SimpMod {
    file: String,
    src: String,
    cands: Vector<SimpCand>,
    cfn: Vector<u32>,
    fns: Vector<u32>,
    recs: Vector<SimpRec>,
}

const fn simp_rec_cmp(a: &SimpRec, b: &SimpRec) i32 {
    if a.f != b.f {
        return pick(a.f < b.f, -1, 1);
    }
    if a.key != b.key {
        return pick(a.key < b.key, -1, 1);
    }
    return pick(a.ty < b.ty, -1, pick(a.ty > b.ty, 1, 0));
}

fn simp_fn_spans(a: &Ast) Vector<u64> {
    let mut out = Vector::<u64>::new();
    let nb = a.nodes.len();
    for k in 1..a.nnodes() {
        let id = Ast::nth_id_n(nb, k);
        let n = a.at_const(id);
        if n.kind == NODE_FUNCTION && a.ext(id).function.body != NODE_NONE {
            out.push(n.span.start as u64 << 32 | n.span.end as u64);
        }
    }
    out.sort();
    return out;
}

const fn simp_fn_at(spans: &Vector<u64>, at: u32) u32 {
    let mut lo: usize = 0;
    let mut hi = spans.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if (spans[mid] >> 32) as u32 <= at {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 || at >= spans[lo - 1] as u32 {
        return 0xFFFFFFFF;
    }
    return (spans[lo - 1] >> 32) as u32;
}

const fn simp_orig(cs: &Vector<SimpCand>, q: u32, edited: bool) u32 {
    if !edited {
        return q;
    }
    let mut shift: u32 = 0;
    for i in 0..cs.len() {
        if !cs[i].ok {
            continue;
        }
        if cs[i].start - shift > q {
            break;
        }
        shift += cs[i].end - cs[i].start;
    }
    return q + shift;
}

const fn simp_in_removed(cs: &Vector<SimpCand>, at: u32) bool {
    let mut lo: usize = 0;
    let mut hi = cs.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if cs[mid].start <= at {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo != 0 && cs[lo - 1].ok && at < cs[lo - 1].end;
}

fn simp_records(
    p: &loader::Package,
    m: usize,
    cs: &Vector<SimpCand>,
    edited: bool,
    fns: &Vector<u32>,
    out: &mut Vector<SimpRec>,
) {
    let a = p.module_ast_const(m as ModuleId);
    let src = p.modules[m].source.as_str();
    let spans = simp_fn_spans(a);
    let mut hashes = Map::<u32, u64>::new();
    let nb = a.nodes.len();
    for k in 1..a.nnodes() {
        let id = Ast::nth_id_n(nb, k);
        let n = a.at_const(id);
        let t = a.type_of(id);
        if t == TYPE_NONE || n.kind == NODE_GENERIC_SPECIALIZATION || n.kind == NODE_GENERIC_PARAM {
            continue;
        }
        let fq = simp_fn_at(&spans, n.span.start);
        if fq == 0xFFFFFFFF {
            continue;
        }
        let f = simp_orig(cs, fq, edited);
        let at = simp_orig(cs, n.span.start, edited);
        if fns.binary_search(&f).is_err() || simp_in_removed(cs, at) || simp_type_name(p, a, id) {
            continue;
        }
        let mut h: u64 = 0;
        let known = hashes.get(&t);
        if known.is_some() {
            h = *known.unwrap();
        } else {
            let mut txt = String::new();
            rnd::render_type_str(p, a, src, t, &mut txt);
            h = str_id(&txt);
            hashes.insert(t, h);
        }
        out.push(SimpRec { f: f, key: at as u64 << 16 | n.kind as u64, ty: h });
    }
    out.sort_by(simp_rec_cmp);
}

fn simp_type_name(p: &loader::Package, a: &Ast, id: NodeId) bool {
    if a.at_const(id).kind != NODE_IDENTIFIER {
        return false;
    }
    let d = a.resolution_def(id);
    if d.node == NODE_NONE {
        return false;
    }
    let k = p.module_ast_const(d.module).at_const(d.node).kind;
    return k == NODE_STRUCT || k == NODE_ENUM || k == NODE_INTERFACE || k == NODE_TYPE_ALIAS;
}

const fn simp_same(want: &Vector<SimpRec>, now: &Vector<SimpRec>, f: u32) bool {
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < want.len() && want[i].f < f {
        i += 1;
    }
    while j < now.len() && now[j].f < f {
        j += 1;
    }
    while i < want.len() && want[i].f == f {
        if j >= now.len() || now[j].f != f || now[j].key != want[i].key || now[j].ty != want[i].ty {
            return false;
        }
        i += 1;
        j += 1;
    }
    return j == now.len() || now[j].f != f;
}

fn simp_check(p: &mut loader::Package, target: i32, ce_steps: u32, ce_mem: u64, jobs: u32) bool {
    p.jobs = jobs;
    if p.jobs == 1 {
        prt::shutdown();
    }
    lint_settings(p);
    let mut cirv = iri::interp_master(p as *mut loader::Package, ce_steps, ce_mem);
    p.cir = &mut cirv;
    let ok = check_package(p, target);
    p.cir = null;
    return ok;
}

fn simp_probe(
    files: &Vector<String>,
    root: str,
    alt: str,
    std_dir: str,
    ce_steps: u32,
    ce_mem: u64,
    target: i32,
    test_build: bool,
    mods: &mut Vector<SimpMod>,
    jobs: u32,
) i32 {
    let mut p = lint_load_batch(files, root, alt, std_dir, target, test_build, jobs);
    if !p.ok {
        return 1;
    }
    let mut any = false;
    for m in 0..p.modules.len() {
        if p.modules[m].has_ast && m < p.lint_set.len() && p.lint_set[m] {
            let cs = simp_cands(p.modules[m].ast.get_ref(), &p.modules[m].source);
            any = any || cs.len() != 0;
            p.modules[m].ast.get_mut().simp_cands = cs;
        }
    }
    if !any {
        return 0;
    }
    unsafe tc::SIMPLIFY = true;
    let ok = simp_check(&mut p, target, ce_steps, ce_mem, jobs);
    unsafe tc::SIMPLIFY = false;
    if !ok {
        eprintln("fmt: '-s' needs a program without errors (above)");
        return 1;
    }
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || m >= p.lint_set.len() || !p.lint_set[m] {
            continue;
        }
        let a = p.modules[m].ast.get_mut();
        let cs = replace(&mut a.simp_cands, Vector::<SimpCand>::new());
        let spans = simp_fn_spans(a);
        let mut fns = Vector::<u32>::new();
        let mut cfn = Vector::<u32>::new();
        for i in 0..cs.len() {
            let f = simp_fn_at(&spans, cs[i].start);
            cfn.push(f);
            if cs[i].ok && f != 0xFFFFFFFF && (fns.len() == 0 || fns[fns.len() - 1] != f) {
                fns.push(f);
            }
        }
        if fns.len() == 0 {
            continue;
        }
        let mut recs = Vector::<SimpRec>::new();
        simp_records(&p, m, &cs, false, &fns, &mut recs);
        mods.push(
            SimpMod {
                file: p.modules[m].file.clone(),
                src: String::from_str(p.modules[m].orig_source()),
                cands: cs,
                cfn: cfn,
                fns: fns,
                recs: recs,
            },
        );
    }
    return 0;
}

fn simplify_batch(
    files: &Vector<String>,
    root: str,
    alt: str,
    std_dir: str,
    ce_steps: u32,
    ce_mem: u64,
    target: i32,
    test_build: bool,
    jobs: u32,
) i32 {
    let mut mods = Vector::<SimpMod>::new();
    if simp_probe(files, root, alt, std_dir, ce_steps, ce_mem, target, test_build, &mut mods, jobs) != 0 {
        return 1;
    }
    let mut left: usize = 0;
    for i in 0..mods.len() {
        left += mods[i].fns.len();
    }
    for _round in 0..left + 1 {
        let mut ovf = Vector::<String>::new();
        let mut ovt = Vector::<String>::new();
        for i in 0..mods.len() {
            if mods[i].fns.len() != 0 {
                ovf.push(mods[i].file.clone());
                ovt.push(simp_apply(&mods[i].src, &mods[i].cands));
            }
        }
        if ovf.len() == 0 {
            break;
        }
        unsafe diag::SILENT = true;
        unsafe tc::SIMP_CONFIRM = true;
        let mut q = lint_load_over(files, root, alt, std_dir, target, test_build, ovf, ovt, jobs);
        let ok = q.ok && simp_check(&mut q, target, ce_steps, ce_mem, jobs);
        unsafe tc::SIMP_CONFIRM = false;
        unsafe diag::SILENT = false;
        let mut nerr: usize = 0;
        for m in 0..q.modules.len() {
            if q.modules[m].has_ast {
                nerr += q.module_ast_const(m as ModuleId).simp_errs.len();
            }
        }
        let all = !ok && nerr == 0;
        let mut failed = false;
        for i in 0..mods.len() {
            if mods[i].fns.len() == 0 {
                continue;
            }
            let mut now = Vector::<SimpRec>::new();
            let mut errs = Vector::<u32>::new();
            for m in 0..q.modules.len() {
                if q.modules[m].has_ast && q.modules[m].file.as_str() == mods[i].file.as_str() {
                    simp_records(&q, m, &mods[i].cands, true, &mods[i].fns, &mut now);
                    let ea = q.module_ast_const(m as ModuleId);
                    for k in 0..ea.simp_errs.len() {
                        errs.push(simp_orig(&mods[i].cands, ea.simp_errs[k], true));
                    }
                }
            }
            let mut keep = Vector::<u32>::new();
            for k in 0..mods[i].fns.len() {
                let f = mods[i].fns[k];
                if !all && !errs.contains(&f) && simp_same(&mods[i].recs, &now, f) {
                    keep.push(f);
                    continue;
                }
                failed = true;
                for c in 0..mods[i].cands.len() {
                    if mods[i].cfn[c] == f {
                        mods[i].cands[c].ok = false;
                    }
                }
            }
            mods[i].fns = keep;
        }
        if !failed {
            break;
        }
    }
    let mut rc = 0;
    for i in 0..mods.len() {
        if mods[i].fns.len() != 0 && !write_source(&mods[i].file, simp_apply(&mods[i].src, &mods[i].cands).as_str()) {
            eprintln("fmt: cannot write '{}'", mods[i].file.as_str());
            rc = 1;
        }
    }
    return rc;
}

pub(package) fn run_fmt_paths(paths: &Vector<String>, check: bool, jobs: u32) i32 {
    let mut files = Vector::<String>::new();
    let mut rc = 0;
    for k in 0..paths.len() {
        let p = paths.at(k).as_str();
        if p == "-" {
            if fmt_files(&files, !check, check, jobs) != 0 {
                rc = 1;
            }
            files.clear();
            if fmt_one(p, true, false, check) != 0 {
                rc = 1;
            }
        } else if is_dir(p) {
            if spc_collect_in(p, "fmt", &mut files, null) != 0 {
                rc = 1;
            }
        } else {
            files.push(String::from_str(p));
        }
    }
    if fmt_files(&files, !check, check, jobs) != 0 {
        rc = 1;
    }
    return rc;
}

fn write_source(path: str, body: str) bool {
    if let Ok(abs) = fs::realpath(path) {
        return write_file_atomic(&abs, body);
    }
    return write_file_atomic(path, body);
}

fn fmt_one(path: str, is_stdin: bool, write: bool, check: bool) i32 {
    let mut src = String::new();
    if is_stdin {
        src = read_stdin();
    } else {
        let r = loader::read_file(path);
        if r.is_none() {
            eprintln("fmt: cannot read '{}'", path);
            return 1;
        }
        src = r.unwrap();
    }

    let mut out = String::new();
    if !format_source(&mut src, path, 120, &mut out) {
        return 1;
    }
    let src_view = src.as_str();
    let same = out.len() == src.len() && out.as_str() == src_view;
    let mut rc = 0;
    if check {
        if !same {
            print("{}\n", path);
            rc = 1;
        }
    } else if write {
        if !same && !write_source(path, &out) {
            eprintln("fmt: cannot write '{}'", path);
            rc = 1;
        }
    } else {
        unsafe stdio::fwrite(out.as_str().ptr(), 1, out.len(), stdio::stdout());
    }
    return rc;
}
