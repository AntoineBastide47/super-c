import stdio;
import stdlib;
import lexer::lexer as lex;
import ast::ast as *;
import ast::parser as par;
import fmt::builder as fbld;
import driver_shim as shim;
import std::platform::fs;
import std::platform::env;
import std::platform::path;
import std::platform::process;
import std::parallel::atomics as atm;
import std::parallel::runtime as prt;
import std::parallel::sync as psync;
import module::loader as loader;
import resolver::resolver as resolver;
import target::table as tgt;
import typechecker::typechecker as tc;
import ir::interp as iri;
import ir::lower as irl;
import utils::errors as diag;
import driver::util as *;
import driver::extc as *;
import driver::test as *;
import driver::emit as *;
import driver::audit as audit;
import driver::api_diff as apidiff;
import driver::hotspot as hotspot;
import doc::driver as docdrv;
import doc::doctest as doctest;
import doc::strip as docstrip;
import build_system::manifest as bman;
import build_system::build as bsys;
import build_system::update as bupd;
import build_system::objcache as ocache;
import lsp::server as lsp_srv;
import bindgen::bindgen as bindgen;
import api::protocol as pr;
import api::server as tsrv;
import api::lir as alir;
import driver::taskctl as tctl;
import driver::script as script;
import ir::cpu_features as cf;
import typechecker::render as rnd;

// Parse the one-based K/N used by --test-shard. Both numbers must consume the full argument.
const fn parse_test_shard(s: str, topts: &mut TestOpts) bool {
    let slash = s.find("/");
    if slash < 0 {
        return false;
    }
    let shard = s.slice(0, slash as usize).parse_u64().unwrap_or(0);
    let shards = s.slice(slash as usize + 1, s.len()).parse_u64().unwrap_or(0);
    if shard < 1 || shard > shards || shards > 2147483647 {
        return false;
    }
    topts.shard = shard as i32;
    topts.shards = shards as i32;
    return true;
}

const fn parse_test_flag(arg: str, topts: &mut TestOpts, bad: &mut bool) bool {
    if arg.starts_with("--test-jobs=") {
        topts.jobs = arg.slice(12, arg.len()).parse_i32().unwrap_or(0);
        if topts.jobs < 1 {
            *bad = true;
        }
    } else if arg.starts_with("--test-timeout=") {
        switch arg.slice(15, arg.len()).parse_i32() {
            Some(v) if v >= 0 => {
                topts.timeout = v;
            },
            _ => {
                *bad = true;
            },
        }
    } else if arg == "--test-record-durations" {
        topts.record = true;
    } else if arg.starts_with("--test-record-durations=") && arg.len() > 24 {
        topts.record = true;
        topts.record_to = ((&arg[24]) as *const u8) as *const char;
    } else if arg.starts_with("--test-durations=") && arg.len() > 17 {
        topts.durations = ((&arg[17]) as *const u8) as *const char;
    } else if arg == "--test-no-fork" {
        topts.no_fork = true;
    } else if arg == "--quiet" {
        topts.quiet = true;
    } else if arg == "--no-run" {
        topts.no_run = true;
    } else if arg == "--no-build" {
        topts.no_build = true;
    } else if arg.starts_with("--filter=") {
        topts.filter = (unsafe (arg.ptr() + 9)) as *const char;
    } else if arg.starts_with("--test-filter-file=") && arg.len() > 19 {
        topts.filter_file = ((&arg[19]) as *const u8) as *const char;
    } else if arg.starts_with("--test-shard=") {
        if !parse_test_shard(arg.slice(13, arg.len()), topts) {
            *bad = true;
        }
    } else {
        return false;
    }
    return true;
}

// The std/ directory next to the running binary ("<exe dir>/std"), so the prelude is found regardless of cwd;
// `SC_STD_DIR` names it instead (`super-c test` sets it for the compiler under test, see build.spc).
fn exe_std_dir(argv0: *const char) String {
    let ov = stdlib::get_env("SC_STD_DIR").unwrap_or(String::new());
    if ov.len() != 0 {
        return ov;
    }
    let exe = exe_path();
    let path = if exe.len() != 0 {
        exe.as_str()
    } else {
        unsafe str::from_cstr(argv0)
    };
    // Last path separator, '/' or '\\' (Windows), whichever occurs later.
    let mut slash = path.len();
    while slash > 0 && path.byte_at(slash - 1) != b'/' && path.byte_at(slash - 1) != b'\\' {
        slash -= 1;
    }
    let mut base = String::new();
    if slash != 0 {
        base.push_str(path.slice(0, slash - 1));
    } else {
        base.push_str(".");
    }
    // Std lives beside the compiler, but not always DIRECTLY beside it: a profile build sits two levels
    // down in <out-dir>/<profile>/, so try the parents before giving up. First 'std' directory wins.
    let mut cut = base.len();
    for _up in 0..3 {
        let mut probe = String::with_capacity(cut + 4);
        probe.push_str(unsafe str::from_raw(base.as_str().ptr(), cut));
        probe.push_str("/std");
        if is_dir(&probe) {
            return probe;
        }
        let mut k = cut;
        while k > 0 && base.as_str().byte_at(k - 1) != b'/' {
            k = k - 1;
        }
        if k <= 1 {
            break;
        }
        cut = k - 1;
    }
    // Nothing found: answer with the one next to the binary, so a failure names the obvious place.
    base.push_str("/std");
    return base;
}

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

// The entries of `dir` in name order, without the dot-entries (".", "..", hidden); None when the
// directory cannot be read.
fn dir_entries(dir: str) Option<Vector<String>> {
    let lo = list_dir(dir, false);
    if lo.is_none() {
        return lo;
    }
    let mut names = lo.unwrap();
    names.sort();
    return Some(names);
}

// `fmt`/`lint` with no path: every top-level entry of the project, minus the build output (it holds the
// generated .spc roots of `test`/`bench`, which are not project source) and `vendor/`.
fn project_paths() Vector<String> {
    let mut out = Vector::<String>::new();
    let eo = dir_entries(".");
    if eo.is_none() {
        eprintln("cannot read the current directory");
        return out;
    }
    let names = eo.unwrap();
    let mut skip = String::from_str("build");
    for i in 0..names.len() {
        if names.at(i).as_str() == "build.toml" {
            let mo = bman::load("build.toml", false);
            if !mo.is_none() {
                let man = mo.unwrap();
                skip.clear();
                skip.push_string(&man.out_dir);
            }
            break;
        }
    }
    let mut probe = String::new();
    for i in 0..names.len() {
        let n = names.at(i).as_str();
        // `vendor/` holds the packages `super-c vendor` copied in: dependencies, not project source.
        if n == skip.as_str() || n == "vendor" {
            continue;
        }
        probe.clear();
        probe.push_str(n);
        if is_dir(&probe) || n.ends_with(".spc") {
            out.push(String::from_str(n));
        }
    }
    return out;
}

// `lint` of `paths` from the working directory: build.toml's target settings, then the command line's.
// `whole`: the paths are the whole project (`project_paths`), so every caller of an item is loaded.
fn lint_project(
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
    // The instruction set's gates and the features' rules apply as in a build: build.toml's, when
    // there is one, then the command line's.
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
    // A directory with its own build.toml, listed or found below a listed one, is another project:
    // it lints below, from its own directory.
    let mut nested = Vector::<String>::new();
    if lint_alt().len() != 0 {
        // Manifest layout: every path resolves against the project root, so ALL listed paths share
        // one closure: collect them into a single package and run the pipeline once.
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
        // Whole-workspace lint of a lib-less manifest: unreachable pub functions are findings. Listed
        // files load without the modules that import them, so their pub items stay roots there.
        let mut lpub = false;
        // The project's analyzer and hook modules (`[tools]`): the tool compiler calls their `pub` entries, so
        // they lint as a batch of their own without the binary-project pub lint.
        let mut tool_files = Vector::<String>::new();
        // A `src/` alone (no build.toml) has no manifest to read.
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
            // `lint-exclude`: directories the whole-project lint skips, nested projects in them included.
            let ex = &man.lint_exclude;
            files.retain(|f: &String| !under_any(f.as_str(), ex));
            nested.retain(|d: &String| !under_any(d.as_str(), ex));
        }
        // A file whose imports a load rooted at the project does not find is a standalone program
        // (`tools/x/main.spc` importing its sibling `util`): its imports resolve beside it, as
        // `super-c build <file>` resolves them, so its directory, the siblings it imports included,
        // lints as its own batch.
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
        // No `src/`: each listed path lints alone, a directory as one batch rooted at itself, a file
        // with its imports beside it.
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
    // A nested project lints as from its own directory: its manifest, its imports.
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

struct FmtFileResult {
    pub(package) rc: i32,
    pub(package) print_path: bool,
    pub(package) read_err: bool,
    pub(package) needs_write: bool,
    pub(package) out: String, // populated only when `write && !same`
    pub(package) errs: diag::Errors,
}

struct FmtWork {
    pub(package) files: *const String,
    pub(package) results: *mut FmtFileResult,
    pub(package) next: *const atm::Atomic<usize>,
    pub(package) n: usize,
    pub(package) write: bool,
    pub(package) check: bool,
}

// Workers claim disjoint indices through `next` and write only to `results[idx]`; the caller keeps
// `files`, `results`, and `next` alive until `wg.wait_masked()` returns.
unsafe extend FmtWork as Send {}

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

// Format `files` across up to `jobs` workers (serial when `jobs <= 1` or at most one file), replaying
// stdout, stderr, and file writes in `files` order so `--jobs=1` and `--jobs=N` match byte for byte.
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

// Apply machine fixes ascending: kind 0 deletes [start, end), kind 1 inserts '_' before start,
// kind 2 inserts 'const ' before start, kind 4 replaces [start, end) with fix_texts[text]. An overlapping fix is skipped: the next `--fix` re-lint pass
// records it against the patched source.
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

// Convention fallback for rooted loads: when a src/ directory exists (manifest layout), it serves
// as the secondary import root so tests/ and bench/ files linted from the project root resolve
// their compiler-module imports.
// The directory `super-c test` discovers the suite in: build.toml's `test-dir`, else `tests`.
fn lint_test_dir() String {
    if has_manifest(".") {
        let mo = bman::load("build.toml", false);
        if !mo.is_none() {
            return mo.unwrap().test_dir.clone();
        }
    }
    return String::from_str("tests");
}

// Whether path `f` lies under directory `d` (both relative to the working directory, `./` aside).
const fn in_dir(f: str, d: str) bool {
    let fp = pick(f.starts_with("./"), f.slice(2, f.len()), f);
    let dp = pick(d.starts_with("./"), d.slice(2, d.len()), d);
    return dp.len() != 0 && fp.len() > dp.len() && fp.starts_with(dp) && fp.byte_at(dp.len()) == b'/';
}

fn lint_alt() str<'static> {
    if is_dir("src") {
        return "src";
    }
    return "";
}

// The settings of a lint run on `p`: `--proofs`, the profiles a PROFILE comparison may name (the
// manifest's, else the built-ins), `std_internals` and `prove-steps`.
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

// One lint pass over the loaded package `p`, reporting as lint_package with `lint_mod`. Without
// `fix`: the exit code. With `fix` (quiet): 1 on an error or a failed write; else, when `apply`, the
// machine fixes are written (each fixed file reformatted: canonicalization can unlock paren-guarded
// fixes) and the result is 2 if any was written; else 0.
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
        prt::shutdown(); // parallel loading may have started the pool
    }
    lint_settings(p);
    p.cir = cirv;
    let mut rc = 0;
    let mut fixes = Vector::<diag::LintFix>::new();
    let mut ftexts = Vector::<String>::new();
    if !fix {
        rc = lint_package(p, target, lint_mod, null, null, sc);
    } else {
        lint_package(p, target, lint_mod, &mut fixes, &mut ftexts, sc);
        if !p.ok {
            rc = 1;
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
    p.cir = null; // `cirv` ends here
    if werr {
        return 1;
    }
    if written {
        return 2;
    }
    return rc;
}

// Whether a lint batch can reuse the cached checked std prelude image: true when std is present
// and none of the linted files live under std/ or ffi/ (those must load and lint in full).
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
    // A std/ffi file must keep its prelude identity (module path, builtin seeding, load order):
    // loading it as a root would invent errors. Load an empty root (the prelude comes along as
    // always) and if the requested file IS one of those modules, lint it in place; another file of
    // the std tree in use loads beside them as the std module it is (`loader::std_tree_file`).
    // `--fix`: quiet fixpoint loop (re-lint after each write, capped) that REJECTS (writes nothing)
    // if the package has any error a machine fix cannot repair (when EVERY error carries a fix, e.g.
    // the generated-Free leak fix, applying is the way out); a final plain pass prints what remains
    // and sets the exit code.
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
            loader::set_load_jobs(jobs);
            p = loader::package_from_source("", std_dir, target);
            lint_mod = p.modules.len(); // the appended empty root; replaced below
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

// Collect every .spc under `dir` recursively, in dir_entries order (dot-entries skipped). Returns 1
// when a directory cannot be read (reported as a `cmd` error), else 0.
// Directory `dir` holds a build.toml: it is a project of its own.
fn has_manifest(dir: str) bool {
    let mut man = String::from_str(dir);
    man.push_str("/build.toml");
    return fs::stat(&man).map(|m: fs::Metadata| m.kind != fs::FileKind::Dir).unwrap_or(false);
}

// Whether `path` (project-relative, `./` allowed) is directory `dirs[k]` or lies under it, for some `k`.
const fn under_any(path: str, dirs: &Vector<String>) bool {
    let mut p = path;
    while p.starts_with("./") {
        p = p.slice(2, p.len());
    }
    for k in 0..dirs.len() {
        let mut d = dirs[k].as_str();
        while d.ends_with("/") {
            d = d.slice(0, d.len() - 1);
        }
        if p == d || p.starts_with(d) && p.len() > d.len() && p.byte_at(d.len()) == b'/' {
            return true;
        }
    }
    return false;
}

// `spc_collect`; with `nested`, a subdirectory holding its own build.toml is another project: its path
// goes to `nested` and its files are not collected (its imports resolve against itself).
fn spc_collect_in(dir: str, cmd: str, files: &mut Vector<String>, nested: *mut Vector<String>) i32 {
    let eo = dir_entries(dir);
    if eo.is_none() {
        eprintln("{}: cannot read directory '{}'", cmd, dir);
        return 1;
    }
    let names = eo.unwrap();
    let mut rc = 0;
    for i in 0..names.len() {
        let mut p = String::from_str(dir);
        p.push_byte(b'/');
        p.push_string(names.at(i));
        if is_dir(&p) {
            if nested != null && has_manifest(&p) {
                unsafe (*nested).push(p);
            } else if spc_collect_in(&p, cmd, files, nested) != 0 {
                rc = 1;
            }
        } else if names.at(i).as_str().ends_with(".spc") {
            files.push(p);
        }
    }
    return rc;
}

// One-package load for the batch: prelude first (so std/ffi files keep their prelude identity), then
// each listed file joins the closure once, marked in lint_set.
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

// `lint_load_batch` with the source overlays `overlay_files` and `overlay_texts` (`Package.overlay_files`).
fn lint_load_over(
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

// Batch lint: ONE package shared by every listed file, and the pipeline runs once with the listed
// modules masked in lint_set. Replaces the per-file full-closure reload, which was quadratic in project
// size. `--fix` runs the same quiet fixpoint as lint_one (one package per round, every module's fixes
// applied together, LintFix.module groups them) with the same reject rule: nothing is written while
// the package has an error a machine fix cannot repair.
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
    // A batch with a file of the test suite lints as `super-c test` builds it: with TEST set.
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
        if rc == 1 || !fix {
            return rc;
        }
        if rc == 0 {
            break;
        }
        pass = pass + 1;
    }
    // A final plain pass prints what remains and sets the exit code.
    return lint_batch(files, root, alt, std_dir, ce_steps, ce_mem, target, false, sc, lint_pub, jobs);
}

/// `fmt -s` (`--simplify`): the lint batches remove the turbofish lists and `let` annotations their
/// bodies do not need instead of linting (`simplify_batch`).
static mut FMT_SIMPLIFY: bool = false;

/// `lint --proofs`: each lint pass proves its modules' contracts (`Package.lint_proofs`).
static mut LINT_PROOFS: bool = false;
/// `lint --docs`: enforce Tier-1 module headers, `///` placement, and intra-doc links (`Package.lint_docs`).
static mut LINT_DOCS: bool = false;
static mut LINT_NTC: *const Vector<String> = null;
static mut LINT_FCAP: *const Vector<String> = null;

/// `lint --proofs --fix` tries the ghost statements of a file whose proofs take this many solver steps or
/// more (`proof_fix`).
const PROOF_FIX_MIN: u64 = 20000;

// `lint --proofs --fix`: in each of `files` whose proofs take PROOF_FIX_MIN solver steps or more, remove the
// proof steps its proofs do not need (a lemma's call; an `assert .. by { .. };` in a lemma or in another
// assert's block): one at a time, from the last, each removal kept only when every proof of the file
// still holds and their steps stay at most the file's first (a removal renumbers the terms, which moves
// the steps of the others a little). An `assert` of a function's body is a claim of its own: one the
// proofs do not need is reported, not removed. A probe lints
// the file alone with its imports (`proof_probe`), the change an overlay of its source. 1 when a file
// cannot be written, else 0.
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
        // From the last: a removal moves only the text after its start, and the end of a statement that
        // holds it.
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

/// `lint --proofs` shows a rewrite whose function and lemmas then prove in at most this share of the
/// solver steps, in percent (`proof_hints`): a smaller gain is not worth a lemma.
const PROOF_GAIN_PCT: u64 = 90;

// `lint --proofs`: each rewrite of `p`'s proofs (`ProofLint.hints`) applied to its file, on top of the
// rewrites before it that were kept: the warning with the rewrite printed, and the rewrite kept, when its
// function and the lemmas of its kept rewrites then prove in PROOF_GAIN_PCT percent of the solver steps
// before or fewer (the first time, of the function's in the lint); nothing for another. A rewrite changes
// no contract, so a probe proves only these bodies (`Package.proof_only`), and stops past that share.
// 1 when one prints, else 0.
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
        // The text with the rewrites kept, each kept edit (`hint_text`) to move the offsets of the later
        // ones, and of the function under change: its item, steps, and the starts of its lemmas.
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
            // The call's offset in `t2`, and the lemmas': the kept ones move by the new one's edit.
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

// Offset `v` of a text after the edits `ed` (triples of `hint_text`), in their order.
const fn moved(ed: []u64, v: u32) u32 {
    let mut x = v as u64;
    for q in 0..ed.len() / 3 {
        let grow = pick(x >= ed[3 * q + 2], ed[3 * q + 1] >> 32, 0);
        x = x + pick(x >= ed[3 * q], ed[3 * q + 1] & 0xFFFFFFFFu64, 0) + grow & 0xFFFFFFFFu64;
    }
    return x as u32;
}

// The text of `src` with rewrite `h`, its offsets `start`, `end` and `item` in `src`: its lemma before the
// item that holds the function (and the item's doc comments and attributes), its call in place of the
// statement through its `;`. Empty when no `;` ends the statement. `ed`: where the edit moves an offset
// of `src` (one at the lemma's place or after it moves by `ed[1]`'s low half, one at the statement's end
// or after it also by its high half, the call's length less the statement's).
fn hint_text(src: str, h: &loader::ProofHint, start: u32, end: u32, item: u32, ed: &mut [u64; 3]) String {
    let mut e = end as usize;
    while e < src.len() && (src.byte_at(e) == b' ' || src.byte_at(e) == b'\t' || src.byte_at(e) == b'\n') {
        e += 1;
    }
    if e >= src.len() || src.byte_at(e) != b';' {
        return String::new();
    }
    e += 1;
    // The item's first line: the line of the function, or of the item that holds it (`extend`).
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
    // Back over its doc comments and attributes.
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

// The 1-based line of offset `at` of `text`.
const fn line_of(text: str, at: usize) usize {
    let mut n: usize = 1;
    for i in 0..at.min(text.len()) {
        n += (text.byte_at(i) == b'\n') as usize;
    }
    return n;
}

// One `lint --proofs` of `files` (`text`, when not empty, the first one's source; `only`, when not empty,
// the bodies to prove, `Package.proof_only`; `cap`, when not 0, the steps past which it stops,
// `Package.proof_cap`), silent: the solver steps of its proofs, None when one fails or the files do not
// check. The ghost statements of the listed
// files into `cands` and `claims` (`proof_cands`).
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
        // The loader matches an overlay by its canonical path (`Package.overlay_files`).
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

// The ghost statements of module `m` of `q`, each `start << 32 | end` of its text, from its line's start
// (where only blanks come before it) to past its `;` and the line's end: into `out` the proof steps (a
// lemma's call statement; an `assert .. by { .. };` in a lemma or in another assert's block), into `claims`
// the other asserts.
fn proof_cands(q: &loader::Package, m: usize, out: &mut Vector<u64>, claims: &mut Vector<u64>) {
    let a = q.module_ast_const(m as ModuleId);
    let src = q.modules[m].source.as_str();
    // The spans of the lemmas and of the asserts: an assert inside one is a proof step.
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
        // Past the statement's `;` (an expression statement's span holds it), then the rest of its line
        // when only blanks follow.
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

// The end of the turbofish list `::<..>` at offset `at` of `src`, or 0 when none starts there.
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

// The offset of the `=` that ends the annotation starting at `at` of `src`, or 0.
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

// Whether the annotation `ty` of a `let` whose initializer is `v` gives an unsuffixed number literal a
// type other than its default (`let x: u8 = 3;`): without it the literal is an `i32` or `f64`.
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

// The candidates of module `a` (source `src`) for `fmt -s`, sorted and disjoint: every annotation of a
// `let` with an initializer and every turbofish list of a path's object, a callee or a member. The
// checker tries the ones in function bodies.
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

// `src` without the candidates of `cs` the checker found unneeded.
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

/// `fmt -s`: a typed node of a function body: its function's start (`f`), its start in the original
/// source and its kind (`key`), and the hash of its type's text (`ty`).
@derive(Copy)
struct SimpRec {
    f: u32,
    key: u64,
    ty: u64,
}

/// `fmt -s`: a module of the batch with removals: its file, original source, candidates and each
/// one's function start (`cfn`), the starts of the functions with removals, and the probes' types of
/// those functions' nodes.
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

// The spans (`start << 32 | end`) of `a`'s functions with a body, sorted.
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

// The start of the function of `spans` that holds offset `at`, or 0xFFFFFFFF.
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

// Offset `q` of the source with `cs`'s removals made, in the original source (`edited`), else `q`.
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

// Whether original offset `at` lies inside a removed candidate of `cs`.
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

// The typed nodes of module `m` of `p` in the functions `fns` (original starts), sorted: the source is
// the original one with `cs`'s removals made when `edited`. A turbofish, a hole, an identifier naming a
// type (`Vector` of `Vector::new()`, typed by its path's inference) and a node of removed text do not
// count.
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

// Whether node `id` of `a` is an identifier that names a type.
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

// Whether `now` holds exactly the records of `want` for function `f` (both sorted).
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

// Resolve and type-check `p` as a lint pass does, nothing after: whether it found no error.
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

// The probes of `fmt -s` over one lint batch: one check in which each body of a listed file is
// checked again without the candidates it may not need (`tc::SIMPLIFY`). Per module with removals:
// its candidates, functions and those functions' types after the probes. 1 when the batch does not
// load or reports an error.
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

// `fmt -s` over one lint batch. The probes (`simp_probe`) find the candidates each body checks
// without; a check of the edited batch from its text confirms them: a function that reports an error
// or types a node otherwise gets its candidates back, and the batch is checked again. Writes the files
// without the confirmed candidates (unformatted: `fmt` formats them after).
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
    // Each round that fails gives at least one function its candidates back.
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
        // A batch that fails outside every function gives every candidate back.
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

// `super-c fmt [<path>...]`: canonical formatting. Rewrites files in place by default (only when they
// changed); --check writes nothing, prints the path, and exits 1 when a file is not already formatted.
// `-` reads stdin and formats to stdout. A directory recurses over its .spc files. A file the compiler
// cannot lex or parse is never rewritten: diagnostics are printed and the exit code is 1.
fn run_fmt_paths(paths: &Vector<String>, check: bool, jobs: u32) i32 {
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

// Replace a source file through a temp file and a rename, so a failed write leaves it intact. The link
// target is replaced when `path` is a symlink, never the link itself.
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

// Audit the project (or listed paths) and print every trusted-code site in deterministic order.
fn audit_run(
    paths: &Vector<String>,
    whole: bool,
    co: &CommonOpts,
    bo: &BuildOpts,
    cpu_set: cf::CpuFeatureSet,
    std_dir: str,
    include_std: bool,
    json: bool,
    jobs: u32,
) i32 {
    defer {
        if jobs != 1 {
            prt::shutdown();
        }
    }
    let mut lf = cpu_set;
    let mut lerr = String::new();
    let mut ntc = Vector::<String>::new();
    let mut fcap = Vector::<String>::new();
    let mut man_roots = Vector::<String>::new();
    let mut has_man = false;
    if has_manifest(".") {
        let mo = bman::load("build.toml", co.bootstrap_tags);
        if mo.is_none() {
            return 1;
        }
        has_man = true;
        let mut man = mo.unwrap();
        man.arch = co.arch;
        man.target = co.target;
        if co.target_cpu.len() != 0 {
            man.target_cpu = co.target_cpu.clone();
        }
        if !bsys::check_features(&man, &co.target_features) {
            return 1;
        }
        lf = bsys::features_for(&man, bo.profile, &co.target_features);
        for k in 0..man.no_trusted_code.len() {
            ntc.push(man.no_trusted_code.at(k).clone());
        }
        for k in 0..man.forbid_capabilities.len() {
            fcap.push(man.forbid_capabilities.at(k).clone());
        }
        if man.root.len() != 0 {
            man_roots.push(man.root.clone());
        }
        for k in 0..man.bins.len() {
            if man.bins.at(k).root.len() != 0 {
                man_roots.push(man.bins.at(k).root.clone());
            }
        }
        if man.lib_root.len() != 0 {
            man_roots.push(man.lib_root.clone());
        }
    } else if !cf::apply(&co.target_features, co.target, co.arch, true, &mut lf, &mut lerr) {
        eprintln("error: {}", lerr.as_str());
        return 1;
    }
    for k in 0..co.no_trusted_code.len() {
        ntc.push(co.no_trusted_code.at(k).clone());
    }
    for k in 0..co.forbid_capabilities.len() {
        fcap.push(co.forbid_capabilities.at(k).clone());
    }
    loader::set_load_target(co.arch, cf::close(lf));
    let mut files = Vector::<String>::new();
    let mut nested = Vector::<String>::new();
    if whole && has_man {
        for k in 0..man_roots.len() {
            files.push(man_roots.at(k).clone());
        }
        if files.len() == 0 {
            let pp = project_paths();
            for k in 0..pp.len() {
                let pa = pp.at(k).as_str();
                if is_dir(pa) {
                    let _ = spc_collect_in(pa, "audit", &mut files, &mut nested);
                } else {
                    files.push(String::from_str(pa));
                }
            }
        }
    } else {
        for k in 0..paths.len() {
            let pa = paths.at(k).as_str();
            if is_dir(pa) {
                if spc_collect_in(pa, "audit", &mut files, &mut nested) != 0 {
                    return 1;
                }
            } else {
                files.push(String::from_str(pa));
            }
        }
    }
    if files.len() == 0 {
        eprintln("audit: no source files found");
        return 1;
    }
    let alt = lint_alt();
    let mut p = load_pkg_files(&files, files.len() == 1 && !has_man && alt.len() == 0, ".", alt, std_dir, co, lf, jobs);
    if !p.ok {
        return 1;
    }
    p.jobs = jobs;
    p.platform_filter(co.target);
    for k in 0..ntc.len() {
        p.no_trusted_code.push(ntc.at(k).clone());
    }
    for k in 0..fcap.len() {
        p.forbid_capabilities.push(fcap.at(k).clone());
    }
    let entries = audit::collect_package(&p);
    audit::print_report(&entries, include_std, json);
    if !audit::check_no_trusted_code(&mut p) || !audit::check_forbid_capabilities(&mut p) {
        return 1;
    }
    return 0;
}

fn doc_run(
    paths: &Vector<String>,
    whole: bool,
    co: &CommonOpts,
    std_dir: str,
    jobs: u32,
    out_dir: str,
    site_name: str,
    include_std: bool,
    include_private: bool,
    emit_markdown: bool,
    emit_llms: bool,
    check_only: bool,
    run_tests: bool,
    mode_inventory: bool,
    mode_excuses: bool,
    mode_strip: bool,
    write_in_place: bool,
    keep_triple: bool,
    keep_header: bool,
) i32 {
    let mut files = Vector::<String>::new();
    let mut nested = Vector::<String>::new();
    let has_man = has_manifest(".");
    let mut default_name = String::new();
    if has_man {
        let mo = bman::load("build.toml", false);
        if !mo.is_none() {
            let man = mo.unwrap();
            if man.bin.len() != 0 {
                default_name = man.bin.clone();
            } else if man.lib_name.len() != 0 {
                default_name = man.lib_name.clone();
            }
        }
    }
    if whole {
        let pp = project_paths();
        for k in 0..pp.len() {
            let pa = pp.at(k).as_str();
            if is_dir(pa) {
                let _ = spc_collect_in(pa, "doc", &mut files, &mut nested);
            } else {
                files.push(String::from_str(pa));
            }
        }
        if include_std && std_dir.len() != 0 && is_dir(std_dir) {
            let _ = spc_collect_in(std_dir, "doc", &mut files, &mut nested);
        }
        if run_tests && fs::stat("README.md").is_ok() {
            files.push(String::from_str("README.md"));
        }
    } else {
        for k in 0..paths.len() {
            let pa = paths.at(k).as_str();
            if is_dir(pa) {
                if spc_collect_in(pa, "doc", &mut files, &mut nested) != 0 {
                    return 1;
                }
            } else {
                files.push(String::from_str(pa));
            }
        }
    }
    if files.len() == 0 {
        eprintln("doc: no source files found");
        return 1;
    }
    if run_tests {
        let bin = exe_path();
        let (rc, s) = doctest::run_doctests(&bin, &files, std_dir);
        println("doc-test: {} passed, {} failed, {} ignored", s.passed, s.failed, s.ignored);
        return rc;
    }
    if mode_inventory || mode_excuses || mode_strip {
        return docstrip::run_comment_tool(&files, mode_strip, write_in_place, keep_triple, keep_header, mode_excuses);
    }
    let mut opts = docdrv::default_opts();
    if out_dir.len() != 0 {
        opts.out_dir = String::from_str(out_dir);
    }
    if site_name.len() != 0 {
        opts.site_name = String::from_str(site_name);
    } else if default_name.len() != 0 {
        opts.site_name = default_name;
    } else {
        let cwd = canon_cwd();
        opts.site_name = String::from_str(loader::basename_of(&cwd));
    }
    opts.include_std = include_std;
    opts.include_private = include_private;
    opts.emit_markdown = emit_markdown;
    opts.emit_llms = emit_llms;
    opts.check_only = check_only;
    opts.jobs = jobs;
    opts.std_dir = String::from_str(std_dir);
    opts.target = co.target;
    opts.arch = co.arch;
    opts.ce_steps = co.ce_steps;
    opts.ce_mem = co.ce_mem;
    let alt = lint_alt();
    let rdir: str = if has_man || alt.len() != 0 {
        "."
    } else {
        loader::dirname_of(files.at(0).as_str())
    };
    let rc = docdrv::run_doc_files(&files, rdir, alt, &opts);
    if jobs != 1 {
        prt::shutdown();
    }
    return rc;
}

fn hotspot_run(
    file: str,
    co: &CommonOpts,
    bo: &BuildOpts,
    cpu_set: cf::CpuFeatureSet,
    std_dir: str,
    jobs: u32,
    static_only: bool,
    block_counts: bool,
    sample_hz: u64,
    include_std: bool,
    include_cold: bool,
    json: bool,
    suggest_only: bool,
    verbose: bool,
    sort_by: u8,
    top: usize,
    top_explicit: bool,
    out_path: str,
    profile_file: str,
    run_args: &Vector<String>,
) i32 {
    let is_manifest = file.len() == 0;
    let mut root_file = String::from_str(file);
    let mut alt_dir = String::new();
    let mut lf = cpu_set;
    let mut lerr = String::new();
    let mut man_opt = Option::<bman::Manifest>::None;
    let mut ce_steps = co.ce_steps;
    let mut ce_mem = co.ce_mem;
    let simd_w = co.simd_width;
    let simd_disp = co.simd_dispatch.clone();

    // Default to `release` (-O3) so hotspot reflects optimized code and avoids debug-build code
    // bloat; honor explicit `--profile=P` or `-O0..-O3` overrides.
    let eff_profile: str = if bo.profile.len() != 0 {
        bo.profile
    } else if co.opt != bman::OPT_NONE {
        if co.opt > 0 {
            "release"
        } else {
            "debug"
        }
    } else {
        "release"
    };

    if is_manifest {
        chdir_to_manifest();
        if !has_manifest(".") {
            eprintln("hotspot: no build.toml found and no source file given");
            return 1;
        }
        let mo = bman::load("build.toml", co.bootstrap_tags);
        if mo.is_none() {
            return 1;
        }
        let mut man = mo.unwrap();
        if man.profile_index(eff_profile) < 0 {
            eprintln("hotspot: unknown profile '{}'", eff_profile);
            return 1;
        }
        man.arch = co.arch;
        man.target = co.target;
        if co.target_cpu.len() != 0 {
            man.target_cpu = co.target_cpu.clone();
        }
        if !bsys::check_features(&man, &co.target_features) {
            return 1;
        }
        lf = bsys::features_for(&man, eff_profile, &co.target_features);
        if ce_steps == 0 {
            ce_steps = man.ce_steps;
        }
        if ce_mem == 0 {
            ce_mem = man.ce_mem;
        }
        if bo.bin_sel.len() != 0 && bo.bin_sel != man.bin.as_str() {
            let mut found = false;
            for bi in 0..man.bins.len() {
                if man.bins.at(bi).name.as_str() == bo.bin_sel {
                    root_file = man.bins.at(bi).root.clone();
                    found = true;
                    break;
                }
            }
            if !found {
                eprintln("hotspot: no binary target named '{}'", bo.bin_sel);
                return 1;
            }
        } else if man.root.len() != 0 {
            root_file = man.root.clone();
        } else if man.lib_root.len() != 0 {
            root_file = man.lib_root.clone();
        } else {
            eprintln("hotspot: build.toml has no root or lib target");
            return 1;
        }
        alt_dir = String::from_str(loader::dirname_of(&root_file));
        man_opt = Some(man);
    } else {
        let bi_chk = bman::builtins_only();
        if bi_chk.profile_index(eff_profile) < 0 {
            eprintln("hotspot: unknown profile '{}'", eff_profile);
            return 1;
        }
        if !cf::apply(&co.target_features, co.target, co.arch, true, &mut lf, &mut lerr) {
            eprintln("error: {}", lerr.as_str());
            return 1;
        }
        if bo.bin_sel.len() != 0 {
            eprintln("hotspot: --bin requires build.toml; '{}' analyzes alone", file);
            return 1;
        }
    }

    let closed_feats = cf::close(lf);

    // Phase 1: Runtime profiling (native statistical sampling by default, or exact `-fblock-counts`
    // when `--block-counts` is passed). Runs before static analysis so `fork`/`exec` happens with
    // no worker pool threads active and compile errors fail fast once.
    let mut prof_text = String::new();
    let mut bin_syms = hotspot::BinSymTable::empty();
    let mut has_rt = false;
    let mut prof_source: str<'static> = "none";
    let mut child_rc: i32 = 0;
    let use_sampling = !block_counts && !tgt::os(co.target).own_libc;

    if !static_only {
        if profile_file.len() != 0 {
            if let Some(txt) = loader::read_file(profile_file) {
                prof_text = txt;
                has_rt = true;
                prof_source = "file";
            } else {
                eprintln("hotspot: cannot read profile file '{}'", profile_file);
                return 1;
            }
        } else {
            let pid = process::pid().unwrap_or(0);
            let tdir = fs::temp_dir().unwrap_or(String::from_str("/tmp"));
            // In manifest mode, place the profiled binary inside `<out_dir>/hotspot` (two levels
            // under the project root, like `build/release/`) so executables that discover sibling
            // assets relative to their binary (such as `super-c` finding `std/`) work without extra
            // env vars; always unlink on exit.
            let hs_out_dir = if is_manifest {
                if bo.out_dir.len() != 0 {
                    String::from_str(bo.out_dir)
                } else {
                    format("{}/hotspot", man_opt.as_ref().unwrap().out_dir.as_str())
                }
            } else {
                String::new()
            };
            let tmp_base = if is_manifest {
                mkdir_p(&hs_out_dir);
                format("{}/sc_hotspot_{}.bin", hs_out_dir.as_str(), pid)
            } else {
                format("{}/sc_hotspot_{}.bin", tdir.as_str(), pid)
            };
            let tmp_bin = bsys::exe_name(&tmp_base, co.target);
            let tmp_prof = format("{}/sc_hotspot_{}.prof", tdir.as_str(), pid);
            let tmp_log = format("{}/sc_hotspot_{}.log", tdir.as_str(), pid);
            defer {
                let _ = fs::unlink(&tmp_bin);
                let _ = fs::unlink(&tmp_prof);
                let _ = fs::unlink(&tmp_log);
            }
            let _ = fs::unlink(&tmp_prof);
            let cg_on_prof = if use_sampling {
                co.cg_on | bman::CG_SAMPLE_PROFILE
            } else {
                co.cg_on | bman::CG_BLOCK_COUNTS
            };

            let build_rc = if is_manifest {
                let mut man = man_opt.unwrap();
                let saved_out = man.out_dir.clone();
                let mut saved_opt = Vector::<i32>::with_capacity(man.profiles.len());
                let mut saved_on = Vector::<u64>::with_capacity(man.profiles.len());
                let mut saved_off = Vector::<u64>::with_capacity(man.profiles.len());
                for pi in 0..man.profiles.len() {
                    saved_opt.push(man.profiles[pi].opt);
                    saved_on.push(man.profiles[pi].cg_on);
                    saved_off.push(man.profiles[pi].cg_off);
                }
                man.override_profiles(co.opt, cg_on_prof, co.cg_off);
                man.out_dir = hs_out_dir.clone();
                let cx = bsys::BuildCtx {
                    jobs: jobs,
                    std_dir: std_dir,
                    ce_steps: ce_steps,
                    ce_mem: ce_mem,
                    target: co.target,
                    bootstrap_tags: co.bootstrap_tags,
                    lint: false,
                    transpiler: "",
                    target_features: co.target_features.as_str(),
                    simd_width: co.simd_width,
                    simd_dispatch: co.simd_dispatch.as_str(),
                    sysroot: bo.sysroot,
                    opt_report: "",
                    layout_report: "",
                    emit_dts: "",
                };
                let rc = bsys::manifest_build(&man, eff_profile, &tmp_bin, bo.bin_sel, &cx);
                man.out_dir = saved_out;
                for pi in 0..man.profiles.len() {
                    man.profiles[pi].opt = saved_opt[pi];
                    man.profiles[pi].cg_on = saved_on[pi];
                    man.profiles[pi].cg_off = saved_off[pi];
                }
                man_opt = Some(man);
                rc
            } else {
                let topts0 = TestOpts {
                    enabled: false,
                    jobs: 0,
                    no_fork: false,
                    quiet: false,
                    filter: null,
                    filter_file: null,
                    shard: 0,
                    shards: 0,
                    timeout: -1,
                    durations: null,
                    record: false,
                    record_to: null,
                    no_run: false,
                    no_build: false,
                };
                let so = script::ScriptOpts {
                    path: file,
                    std_dir: std_dir,
                    ce_steps: co.ce_steps,
                    ce_mem: co.ce_mem,
                    topts: &topts0,
                    out_bin: tmp_bin.as_str(),
                    target: co.target,
                    arch: co.arch,
                    features: closed_feats,
                    simd_width: co.simd_width,
                    simd_dispatch: co.simd_dispatch.as_str(),
                    bootstrap_tags: co.bootstrap_tags,
                    lint: false,
                    jobs: jobs,
                    out_dir: bo.out_dir,
                    sysroot: bo.sysroot,
                    profile: eff_profile,
                    opt: co.opt,
                    cg_on: cg_on_prof,
                    cg_off: co.cg_off,
                    lir_out: null,
                    opt_report: "",
                    layout_report: "",
                    emit_dts: "",
                    no_trusted_code: &co.no_trusted_code,
                    forbid_capabilities: &co.forbid_capabilities,
                };
                script::run_script(&so)
            };
            if build_rc != 0 {
                eprintln("hotspot: instrumented build failed (exit {})", build_rc);
                return build_rc;
            }

            // Execute profiled binary with either SC_SAMPLE_PROFILE or SC_BLOCK_PROFILE.
            let prev_prof = stdlib::get_env(
                if use_sampling {
                    "SC_SAMPLE_PROFILE"
                } else {
                    "SC_BLOCK_PROFILE"
                },
            );
            let prev_hz = if use_sampling {
                stdlib::get_env("SC_SAMPLE_HZ")
            } else {
                Option::<String>::None
            };
            if use_sampling {
                let _ = unsafe env::set("SC_SAMPLE_PROFILE", &tmp_prof);
                let hz_s = format("{}", sample_hz);
                let _ = unsafe env::set("SC_SAMPLE_HZ", &hz_s);
            } else {
                let _ = unsafe env::set("SC_BLOCK_PROFILE", &tmp_prof);
            }
            defer {
                let var = if use_sampling {
                    "SC_SAMPLE_PROFILE"
                } else {
                    "SC_BLOCK_PROFILE"
                };
                switch prev_prof {
                    Some(v) => {
                        let _ = unsafe env::set(var, &v);
                    },
                    None => {
                        let _ = unsafe env::unset(var);
                    },
                }
                if use_sampling {
                    switch prev_hz {
                        Some(v) => {
                            let _ = unsafe env::set("SC_SAMPLE_HZ", &v);
                        },
                        None => {
                            let _ = unsafe env::unset("SC_SAMPLE_HZ");
                        },
                    }
                }
            }
            let mut argv_run = Vector::<String>::with_capacity(1 + run_args.len());
            argv_run.push(tmp_bin.clone());
            for ai in 0..run_args.len() {
                argv_run.push(run_args.at(ai).clone());
            }
            let log_path = if json {
                tmp_log.as_str()
            } else {
                ""
            };
            child_rc = exec_args(&argv_run, log_path);
            if child_rc != 0 {
                eprintln("hotspot: profiled binary exited with code {}", child_rc);
            }
            if use_sampling {
                bin_syms = hotspot::load_binary_symbols(&tmp_bin);
            }
            if let Some(txt) = loader::read_file(&tmp_prof) {
                prof_text = txt;
                has_rt = true;
                prof_source = "live";
            } else {
                eprintln(
                    "hotspot: warning: profiled binary produced no {} profile; showing static analysis only",
                    if use_sampling {
                        "sample"
                    } else {
                        "block"
                    },
                );
            }
        }
    }

    // Phase 2: Frontend, borrowck, prover, and post-optimization LIR analysis at `eff_profile`.
    loader::set_load_target(co.arch, closed_feats);
    loader::set_load_jobs(jobs);
    let root_dir = loader::dirname_of(&root_file);
    let mut p = loader::package_new(root_dir, &alt_dir, std_dir);
    p.arch = co.arch;
    p.features = closed_feats;
    p.simd_width = pick(simd_w != 0, simd_w, 256);
    p.simd_dispatch = simd_disp.clone();
    p.prove_dir = ocache::prove_dir();
    if is_manifest {
        let mut man = man_opt.unwrap();
        man.override_profiles(co.opt, co.cg_on, co.cg_off);
        bsys::apply_profile(&man, eff_profile, &mut p);
        p.profile = String::from_str(eff_profile);
        p.profiles = bsys::profile_names(&man);
        man_opt = Some(man);
    } else {
        let mut bi = bman::builtins_only();
        bi.override_profiles(co.opt, co.cg_on, co.cg_off);
        bsys::apply_profile(&bi, eff_profile, &mut p);
        p.profile = String::from_str(eff_profile);
        p.profiles = bsys::profile_names(&bi);
    }
    p.bootstrap = co.bootstrap_tags;
    let mut cirv = iri::interp_master((&mut p) as *mut loader::Package, ce_steps, ce_mem);
    let cdir = ocache::prelude_dir();
    if prelude_stage(&mut p, &mut cirv, std_dir, &root_file, co.target, jobs, &cdir) {
        if is_manifest {
            let mref = man_opt.as_ref().unwrap();
            p.std_internals = mref.std_internals;
            p.prove_steps = mref.prove_steps;
            p.lib_build = mref.lib_name.len() != 0 && root_file.as_str() == mref.lib_root.as_str();
            p.lib_exports_c = p.lib_build && mref.lib_exports_c;
        }
        p.load_user(&root_file, std_dir, co.target);
    }
    loader::set_load_jobs(1);
    if !p.ok {
        if jobs != 1 {
            prt::shutdown();
        }
        return 1;
    }
    p.jobs = jobs;
    p.cir = &mut cirv;
    let mut rep = hotspot::HotspotReport::empty();
    if !analyze_package_hotspot(&mut p, co.target, &prof_text, has_rt, include_std, &bin_syms, &mut rep) {
        return 1;
    }

    // Phase 3: Render report.
    let hopts = hotspot::HotspotOpts {
        static_only: static_only,
        include_std: include_std,
        include_cold: include_cold,
        json: json,
        suggest_only: suggest_only,
        verbose: verbose,
        sort_by: sort_by,
        top: top,
        top_explicit: top_explicit,
        profile_source: prof_source,
        profile_name: String::from_str(eff_profile),
        opt_level: p.opt,
        child_exit_code: child_rc,
    };
    let rendered = hotspot::render_report(&rep, &hopts);
    if out_path.len() != 0 {
        if !apidiff::write_text_file(out_path, &rendered) {
            eprintln("hotspot: cannot write '{}'", out_path);
            return 1;
        }
    } else {
        print("{}", rendered.as_str());
    }
    return 0;
}

fn api_load_snapshot(target_path: str, co: &CommonOpts, cpu_set: cf::CpuFeatureSet, std_dir: &String, jobs: u32) Option<
    apidiff::ApiSnapshot
> {
    if target_path.ends_with(".json") {
        if let Some(txt) = apidiff::read_text_file(target_path) {
            return apidiff::snapshot_from_json(&txt);
        }
        eprintln("api: cannot read snapshot '{}'", target_path);
        return None;
    }
    let mut lf = cpu_set;
    let mut lerr = String::new();
    if !cf::apply(&co.target_features, co.target, co.arch, true, &mut lf, &mut lerr) {
        eprintln("error: {}", lerr.as_str());
        return None;
    }
    loader::set_load_target(co.arch, cf::close(lf));
    let mut files = Vector::<String>::new();
    let mut nested = Vector::<String>::new();
    let mut root_dir = String::from_str(".");
    let mut alt_dir = String::new();
    if is_dir(target_path) {
        root_dir = String::from_str(target_path);
        let mut src_sub = String::from_str(target_path);
        src_sub.push_str("/src");
        if is_dir(&src_sub) {
            alt_dir = src_sub;
        }
        let mut btoml = String::from_str(target_path);
        btoml.push_str("/build.toml");
        if has_manifest(target_path) {
            if let Some(man) = bman::load(&btoml, co.bootstrap_tags) {
                if man.lib_root.len() != 0 {
                    let mut p2 = String::from_str(target_path);
                    p2.push_byte(b'/');
                    p2.push_string(&man.lib_root);
                    files.push(p2);
                } else if man.root.len() != 0 {
                    let mut p2 = String::from_str(target_path);
                    p2.push_byte(b'/');
                    p2.push_string(&man.root);
                    files.push(p2);
                }
            }
        }
        if files.len() == 0 {
            let _ = spc_collect_in(target_path, "api", &mut files, &mut nested);
        }
    } else {
        files.push(String::from_str(target_path));
        root_dir = String::from_str(loader::dirname_of(target_path));
    }
    if files.len() == 0 {
        eprintln("api: no source files found in '{}'", target_path);
        return None;
    }
    let mut p = load_pkg_files(
        &files,
        files.len() == 1 && !is_dir(target_path),
        &root_dir,
        &alt_dir,
        std_dir.as_str(),
        co,
        lf,
        jobs,
    );
    if !p.ok {
        return None;
    }
    p.jobs = jobs;
    p.platform_filter(co.target);
    return Some(apidiff::extract_package(&p));
}

fn load_pkg_files(
    files: &Vector<String>,
    single: bool,
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    co: &CommonOpts,
    lf: cf::CpuFeatureSet,
    jobs: u32,
) loader::Package {
    let pk = if single {
        loader::set_load_jobs(jobs);
        let f = files.at(0).as_str();
        let mut p0 = loader::package_load_prelude(
            loader::dirname_of(f),
            "",
            std_dir,
            co.target,
            Vector::<String>::new(),
            Vector::<String>::new(),
        );
        p0.arch = co.arch;
        p0.features = cf::close(lf);
        p0.bootstrap = co.bootstrap_tags;
        p0.load_user(f, std_dir, co.target);
        loader::set_load_jobs(1);
        p0
    } else {
        let mut p0 = lint_load_over(
            files,
            root_dir,
            alt_dir,
            std_dir,
            co.target,
            false,
            Vector::<String>::new(),
            Vector::<String>::new(),
            jobs,
        );
        p0.arch = co.arch;
        p0.features = cf::close(lf);
        p0.bootstrap = co.bootstrap_tags;
        p0
    };
    return pk;
}

fn api_run(
    sub: str,
    arg1: str,
    arg2: str,
    out_file: str,
    json: bool,
    fail_on_breaking: bool,
    co: &CommonOpts,
    cpu_set: cf::CpuFeatureSet,
    std_dir: &String,
    jobs: u32,
) i32 {
    defer {
        if jobs != 1 {
            prt::shutdown();
        }
    }
    if sub == "dump" {
        let src = if arg1.len() == 0 {
            "."
        } else {
            arg1
        };
        let so = api_load_snapshot(src, co, cpu_set, std_dir, jobs);
        if so.is_none() {
            return 1;
        }
        let snap = so.unwrap();
        let js = apidiff::snapshot_to_json(&snap);
        if out_file.len() != 0 {
            if !apidiff::write_text_file(out_file, &js) {
                eprintln("api: cannot write '{}'", out_file);
                return 1;
            }
        } else {
            print("{}", js.as_str());
        }
        return 0;
    }
    if sub == "diff" {
        if arg1.len() == 0 || arg2.len() == 0 {
            eprintln("usage: super-c api diff <old> <new> [--json] [--fail-on-breaking]");
            return 1;
        }
        let old_o = api_load_snapshot(arg1, co, cpu_set, std_dir, jobs);
        if old_o.is_none() {
            return 1;
        }
        let new_o = api_load_snapshot(arg2, co, cpu_set, std_dir, jobs);
        if new_o.is_none() {
            return 1;
        }
        let old_s = old_o.unwrap();
        let new_s = new_o.unwrap();
        let rep = apidiff::diff_snapshots(&old_s, &new_s);
        apidiff::print_diff(&rep, json);
        if fail_on_breaking && rep.bump == apidiff::BUMP_MAJOR {
            return 1;
        }
        return 0;
    }
    eprintln("usage: super-c api <dump [<path>] [-o <file>] | diff <old> <new> [--json] [--fail-on-breaking]>");
    return 1;
}

// `super-c lir <file.lir>`: parse, verify, optionally check axioms, optimize, and emit LIR text or object.
fn run_lir(
    file: str,
    out_path: str,
    co: &CommonOpts,
    jobs: u32,
    emit_lir: bool,
    verify_only: bool,
    check_axioms: bool,
    whole_program: bool,
    pic: bool,
) i32 {
    let text = switch loader::read_file(file) {
        Some(t) => t,
        None => {
            eprintln("error: cannot read '{}'", file);
            return 1;
        },
    };
    let mut prog = switch alir::Program::parse(&text) {
        Ok(p) => p,
        Err(e) => {
            eprintln("error: {}", e.message.as_str());
            return 1;
        },
    };
    if let Err(e) = prog.verify() {
        eprintln("error: {}", e.message.as_str());
        return 1;
    }
    if verify_only {
        return 0;
    }
    if check_axioms {
        if let Err(e) = prog.check_axioms() {
            eprintln("error: {}", e.message.as_str());
            return 1;
        }
    }
    let os_name = tgt::os(co.target).name;
    let isa_name = tgt::isa(co.arch).name;
    let opt_level = if co.opt == bman::OPT_NONE {
        0
    } else {
        co.opt
    };
    let mut opts = alir::OptOptions::for_target(os_name, isa_name, opt_level);
    opts.cpu = co.target_cpu.clone();
    opts.features = co.target_features.clone();
    opts.pic = pic;
    opts.whole_program = whole_program;
    opts.jobs = if jobs != 0 {
        jobs
    } else {
        1u32
    };
    opts.cg_on = co.cg_on;
    opts.cg_off = co.cg_off;
    if let Err(e) = prog.optimize(&opts) {
        eprintln("error: {}", e.message.as_str());
        return 1;
    }
    if emit_lir {
        let out = prog.text();
        if out_path.len() == 0 {
            print("{}", out.as_str());
            return 0;
        }
        let mut f = switch fs::open(
            out_path,
            fs::OpenOptions { write: true, create: true, truncate: true, mode: 0o644 },
        ) {
            Ok(fh) => fh,
            Err(e) => {
                eprintln("error: cannot write '{}': {}", out_path, e);
                return 1;
            },
        };
        if let Err(e) = f.write_all(unsafe Slice::<u8> { ptr: out.as_ptr(), len: out.len() }) {
            let _ = f.close();
            eprintln("error: cannot write '{}': {}", out_path, e);
            return 1;
        }
        let _ = f.close();
        return 0;
    }
    let obj = switch prog.object(os_name, isa_name) {
        Ok(bs) => bs,
        Err(e) => {
            eprintln("error: {}", e.message.as_str());
            return 1;
        },
    };
    let dst = if out_path.len() != 0 {
        String::from_str(out_path)
    } else if file.ends_with(".lir") {
        format("{}.o", file.slice(0, file.len() - 4))
    } else {
        format("{}.o", file)
    };
    let mut f = switch fs::open(&dst, fs::OpenOptions { write: true, create: true, truncate: true, mode: 0o644 }) {
        Ok(fh) => fh,
        Err(e) => {
            eprintln("error: cannot write '{}': {}", dst.as_str(), e);
            return 1;
        },
    };
    if let Err(e) = f.write_all(&obj) {
        let _ = f.close();
        eprintln("error: cannot write '{}': {}", dst.as_str(), e);
        return 1;
    }
    let _ = f.close();
    return 0;
}

// CLI mode: `super-c <subcommand> <flags|args...>`; the subcommand is always the first argument;
// a non-keyword first argument means MODE_DEFAULT (the transpile form).
// Declaration order is bman::subcommand_index order, shifted by one for MODE_DEFAULT.
enum Mode {
    MODE_DEFAULT, // `super-c <root> --emit-sub=SUB ...`: the transpile form a build engine's `--transpiler` runs
    MODE_BUILD, // `super-c build [<root.spc>] [-o out]`: emit + link a program (or build.toml)
    MODE_RELEASE, // `super-c release [<root.spc>] [-o out]`: emit + link a release profile program (or build.toml)
    MODE_FMT, // `super-c fmt [--check] [<path>...| -]` (no path: the whole project)
    MODE_LINT, // `super-c lint [--fix] [--const] [--proofs] [<path>...]` (no path: the whole project)
    MODE_COMMAND, // `super-c command <name>`: run a build.toml [command.NAME]
    MODE_RUN, // `super-c run [--profile=P]`: build the project, then execute its binary (cargo run)
    MODE_CLEAN, // `super-c clean [--full]`: sweep the global cache and build.toml outputs, or remove build/
    MODE_TEST, // `super-c test`: tests/ by convention
    MODE_BENCH, // `super-c bench`: a generated runner over bench/'s `pub @bench` fns
    MODE_LSP, // `super-c lsp`: language server over stdio
    MODE_NEW, // `super-c new <name>`: scaffold a project directory (cargo new)
    MODE_INIT, // `super-c init`: scaffold a project in the current directory (cargo init)
    MODE_VENDOR, // `super-c vendor <git-url|dir> [name]`: copy a dependency into vendor/
    MODE_BINDGEN, // `super-c bindgen <header.h>`: C header -> an `extern "C"` module
    MODE_TOOL_SERVER, // `super-c tool-server --stdio|--socket=P`: the compiler API's process protocol
    MODE_UPDATE, // `super-c update`: download the latest release for this host and replace the binary
    MODE_AUDIT, // `super-c audit [--std] [--json] [<path>...]`: TCB audit report
    MODE_API, // `super-c api dump|diff ...`: public API snapshot and contract-aware semver diff
    MODE_HOTSPOT, // `super-c hotspot [<file>] [--static] [--profile-file=P] [--top=N] [--std] [--json] [-- <args>...]`
    MODE_LIR, // `super-c lir <input.lir> [options]`: verify, optimize, check axioms, and compile LIR
    MODE_DOC, // `super-c doc [<path>...] [options]`: generate docs site, run doc-tests, or audit/strip comments
}

const fn subcommand(arg: str) Mode {
    return (bman::subcommand_index(arg) + 1) as Mode;
}

// Flags accepted by every compiling mode.
struct CommonOpts {
    pub(package) ce_steps: u32, // --const-eval-steps=N
    pub(package) ce_mem: u64, // --const-eval-memory=BYTES[K|M|G]
    pub(package) target: i32, // --target=windows|macos|linux|ios|android|wasm: @platform gate (default: host)
    pub(package) arch: i32, // --arch=x86_64|aarch64|wasm32: @arch gate (default: the host's instruction set)
    pub(package) bootstrap_tags: bool, // --bootstrap-tags: accept unknown @attributes and std intrinsics (build across a new tag)
    pub(package) lint: bool, // on by default; --no-lint disables (unused vars/params/items, casts, unsafe)
    pub(package) bad: bool, // malformed argument list: print usage and exit 1
    pub(package) rejected: String, // the first argument the command does not take, named before the usage
    pub(package) target_features: String, // --target-feature=+a,-b (repeated flags join in order)
    pub(package) target_cpu: String, // --target-cpu=L: an x86-64 level before every feature list (the last flag wins)
    pub(package) simd_width: u32, // --simd-width=256|512 (0: the manifest's)
    pub(package) simd_dispatch: String, // --simd-dispatch=off|<x86-64 levels> (empty: the manifest's)
    pub(package) opt: i32, // -O0..-O3, -Os, -Oz over the profile's opt-level (OPT_NONE: the profile's)
    pub(package) cg_on: u64, // -f<flag>: the code-generation flags (bman::CG_*) set over the profile's
    pub(package) cg_off: u64, // -fno-<flag>: the ones cleared
    pub(package) no_trusted_code: Vector<String>, // --no-trusted-code=<pkg> (repeatable)
    pub(package) forbid_capabilities: Vector<String>, // --forbid-capabilities=<pkg>=cap1,cap2 (repeatable)
    pub(package) diag_json: bool, // --diagnostics-json[=PATH]
    pub(package) diag_json_path: String, // empty = stderr, else file path
}

extend CommonOpts {
    fn reject(self: &mut Self, arg: str) {
        if self.rejected.len() == 0 {
            self.rejected.push_str(arg);
        }
        self.bad = true;
    }

    fn common_flag(self: &mut Self, arg: str) bool {
        if arg.starts_with("--const-eval-steps=") {
            let v = tctl::parse_size(arg[19..]).unwrap_or(0);
            if v == 0 || v > 4294967295u64 {
                self.bad = true;
            } else {
                self.ce_steps = v as u32;
            }
        } else if arg.starts_with("--const-eval-memory=") {
            self.ce_mem = tctl::parse_size(arg[20..]).unwrap_or(0);
            if self.ce_mem == 0 {
                self.bad = true;
            }
        } else if arg.starts_with("--target=") {
            let t = tgt::axis_index(arg[9..], false);
            if t < 0 {
                self.bad = true;
            } else {
                self.target = t;
                // A system with one usual instruction set picks it; another one keeps the host's, or takes
                // its first one where the host's is not one of its (a wasm-hosted compiler for Windows).
                let d = tgt::os(t).isa_default;
                if d >= 0 {
                    self.arch = d;
                } else if tgt::target_of(t, self.arch).is_none() {
                    for i in 0..tgt::axis_names(true).len() as i32 {
                        if tgt::target_of(t, i).is_some() {
                            self.arch = i;
                            break;
                        }
                    }
                }
            }
        } else if arg.starts_with("--arch=") {
            let a2 = tgt::axis_index(arg[7..], true);
            if a2 < 0 {
                self.bad = true;
            } else {
                self.arch = a2;
            }
        } else if arg.starts_with("--target-feature=") {
            if self.target_features.len() != 0 {
                self.target_features.push_byte(b',');
            }
            self.target_features.push_str(arg[17..]);
        } else if arg.starts_with("--target-cpu=") {
            self.target_cpu = String::from_str(arg[13..]);
        } else if arg.starts_with("-march=") {
            self.target_cpu = String::from_str(arg[7..]);
        } else if arg.starts_with("-mcpu=") {
            self.target_cpu = String::from_str(arg[6..]);
        } else if arg.starts_with("--simd-width=") {
            self.simd_width = pick(arg[13..] == "512", 512u32, pick(arg[13..] == "256", 256u32, 0));
            self.bad = self.bad || self.simd_width == 0;
        } else if arg.starts_with("--simd-dispatch=") {
            self.simd_dispatch = String::from_str(arg[16..]);
            let mut e9 = String::new();
            if !cf::dispatch_ok(arg[16..], &mut e9) {
                eprintln("error: {}", e9.as_str());
                self.bad = true;
            }
        } else if arg == "--bootstrap-tags" {
            self.bootstrap_tags = true;
        } else if arg == "--no-lint" {
            self.lint = false;
        } else if arg.starts_with("--no-trusted-code=") {
            let pkg = arg[18..];
            if pkg.len() == 0 {
                self.bad = true;
            } else {
                self.no_trusted_code.push(String::from_str(pkg));
            }
        } else if arg.starts_with("--forbid-capabilities=") {
            let rule = arg[22..];
            if rule.len() == 0 || !rule.contains("=") {
                self.bad = true;
            } else {
                self.forbid_capabilities.push(String::from_str(rule));
            }
        } else if arg == "--diagnostics-json" {
            self.diag_json = true;
            self.diag_json_path = String::new();
        } else if arg.starts_with("--diagnostics-json=") {
            self.diag_json = true;
            let p = arg[19..];
            if p == "-" {
                self.diag_json_path = String::new();
            } else {
                self.diag_json_path = String::from_str(p);
            }
        } else if bman::opt_flag(arg) != bman::OPT_NONE {
            self.opt = bman::opt_flag(arg);
        } else if !bman::cg_flag(arg, &mut self.cg_on, &mut self.cg_off) {
            return false;
        }
        return true;
    }
}

// build.toml engine flags, shared by build/run/test/bench (`clean` takes only --out-dir and --full).
struct BuildOpts<'a> {
    pub(package) profile: str<'a>, // --profile=NAME (default: manifest default-profile)
    pub(package) out_dir: str<'a>, // --out-dir=PATH: override the manifest's out-dir
    pub(package) sysroot: str<'a>, // --sysroot=DIR: the target's C library tree (default: discovered)
    pub(package) jobs: u32, // --jobs=N (0 = manifest / core count)
    pub(package) bin_sel: str<'a>, // --bin=NAME: build/run only that binary target
    pub(package) lib_sel: bool, // --lib: build only the [lib] target
}

extend<'a> BuildOpts<'a> {
    const fn build_flag(self: &mut Self, co: &mut CommonOpts, arg: str<'a>) bool {
        if arg.starts_with("--profile=") {
            self.profile = arg[10..];
        } else if arg.starts_with("--out-dir=") {
            self.out_dir = arg[10..];
        } else if arg.starts_with("--sysroot=") {
            self.sysroot = arg[10..];
        } else if arg.starts_with("--bin=") {
            self.bin_sel = arg[6..];
        } else if arg == "--lib" {
            self.lib_sel = true;
        } else if arg.starts_with("--jobs=") {
            let v = arg[7..].parse_i32().unwrap_or(0);
            if v < 1 {
                co.bad = true;
            } else {
                self.jobs = v as u32;
            }
        } else {
            return false;
        }
        return true;
    }
}

fn canon_cwd() String {
    return fs::realpath(".").unwrap_or(String::from_str("."));
}

// Cargo-style manifest discovery: when the cwd has no build.toml, walk toward the filesystem root and
// chdir to the nearest directory that has one. A miss changes nothing: the caller reports it.
fn chdir_to_manifest() {
    if let Some(dir) = nearest_manifest() {
        let _ = process::set_current_dir(&dir);
    }
}

// The nearest directory at or above the cwd that holds a build.toml ("." for the cwd), or None.
fn nearest_manifest() Option<String> {
    let probe = stdio::fopen("build.toml", "rb");
    if probe != null {
        unsafe stdio::fclose(probe);
        return Some(String::from_str("."));
    }
    let cwd = canon_cwd();
    let mut end = cwd.len();
    while end > 1 {
        while end > 1 && cwd.as_str()[end - 1] != b'/' {
            end = end - 1;
        }
        if end <= 1 {
            break;
        }
        // Drop the trailing '/'.
        end = end - 1;
        let dir = String::from_str(cwd.as_str().slice(0, end));
        let mut man = dir.clone();
        man.push_str("/build.toml");
        let f = stdio::fopen(&man, "rb");
        if f != null {
            unsafe stdio::fclose(f);
            return Some(dir);
        }
    }
    return None;
}

// The command-line usage, written to `out`.
fn print_usage(out: *mut stdio::FILE) {
    unsafe stdio::fputs(
        M"(super-c — a systems language that compiles to native code and to readable C

USAGE:
    super-c <command> [options]

COMMANDS:
    build   [<dir/file>]   compile and link a binary (uses build.toml if no file; --emit-c: its C)
    release [<dir/file>]   like build, with the release profile (opt-level 3, stripped)
    run                    build the project and run its binary
    test [<file>]          build and run the test suite (tests/ by convention), or a file's @test functions
    bench                  build and run the benchmarks (bench/ by convention)
    command <name>         run a [command.NAME] from build.toml
    clean [--full]         sweep the global cache and build/ (--full: delete build/ instead)
    fmt  [<path>...]       format source in place (or verify with --check)
    lint [<path>...]       report lint warnings (apply fixes with --fix)
    lsp                    run the language server over stdio
    new <name>             scaffold a new project directory
    init                   scaffold a project in the current directory
    vendor <src> [name]    copy a git repository or a local folder into vendor/<name>
    bindgen <path>...      generate extern "C" modules from C headers (a directory recurses)
    tool-server            serve the compiler API to tools over --stdio or --socket=PATH
    update [--check]       download the latest release for this platform and replace this binary
    audit [<path>...]      list every trusted-code site (unsafe, extern, @trusted, asm, static mut)
    api dump|diff ...      dump public API snapshot or diff two snapshots/sources with semver rules
    hotspot [<file>]       post-opt complexity & native CPU sampler (default: --profile=release;
                           --sample[=HZ], --block-counts, --static, --sort=self|incl|calls, --suggest, --cold, -o <path>)
    lir <file.lir>         verify, optimize, check axioms, or compile a LIR file to an object/LIR
    doc [<path>...]        generate static HTML/Markdown docs (--test: doc-tests; --check: verify links;
                           --inventory/--excuses/--strip: comment audit and stripping)

OPTIONS:
    -h, --help             print this usage and exit
    -o <path>              output binary path (build/release with a file)
    --profile=P            build profile: debug|release|bench|test, or a custom one
    --out-dir=D            output directory (default: build)
    --jobs=N               workers: the compiler's own threads and the jobserver nested builds share
                           (default: build.toml `jobs`, else one per core)
    --bin=NAME             build/run only that binary target
    --transpiler=CMD       build/release: run CMD (words, no shell) as the transpile step
    --emit-c               build/release: write the program's C (its units in `__units`, the flags of
                           their compile and link in `__cflags` and `__ldflags`) and nothing more
    --opt-report[=PATH]    build/release: write JSONL optimization report (vectorization, inlining,
                           bounds checks) to PATH (default or `-`: stderr); does not change bytes
    --layout-report[=PATH] build/release: write JSONL struct layout report (size, alignment, holes,
                           64B/128B cache lines) to PATH (default or `-`: stderr); does not change bytes
    --emit-dts[=PATH]      build/release: write TypeScript `.d.ts` declarations for Wasm exports
                           (default: `<artifact>.d.ts`; `-`: stdout); does not change bytes
    --lib                  build only the [lib] target
    --link=NAME            bindgen: library the generated bindings link against
    --header=SPELLING      bindgen: how the generated module spells the #include
    -I <dir>               bindgen: header search path
    --from=PART            bindgen: also take declarations from headers whose path contains PART
    --cflag=F              bindgen: C flag for the target's C environment: -std=, -D, -U, -f[un]signed-char (repeatable)
    --sysroot=DIR          the target's C library tree: headers and libraries (default: discovered)
    --target=T             target: windows|macos|linux|ios|android|wasm
    --arch=A               instruction set: x86_64|aarch64|wasm32 (default: the target's)
    --target-feature=L     CPU features: +name enables, -name disables (wasm32: simd128, relaxed-simd)
    --target-cpu=C         CPU level whose features come first: native, or x86-64, x86-64-v2[+], x86-64-v3[+], x86-64-v4[+]
    -march=C, -mcpu=C      the same as --target-cpu=C
    --simd-width=W         vector width the planner prefers on AVX-512: 256 (default) or 512
    --simd-dispatch=L      x86_64: override run-time copies' levels L (comma-separated x86-64-v2..v4+;
                           default x86-64-v2,x86-64-v3,x86-64-v4+ at opt-level 2+), or off
    -O0 .. -O3, -Os, -Oz   optimization level, over the profile's opt-level
    -f<flag>, -fno-<flag>  code generation, over the level's defaults and the profile's keys:
                           omit-frame-pointer, inline, inline-functions, unroll-loops, unswitch-loops,
                           version-loops-for-bounds, stack-protector, stack-protector-strong,
                           stack-protector-all, fast-math, associative-math, reciprocal-math,
                           finite-math-only, signed-zeros, fp-contract=fast (-ffp-contract=off),
                           function-sections, data-sections, vectorize, strict-aliasing, plt (-fno-plt),
                           block-counts (native: write each function's block executions at exit to
                           $SC_BLOCK_COUNTS, `%p` the process id), branch-hint-check (native: write
                           likely()/unlikely() hit/miss counts at exit to $SC_BRANCH_HINTS),
                           sample-profile (native: in-process CPU sampler writing stacks at exit to
                           $SC_SAMPLE_PROFILE)
    --const-eval-steps=N   compile-time evaluation step budget
    --const-eval-memory=B  compile-time evaluation memory budget (B, or NK/NM/NG)
    --no-lint              disable the on-by-default lints during a build
    --no-trusted-code=PKG  forbid trusted code inside vendored package PKG (or `*` / `project`, repeatable)
    --forbid-capabilities=PKG=CAPS  forbid OS/FFI capabilities (fs,net,process,env,dylib,vm,signal,numa,platform,ffi,all) in PKG
    --diagnostics-json[=F] emit diagnostics as JSONL (to stderr, or to file F)
    --std                  audit: include std and ffi trusted sites in the listing
    --json                 audit: emit structured JSON output
    --check                fmt: report unformatted files, write nothing; update: check for a newer release without installing
    -s, --simplify         fmt: first remove the turbofish lists and `let` annotations a body does
                           not need (checked: every expression keeps its type)
    --fix                  lint: apply machine-applicable fixes and re-lint
    --const                lint: also flag functions that could be 'const fn'
    --proofs               lint: also prove the contracts and flag the costly asserts whose rewrite
                           as a lemma proves the file in fewer steps (each rewrite proved);
                           with --fix, remove the proof steps no proof needs
    --docs                 lint: enforce module headers, `///` placement on pub/private items, and intra-doc links
    --no-run               test, bench: build the test or bench binary but do not run it
    --no-build             test: run the previously built test binary without rebuilding
    --dir=D                vendor: project root vendored into (default: the current directory)
    --ref=R                vendor: branch, tag or commit to pin (git sources)
    --force                vendor: replace an existing vendor/<name>
    --filter=S             test, bench: run only tests or benchmarks whose name contains S (the
                           test and bench subcommands also build only the files that hold them)
    --test-filter-file=F   test: run only tests named (or matching a module:: prefix) in file F
    --against=FILE         bench: compare results against a baseline JSON/JSONL file and print deltas
    --test-shard=K/N       run shard K of N (one-based, balanced by the durations file)
    --test-jobs=N          bound the test process pool (default: one per core)
    --test-timeout=S       fail a test that runs longer than S seconds (default 90, 0: none)
    --test-record-durations[=F]  test: merge each test's time into F, else into the durations file
    --test-durations=F     test: the durations file that balances --test-shard and that
                           --test-record-durations writes (default: tests/durations.tsv)
    --test-no-fork         run tests in-process (for a debugger)
    --quiet                test: print only the failures, the tally and the slowest tests
)".ptr() as *const char,
        out,
    );
}

/// What a compiler built with a project's analyzers (`[tools]` in build.toml) runs after `super-c lint` of the
/// whole project: the analyzers over the project in the working directory, given the std directory; the
/// exit status (0: no finding).
pub(package) type LintTools = fn(str) i32;

fn main(argv: Vector<str>) i32 {
    let mut notify = false;
    if argv.len() >= 2 {
        let m = subcommand(argv[1]);
        notify = m != Mode::MODE_DEFAULT && m != Mode::MODE_LSP && m != Mode::MODE_TOOL_SERVER && m != Mode::MODE_UPDATE && m != Mode::MODE_FMT;
        for k in 1..argv.len() {
            if argv[k] == "--help" || argv[k] == "-h" {
                notify = false;
                break;
            }
        }
    }
    let rc = run(argv, Option::<LintTools>::None);
    if rc == 0 && notify {
        bupd::maybe_notify_update();
    }
    return rc;
}

/// The compiler's command line `argv`, with the analyzers `tools` a project's tool compiler adds.
pub(package) fn run(argv: Vector<str>, tools: Option<LintTools>) i32 {
    unsafe shim::sc_trace_install();
    let argc = argv.len();
    if argc > 0 {
        // Each element views its NUL-terminated argv string, which lives as long as the process.
        unsafe shim::sc_set_argv0(argv[0].ptr() as *const char);
    }
    let mut file = "";
    let mut out_bin = ""; // set by the `build` subcommand (via -o, or defaulted)
    let mut proj_dir = ""; // `build <dir>`, `release <dir>`: the project of that directory
    let mut out_abs = String::new(); // a relative -o of `build <dir>`, from the caller's directory
    let mut opt_report = ""; // build/release: --opt-report[=PATH] (`"-"`: stderr)
    let mut opt_report_abs = String::new();
    let opt_report_env = stdlib::get_env("SC_OPT_REPORT").unwrap_or(String::new());
    let mut layout_report = ""; // build/release: --layout-report[=PATH] (`"-"`: stderr)
    let mut layout_report_abs = String::new();
    let layout_report_env = stdlib::get_env("SC_LAYOUT_REPORT").unwrap_or(String::new());
    let mut emit_dts = ""; // build/release: --emit-dts[=PATH] (`"*"`: beside artifact, `"-"`: stdout)
    let mut emit_dts_abs = String::new();
    let mut bg_link = ""; // bindgen: --link=NAME, the library the bindings need on the link line
    let mut bg_header = ""; // bindgen: --header=SPELLING, how the emitted module #includes it
    let mut bg_incs = Vector::<String>::new(); // bindgen: -I search paths
    let mut bg_from = Vector::<String>::new(); // bindgen: --from=, extra origin headers to accept
    let mut bg_cflags = Vector::<String>::new(); // bindgen: --cflag=, applied to the target's C environment
    let mut bg_sysroot = ""; // bindgen: --sysroot=DIR, the target's C library tree (empty: discover it)
    let mut ts = pr::Launch { grantable: pr::CAP_ALL, max_frame: 64 << 20, max_workspaces: 8 }; // tool-server: what the launcher allows
    let mut ts_socket = ""; // tool-server: --socket=PATH, else --stdio
    let mut ts_stdio = false; // tool-server: --stdio
    let mut vendor_name = ""; // vendor: optional name override for vendor/<name>
    let mut vendor_dir = "."; // vendor: --dir=, the project root vendored into
    let mut vendor_ref = ""; // vendor: --ref=, the branch, tag or commit pinned for a git source
    let mut vendor_force = false; // vendor: --force, replace an existing vendor/<name>
    let mut update_check = false; // update: --check, check latest release tag without replacing binary
    let mut clean_full = false; // clean: --full, remove the out-dir and emitted trees instead of sweeping
    let mut transpiler = ""; // build/release: --transpiler=CMD, the command that runs the transpile step
    let mut emit_c = false; // build/release: --emit-c, write the program's C and nothing more
    let mut emit_sub = ""; // transpile form: --emit-sub=SUB, the tree an engine's --transpiler writes
    let mut manifest_dir = ""; // transpile form: --manifest-dir=DIR, the project directory
    let mut emit_id: u64 = 0; // transpile form: --emit-id=N, the identity its emit stamp records

    let mode = if argc > 1 {
        subcommand(argv[1])
    } else {
        Mode::MODE_DEFAULT
    };
    let mut fmt_check = false; // fmt --check: report unformatted files, write nothing
    let mut fmt_simplify = false; // fmt -s: remove the turbofish lists and annotations bodies do not need
    let mut lint_fix = false; // lint --fix: apply machine fixes, re-lint to fixpoint
    let mut lint_sc = false; // lint --const: warn on functions the deep CTFE scan proves always evaluable
    let mut lint_proofs = false; // lint --proofs: prove the contracts and warn on the costly proofs
    let mut lint_docs = false; // lint --docs: enforce doc comments, module headers, and intra-doc links
    let mut doc_out: str = "";
    let mut doc_name: str = "";
    let mut doc_std = false;
    let mut doc_private = false;
    let mut doc_markdown = false;
    let mut doc_llms = false;
    let mut doc_check = false;
    let mut doc_test = false;
    let mut doc_inventory = false;
    let mut doc_excuses = false;
    let mut doc_strip = false;
    let mut doc_write = false;
    let mut doc_keep_triple = false;
    let mut doc_keep_header = false;
    let mut audit_std = false; // audit --std: include std and ffi entries in listing
    let mut audit_json = false; // audit --json: structured JSON output
    let mut api_sub: str = ""; // api dump | diff
    let mut api_arg1: str = "";
    let mut api_arg2: str = "";
    let mut api_out: str = "";
    let mut api_json = false;
    let mut api_fail_breaking = false;
    let mut hotspot_static = false; // hotspot --static: static analysis only (no live run)
    let mut hotspot_block_counts = false; // hotspot --block-counts: exact Core IR block counters
    let mut hotspot_sample_flag = false; // hotspot --sample[=HZ]: explicit statistical CPU sampling
    let mut hotspot_sample_hz: u64 = 999;
    let mut hotspot_std = false; // hotspot --std: include std/ffi functions in report
    let mut hotspot_cold = false; // hotspot --cold: include 0-sample/cold suggestions in live mode
    let mut hotspot_json = false; // hotspot --json: structured JSON output
    let mut hotspot_suggest = false; // hotspot --suggest: print only complexity-lowering rewrite suggestions
    let mut hotspot_verbose = false; // hotspot --verbose: print full polynomials and all call edges
    let mut hotspot_sort: u8 = hotspot::SORT_SELF; // hotspot --sort=self|incl|calls
    let mut hotspot_top: usize = 25; // hotspot --top=N (0 = all)
    let mut hotspot_top_explicit = false;
    let mut hotspot_out: str = ""; // hotspot -o <path>: write report to file
    let mut hotspot_prof: str = ""; // hotspot --profile-file=PATH: read existing SC_BLOCK_PROFILE
    let mut hotspot_args = Vector::<String>::new(); // hotspot -- <args>... forwarded to binary
    let mut lir_emit_lir = false; // lir --emit-lir: write LIR text instead of compiling to an object
    let mut lir_verify_only = false; // lir --verify-only: parse and verify only
    let mut lir_check_axioms = false; // lir --check-axioms: lower axioms to runtime traps
    let mut lir_whole_program = false; // lir --whole-program: internalize, prune, and merge functions
    let mut lir_pic = false; // lir --pic: emit position-independent code
    let mut bench_norun = false; // bench --no-run: build the bench binary only
    let mut bench_filter: str = ""; // bench --filter=S: build and run only benchmarks whose name contains S
    let mut bench_against: str = ""; // bench --against=FILE: compare results against a baseline JSON/JSONL file
    let mut extra = Vector::<usize>::new(); // argv indices of extra `fmt`/`lint` paths
    let mut topts = TestOpts {
        enabled: false,
        jobs: 0,
        no_fork: false,
        quiet: false,
        filter: null,
        filter_file: null,
        shard: 0,
        shards: 0,
        timeout: -1,
        durations: null,
        record: false,
        record_to: null,
        no_run: false,
        no_build: false,
    };
    let mut co = CommonOpts {
        ce_steps: 0,
        ce_mem: 0,
        target: unsafe shim::sc_host_platform(),
        arch: unsafe shim::sc_host_arch(),
        bootstrap_tags: false,
        lint: true,
        bad: false,
        opt: bman::OPT_NONE,
    };
    let mut bo = BuildOpts { profile: "", out_dir: "", sysroot: "", jobs: 0, bin_sel: "", lib_sel: false };

    let mut i: usize = if mode == Mode::MODE_DEFAULT {
        1usize
    } else {
        2usize
    };
    switch mode {
        MODE_DEFAULT => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg.starts_with("--emit-sub=") {
                    emit_sub = arg[11..];
                } else if arg == "--emit-c" {
                    emit_c = true;
                } else if arg.starts_with("--manifest-dir=") {
                    manifest_dir = arg[15..];
                } else if arg.starts_with("--emit-id=") {
                    emit_id = arg[10..].parse_u64().unwrap_or(0);
                    co.bad = co.bad || emit_id == 0;
                } else if arg.starts_with("--profile=") || arg.starts_with("--out-dir=") || arg.starts_with(
                    "--sysroot=",
                ) {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg.starts_with("--") || file.len() != 0 {
                    co.reject(arg);
                } else {
                    file = arg;
                }
                i = i + 1;
            }
            // The transpile form's own flags are meaningless without it.
            if emit_sub.len() == 0 && (manifest_dir.len() != 0 || emit_id != 0 || bo.profile.len() != 0 || bo.out_dir.len() != 0 || emit_c) {
                co.bad = true;
            }
        },
        MODE_BUILD | MODE_RELEASE => {
            while i < argc {
                let arg = argv[i];
                let common = co.common_flag(arg);
                if common || bo.build_flag(&mut co, arg) {} else if arg == "-o" {
                    if i + 1 < argc {
                        i = i + 1;
                        out_bin = argv[i];
                    } else {
                        co.bad = true;
                    }
                } else if arg.starts_with("--transpiler=") && arg.len() > 13 {
                    transpiler = arg[13..];
                } else if arg == "--emit-c" {
                    emit_c = true;
                } else if arg == "--opt-report" {
                    opt_report = "-";
                } else if arg.starts_with("--opt-report=") && arg.len() > 13 {
                    opt_report = arg[13..];
                } else if arg == "--layout-report" {
                    layout_report = "-";
                } else if arg.starts_with("--layout-report=") && arg.len() > 16 {
                    layout_report = arg[16..];
                } else if arg == "--emit-dts" {
                    emit_dts = "*";
                } else if arg.starts_with("--emit-dts=") && arg.len() > 11 {
                    emit_dts = arg[11..];
                } else if arg.starts_with("--") || file.len() != 0 {
                    co.reject(arg);
                } else {
                    file = arg;
                }
                i = i + 1;
            }
            // The transpiler replaces the manifest engine's frontend: a bare build has no engine. The C tree
            // links nothing.
            if transpiler.len() != 0 && file.len() != 0 || emit_c && (out_bin.len() != 0 || bo.lib_sel || bo.bin_sel.len() != 0) {
                co.bad = true;
            }
            if file.len() != 0 && is_dir(file) {
                proj_dir = file;
                file = "";
            }
            if file.len() != 0 && out_bin.len() == 0 && !emit_c {
                out_bin = "a.out";
            }
            if mode == Mode::MODE_RELEASE {
                bo.profile = "release";
            }
        },
        MODE_FMT => {
            while i < argc {
                let arg = argv[i];
                if arg == "--check" {
                    fmt_check = true;
                } else if arg == "-s" || arg == "--simplify" {
                    fmt_simplify = true;
                } else if arg.starts_with("--jobs=") {
                    let v = arg[7..].parse_i32().unwrap_or(0);
                    if v < 1 {
                        co.bad = true;
                    } else {
                        bo.jobs = v as u32;
                    }
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if file.len() == 0 {
                    file = arg;
                } else {
                    // Any number of paths.
                    extra.push(i);
                }
                i = i + 1;
            }
        },
        MODE_LINT => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg == "--fix" {
                    lint_fix = true;
                } else if arg == "--const" {
                    lint_sc = true;
                } else if arg == "--proofs" {
                    lint_proofs = true;
                } else if arg == "--docs" {
                    lint_docs = true;
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if file.len() == 0 {
                    file = arg;
                } else {
                    // Any number of paths.
                    extra.push(i);
                }
                i = i + 1;
            }
        },
        MODE_COMMAND => {
            while i < argc {
                let arg = argv[i];
                let common = co.common_flag(arg);
                if common || bo.build_flag(&mut co, arg) {} else if file.len() == 0 && !arg.starts_with("--") {
                    // The build.toml command name.
                    file = arg;
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            if file.len() == 0 {
                // `command` needs a command name.
                co.bad = true;
            }
        },
        MODE_RUN => {
            while i < argc {
                let arg = argv[i];
                let common = co.common_flag(arg);
                if common || bo.build_flag(&mut co, arg) {} else {
                    // `run` takes only build flags; the binary is the manifest's `bin`.
                    co.reject(arg);
                }
                i = i + 1;
            }
        },
        MODE_CLEAN => {
            while i < argc {
                if argv[i].starts_with("--out-dir=") {
                    bo.out_dir = argv[i][10..];
                } else if argv[i] == "--full" {
                    clean_full = true;
                } else {
                    co.reject(argv[i]);
                }
                i = i + 1;
            }
        },
        MODE_TEST => {
            topts.enabled = true;
            while i < argc {
                let arg = argv[i];
                if !parse_test_flag(arg, &mut topts, &mut co.bad) {
                    let common = co.common_flag(arg);
                    if common || bo.build_flag(&mut co, arg) {} else if !arg.starts_with("-") && file.len() == 0 {
                        // A file's own @test functions instead of the project's suite.
                        file = arg;
                    } else {
                        co.reject(arg);
                    }
                }
                i = i + 1;
            }
            if topts.no_run && topts.no_build || file.len() != 0 && topts.no_build {
                co.bad = true;
            }
        },
        MODE_BENCH => {
            while i < argc {
                let arg = argv[i];
                if arg == "--no-run" {
                    bench_norun = true;
                } else if arg.starts_with("--filter=") {
                    bench_filter = arg[9..];
                } else if arg.starts_with("--against=") && arg.len() > 10 {
                    bench_against = arg[10..];
                } else {
                    let common = co.common_flag(arg);
                    if !common && !bo.build_flag(&mut co, arg) {
                        co.reject(arg);
                    }
                }
                i = i + 1;
            }
        },
        MODE_LSP => {
            while i < argc {
                if argv[i] == "--capabilities" || argv[i] == "--version" {
                    // Handled at dispatch: print the capability/version JSON and exit.
                } else if !co.common_flag(argv[i]) {
                    co.reject(argv[i]);
                }
                i = i + 1;
            }
        },
        MODE_NEW => {
            while i < argc {
                if !argv[i].starts_with("--") && file.len() == 0 {
                    // The project name.
                    file = argv[i];
                } else {
                    co.reject(argv[i]);
                }
                i = i + 1;
            }
            if file.len() == 0 {
                // `new` needs a project name.
                co.bad = true;
            }
        },
        MODE_INIT => {
            if i < argc {
                // `init` scaffolds the current directory, no arguments.
                co.reject(argv[i]);
            }
        },
        MODE_UPDATE => {
            while i < argc {
                let arg = argv[i];
                if arg == "--check" {
                    update_check = true;
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
        },
        MODE_VENDOR => {
            while i < argc {
                let arg = argv[i];
                if arg.starts_with("--dir=") {
                    vendor_dir = arg[6..];
                } else if arg.starts_with("--ref=") {
                    vendor_ref = arg[6..];
                } else if arg == "--force" {
                    vendor_force = true;
                } else if !arg.starts_with("--") && file.len() == 0 {
                    // The source: a git url or a local directory.
                    file = arg;
                } else if !arg.starts_with("--") && vendor_name.len() == 0 {
                    vendor_name = arg;
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            if file.len() == 0 {
                // `vendor` needs a source.
                co.bad = true;
            }
        },
        MODE_TOOL_SERVER => {
            while i < argc {
                let arg = argv[i];
                if arg == "--stdio" {
                    ts_stdio = true;
                } else if arg.starts_with("--socket=") && arg.len() > 9 {
                    ts_socket = arg[9..];
                } else if arg.starts_with("--grant=") {
                    ts.grantable = 0;
                    for name in arg[8..].split(",") {
                        let b = pr::cap_bit(name);
                        if b == 0 && name.len() != 0 {
                            co.reject(arg);
                        }
                        ts.grantable |= b;
                    }
                } else if arg.starts_with("--root=") && arg.len() > 7 {
                    ts.roots.push(String::from_str(arg[7..]));
                } else if arg.starts_with("--max-frame=") {
                    switch arg[12..].parse_u64() {
                        Some(n) if n > 0 => {
                            ts.max_frame = n as usize;
                        },
                        _ => co.reject(arg),
                    }
                } else if arg.starts_with("--max-workspaces=") {
                    switch arg[17..].parse_u64() {
                        Some(n) if n > 0 && n <= 1024 => {
                            ts.max_workspaces = n as usize;
                        },
                        _ => co.reject(arg),
                    }
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            // Exactly one transport.
            co.bad = co.bad || ts_stdio == (ts_socket.len() != 0);
        },
        MODE_BINDGEN => {
            while i < argc {
                let arg = argv[i];
                if arg == "-o" && i + 1 < argc {
                    i = i + 1;
                    out_bin = argv[i];
                } else if arg.starts_with("--link=") {
                    bg_link = arg[7..];
                } else if arg.starts_with("--header=") {
                    bg_header = arg[9..];
                } else if arg.starts_with("--from=") {
                    bg_from.push(String::from_str(arg[7..]));
                } else if arg.starts_with("--cflag=") {
                    bg_cflags.push(String::from_str(arg[8..]));
                } else if arg.starts_with("-I") && arg.len() > 2 {
                    bg_incs.push(String::from_str(arg[2..]));
                } else if arg == "-I" && i + 1 < argc {
                    i = i + 1;
                    bg_incs.push(String::from_str(argv[i]));
                } else if arg.starts_with("--sysroot=") {
                    bg_sysroot = arg[10..];
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg.starts_with("--target=") || arg.starts_with("--arch=") {
                    let _ = co.common_flag(arg);
                } else if !arg.starts_with("-") {
                    // Like fmt/lint: the first path lands in `file`, the rest in `extra`.
                    if file.len() == 0 {
                        file = arg;
                    } else {
                        extra.push(i);
                    }
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            if file.len() == 0 {
                // `bindgen` needs a header or a directory.
                co.bad = true;
            }
        },
        MODE_AUDIT => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg == "--std" {
                    audit_std = true;
                } else if arg == "--json" {
                    audit_json = true;
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if file.len() == 0 {
                    file = arg;
                } else {
                    extra.push(i);
                }
                i = i + 1;
            }
        },
        MODE_API => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg == "--json" {
                    api_json = true;
                } else if arg == "--fail-on-breaking" {
                    api_fail_breaking = true;
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg == "-o" && i + 1 < argc {
                    i = i + 1;
                    api_out = argv[i];
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if api_sub.len() == 0 {
                    api_sub = arg;
                } else if api_arg1.len() == 0 {
                    api_arg1 = arg;
                } else if api_arg2.len() == 0 {
                    api_arg2 = arg;
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            if api_sub.len() == 0 {
                co.bad = true;
            }
        },
        MODE_HOTSPOT => {
            while i < argc {
                let arg = argv[i];
                if arg == "--" {
                    i = i + 1;
                    while i < argc {
                        hotspot_args.push(String::from_str(argv[i]));
                        i = i + 1;
                    }
                    break;
                }
                if co.common_flag(arg) || bo.build_flag(&mut co, arg) {} else if arg == "-o" {
                    if i + 1 < argc {
                        i = i + 1;
                        hotspot_out = argv[i];
                    } else {
                        co.bad = true;
                    }
                } else if arg == "--static" {
                    hotspot_static = true;
                } else if arg == "--block-counts" {
                    hotspot_block_counts = true;
                } else if arg == "--sample" {
                    hotspot_sample_flag = true;
                } else if arg.starts_with("--sample=") {
                    hotspot_sample_flag = true;
                    switch arg.slice(9, arg.len()).parse_u64() {
                        Some(v) => {
                            if v < 10 || v > 10000 {
                                co.bad = true;
                            } else {
                                hotspot_sample_hz = v;
                            }
                        },
                        None => {
                            co.bad = true;
                        },
                    }
                } else if arg == "--std" {
                    hotspot_std = true;
                } else if arg == "--cold" {
                    hotspot_cold = true;
                } else if arg == "--json" {
                    hotspot_json = true;
                } else if arg == "--suggest" {
                    hotspot_suggest = true;
                } else if arg == "--verbose" {
                    hotspot_verbose = true;
                } else if arg.starts_with("--sort=") {
                    let sv = arg.slice(7, arg.len());
                    if sv == "self" {
                        hotspot_sort = hotspot::SORT_SELF;
                    } else if sv == "incl" {
                        hotspot_sort = hotspot::SORT_INCL;
                    } else if sv == "calls" {
                        hotspot_sort = hotspot::SORT_CALLS;
                    } else {
                        co.bad = true;
                    }
                } else if arg.starts_with("--top=") {
                    switch arg.slice(6, arg.len()).parse_u64() {
                        Some(v) => {
                            hotspot_top = v as usize;
                            hotspot_top_explicit = true;
                        },
                        None => {
                            co.bad = true;
                        },
                    }
                } else if arg.starts_with("--profile-file=") {
                    hotspot_prof = arg.slice(15, arg.len());
                    if hotspot_prof.len() == 0 {
                        co.bad = true;
                    }
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if file.len() == 0 {
                    file = arg;
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            if hotspot_sample_flag && hotspot_block_counts {
                co.bad = true;
            }
        },
        MODE_LIR => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg == "-o" {
                    if i + 1 < argc {
                        i = i + 1;
                        out_bin = argv[i];
                    } else {
                        co.bad = true;
                    }
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg == "--emit-lir" {
                    lir_emit_lir = true;
                } else if arg == "--verify-only" {
                    lir_verify_only = true;
                } else if arg == "--check-axioms" {
                    lir_check_axioms = true;
                } else if arg == "--whole-program" {
                    lir_whole_program = true;
                } else if arg == "--pic" {
                    lir_pic = true;
                } else if arg.starts_with("--") || file.len() != 0 {
                    co.reject(arg);
                } else {
                    file = arg;
                }
                i = i + 1;
            }
            if file.len() == 0 {
                co.bad = true;
            }
        },
        MODE_DOC => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg == "-o" && i + 1 < argc {
                    i = i + 1;
                    doc_out = argv[i];
                } else if arg.starts_with("--out-dir=") && arg.len() > 10 {
                    doc_out = arg[10..];
                } else if arg.starts_with("--name=") && arg.len() > 7 {
                    doc_name = arg[7..];
                } else if arg == "--std" {
                    doc_std = true;
                } else if arg == "--private" {
                    doc_private = true;
                } else if arg == "--markdown" {
                    doc_markdown = true;
                } else if arg == "--llms-txt" {
                    doc_llms = true;
                } else if arg == "--check" {
                    doc_check = true;
                } else if arg == "--test" {
                    doc_test = true;
                } else if arg == "--inventory" {
                    doc_inventory = true;
                } else if arg == "--excuses" {
                    doc_excuses = true;
                } else if arg == "--strip" {
                    doc_strip = true;
                } else if arg == "--write" {
                    doc_write = true;
                } else if arg == "--keep-triple" {
                    doc_keep_triple = true;
                } else if arg == "--keep-header" {
                    doc_keep_header = true;
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if file.len() == 0 {
                    file = arg;
                } else {
                    extra.push(i);
                }
                i = i + 1;
            }
        },
    }
    if !topts.enabled && (topts.jobs != 0 || topts.no_fork || topts.filter != null || topts.shards != 0 || topts.durations != null || topts.record) {
        co.bad = true;
    }
    // `--help` or `-h`, before `--`: the usage on stdout, and success.
    for k in 1..argc {
        if argv[k] == "--" {
            break;
        }
        if argv[k] == "--help" || argv[k] == "-h" {
            print_usage(stdio::stdout());
            return 0;
        }
    }
    // `super-c test` records into its suite's `durations.tsv`; a script has no suite directory to hold one.
    if mode == Mode::MODE_TEST && file.len() != 0 && topts.record && topts.record_to == null && topts.durations == null {
        eprintln(
            "error: a script's --test-record-durations needs a file: --test-record-durations=F or --test-durations=F",
        );
        return 1;
    }
    if opt_report.len() == 0 && (mode == Mode::MODE_BUILD || mode == Mode::MODE_RELEASE) && opt_report_env.len() != 0 {
        opt_report = opt_report_env.as_str();
    }
    if opt_report.len() != 0 && opt_report != "-" && !path::is_absolute(opt_report) {
        opt_report_abs = canon_cwd();
        opt_report_abs.push_byte(b'/');
        opt_report_abs.push_str(opt_report);
        opt_report = opt_report_abs.as_str();
    }
    if layout_report.len() == 0 && (mode == Mode::MODE_BUILD || mode == Mode::MODE_RELEASE) && layout_report_env.len() != 0 {
        layout_report = layout_report_env.as_str();
    }
    if layout_report.len() != 0 && layout_report != "-" && !path::is_absolute(layout_report) {
        layout_report_abs = canon_cwd();
        layout_report_abs.push_byte(b'/');
        layout_report_abs.push_str(layout_report);
        layout_report = layout_report_abs.as_str();
    }
    if emit_dts.len() != 0 && emit_dts != "-" && emit_dts != "*" && !path::is_absolute(emit_dts) {
        emit_dts_abs = canon_cwd();
        emit_dts_abs.push_byte(b'/');
        emit_dts_abs.push_str(emit_dts);
        emit_dts = emit_dts_abs.as_str();
    }
    if co.diag_json {
        if co.diag_json_path.len() != 0 && !path::is_absolute(&co.diag_json_path) {
            let mut abs = canon_cwd();
            abs.push_byte(b'/');
            abs.push_string(&co.diag_json_path);
            co.diag_json_path = abs;
        }
        diag::enable_json(&co.diag_json_path);
    }
    // `build <dir>` and `release <dir>`: the project of that directory, as from inside it; a relative -o
    // still names a path from here.
    if proj_dir.len() != 0 {
        if out_bin.len() != 0 && !path::is_absolute(out_bin) {
            out_abs = canon_cwd();
            out_abs.push_byte(b'/');
            out_abs.push_str(out_bin);
            out_bin = out_abs.as_str();
        }
        if process::set_current_dir(proj_dir).is_err() {
            eprintln("error: cannot enter '{}'", proj_dir);
            return 1;
        }
    }
    // `build` with a .spc root is the direct emit+link mode; without one it reads build.toml.
    let manifest_mode = (mode == Mode::MODE_BUILD || mode == Mode::MODE_RELEASE) && file.len() == 0 || mode == Mode::MODE_COMMAND || mode == Mode::MODE_RUN || mode == Mode::MODE_CLEAN || mode == Mode::MODE_TEST && file.len() == 0 || mode == Mode::MODE_BENCH;
    // Cargo-style manifest discovery: a manifest command run from a subdirectory walks up to the
    // nearest build.toml and works from there.
    if manifest_mode {
        chdir_to_manifest();
    }
    // Only a root without a command is not the transpile form.
    if mode == Mode::MODE_DEFAULT && emit_sub.len() == 0 && file.len() != 0 && !co.bad {
        eprintln(
            "error: '{}' needs a command: `super-c build {}` builds it (`--emit-c`: its C tree), `super-c test {}` runs its @test functions",
            file,
            file,
            file,
        );
        return 1;
    }
    // Only the transpile form needs a path of its own: every other mode either reads build.toml, takes an
    // optional file, needs no input at all (lsp), or discovers the project itself (fmt/lint).
    if co.bad || file.len() == 0 && mode == Mode::MODE_DEFAULT {
        if co.rejected.len() != 0 {
            eprintln("error: unexpected argument '{}'", co.rejected);
        }
        print_usage(stdio::stderr());
        return 1;
    }
    // resolve "0 = core count" HERE: the p.jobs != 1 frontier gates need a real number, and a
    // single-threaded host (wasm) must resolve to the serial path.
    let jobs_wanted = if bo.jobs != 0 {
        bo.jobs
    } else {
        bsys::cpu_count()
    };
    // Waiting test parents transfer their slots to nested compilers. One process-tree slot per core keeps
    // independent tests parallel while nested compilers run serially instead of competing for the same cores.
    // WASI has no processes or OS threads, so no jobserver and always run serially.
    let jobs = if PLATFORM == Platform::Wasm {
        1u32
    } else {
        unsafe shim::sc_jobserver_init(jobs_wanted as i32);
        (unsafe shim::sc_jobserver_claim(jobs_wanted as i32)) as u32
    };
    // Fmt/lint take any number of paths; with none, the project discovers itself.
    let mut paths = Vector::<String>::new();
    if mode == Mode::MODE_FMT || mode == Mode::MODE_LINT || mode == Mode::MODE_AUDIT || mode == Mode::MODE_DOC {
        if file.len() == 0 {
            paths = project_paths();
        } else {
            paths.push(String::from_str(file));
            for k in 0..extra.len() {
                paths.push(String::from_str(argv[*extra.at(k)]));
            }
        }
    }
    if mode == Mode::MODE_NEW {
        if is_dir(file) {
            eprintln("new: '{}' already exists", file);
            return 1;
        }
        // The project is named after the directory's last component: `new apps/demo` builds `demo`.
        let mut e = file.len();
        while e > 0 && file[e - 1] == b'/' {
            e = e - 1;
        }
        return bsys::scaffold_project(file, loader::basename_of(file.slice(0, e)));
    }
    if mode == Mode::MODE_VENDOR {
        return bsys::vendor_dep(vendor_dir, file, vendor_name, vendor_ref, vendor_force);
    }
    if mode == Mode::MODE_BINDGEN {
        let mut bg_paths = Vector::<String>::new();
        bg_paths.push(String::from_str(file));
        for k in 0..extra.len() {
            bg_paths.push(String::from_str(argv[*extra.at(k)]));
        }
        let rc = bindgen::run(
            &bg_paths,
            out_bin,
            bg_link,
            bg_header,
            &bg_incs,
            &bg_from,
            &bg_cflags,
            co.target,
            co.arch,
            bg_sysroot,
            jobs,
        );
        return rc;
    }
    if mode == Mode::MODE_INIT {
        let cwd = canon_cwd();
        return bsys::scaffold_project(".", loader::basename_of(&cwd));
    }
    if mode == Mode::MODE_UPDATE {
        if update_check {
            return bupd::run_check();
        }
        return bupd::run_update();
    }
    let arg0: *const char = if argc > 0 {
        argv[0].ptr() as *const char
    } else {
        "super-c".ptr() as *const char
    };
    let std_dir = exe_std_dir(arg0);
    // `--target-cpu` names a level of the build's instruction set.
    let mut cerr = String::new();
    let mut cpu_set = tgt::baseline(co.target, co.arch);
    if !cf::level(&co.target_cpu, co.arch, true, &mut cpu_set, &mut cerr) {
        eprintln("error: {}", cerr.as_str());
        return 1;
    }
    if mode == Mode::MODE_FMT {
        if fmt_simplify {
            if fmt_check {
                eprintln("fmt: '--check' and '-s' do not combine");
                return 1;
            }
            unsafe FMT_SIMPLIFY = true;
            let src = lint_project(&paths, file.len() == 0, &co, &bo, cpu_set, &std_dir, false, false, jobs);
            unsafe FMT_SIMPLIFY = false;
            if src != 0 {
                if jobs != 1 {
                    prt::shutdown();
                }
                return 1;
            }
        }
        return run_fmt_paths(&paths, fmt_check, jobs);
    }
    if mode == Mode::MODE_LINT {
        let whole = file.len() == 0;
        if whole && tools.is_none() && has_manifest(".") && stdlib::getenv("SC_TOOLS_RUN") == null {
            // A project with analyzers lints through its tool compiler, which runs them after.
            let tmo = bman::load("build.toml", co.bootstrap_tags);
            if tmo.is_none() {
                return 1;
            }
            let tm = tmo.unwrap();
            if tm.tools.len() != 0 {
                let tcx = bsys::BuildCtx {
                    jobs: jobs,
                    std_dir: std_dir.as_str(),
                    ce_steps: if co.ce_steps != 0 {
                        co.ce_steps
                    } else {
                        tm.ce_steps
                    },
                    ce_mem: if co.ce_mem != 0 {
                        co.ce_mem
                    } else {
                        tm.ce_mem
                    },
                    target: co.target,
                    bootstrap_tags: co.bootstrap_tags,
                    lint: co.lint,
                    transpiler: "",
                    target_features: co.target_features.as_str(),
                    simd_width: co.simd_width,
                    simd_dispatch: co.simd_dispatch.as_str(),
                    sysroot: "",
                    opt_report: "",
                    layout_report: "",
                    emit_dts: "",
                };
                return bsys::manifest_tools(&tm, &argv, &tcx);
            }
        }
        unsafe LINT_PROOFS = lint_proofs;
        unsafe LINT_DOCS = lint_docs;
        unsafe LINT_NTC = &co.no_trusted_code;
        unsafe LINT_FCAP = &co.forbid_capabilities;
        let rc = lint_project(&paths, whole, &co, &bo, cpu_set, &std_dir, lint_fix, lint_sc, jobs);
        if jobs != 1 {
            prt::shutdown();
        }
        unsafe LINT_NTC = null;
        unsafe LINT_FCAP = null;
        if whole {
            if let Some(t) = tools {
                let sd = std_dir.as_str();
                let tr = t(sd);
                if rc == 0 {
                    return tr;
                }
            }
        }
        return rc;
    }
    if mode == Mode::MODE_AUDIT {
        return audit_run(&paths, file.len() == 0, &co, &bo, cpu_set, &std_dir, audit_std, audit_json, jobs);
    }
    if mode == Mode::MODE_API {
        return api_run(api_sub, api_arg1, api_arg2, api_out, api_json, api_fail_breaking, &co, cpu_set, &std_dir, jobs);
    }
    if mode == Mode::MODE_HOTSPOT {
        return hotspot_run(
            file,
            &co,
            &bo,
            cpu_set,
            &std_dir,
            jobs,
            hotspot_static,
            hotspot_block_counts,
            hotspot_sample_hz,
            hotspot_std,
            hotspot_cold,
            hotspot_json,
            hotspot_suggest,
            hotspot_verbose,
            hotspot_sort,
            hotspot_top,
            hotspot_top_explicit,
            hotspot_out,
            hotspot_prof,
            &hotspot_args,
        );
    }
    if mode == Mode::MODE_LIR {
        return run_lir(
            file,
            out_bin,
            &co,
            jobs,
            lir_emit_lir,
            lir_verify_only,
            lir_check_axioms,
            lir_whole_program,
            lir_pic,
        );
    }
    if mode == Mode::MODE_DOC {
        return doc_run(
            &paths,
            file.len() == 0,
            &co,
            &std_dir,
            jobs,
            doc_out,
            doc_name,
            doc_std,
            doc_private,
            doc_markdown,
            doc_llms,
            doc_check,
            doc_test,
            doc_inventory,
            doc_excuses,
            doc_strip,
            doc_write,
            doc_keep_triple,
            doc_keep_header,
        );
    }
    if emit_sub.len() != 0 {
        // The transpile form works from the project directory, as the engine that runs it does.
        if manifest_dir.len() != 0 {
            if process::set_current_dir(manifest_dir).is_err() {
                eprintln("error: cannot enter '{}'", manifest_dir);
                return 1;
            }
        }
        let mo = bman::load("build.toml", co.bootstrap_tags);
        if mo.is_none() {
            return 1;
        }
        let mut man = mo.unwrap();
        man.arch = co.arch;
        man.target = co.target;
        man.override_profiles(co.opt, co.cg_on, co.cg_off);
        if co.target_cpu.len() != 0 {
            man.target_cpu = co.target_cpu.clone();
        }
        if !bsys::check_features(&man, &co.target_features) {
            return 1;
        }
        if bo.out_dir.len() != 0 {
            man.out_dir = String::from_str(bo.out_dir);
        }
        let cx = bsys::BuildCtx {
            jobs: jobs,
            std_dir: std_dir.as_str(),
            ce_steps: if co.ce_steps != 0 {
                co.ce_steps
            } else {
                man.ce_steps
            },
            ce_mem: if co.ce_mem != 0 {
                co.ce_mem
            } else {
                man.ce_mem
            },
            target: co.target,
            bootstrap_tags: co.bootstrap_tags,
            lint: co.lint,
            transpiler: "",
            target_features: co.target_features.as_str(),
            simd_width: co.simd_width,
            simd_dispatch: co.simd_dispatch.as_str(),
            sysroot: bo.sysroot,
            opt_report: opt_report,
            layout_report: layout_report,
            emit_dts: emit_dts,
        };
        return bsys::manifest_emit(&man, bo.profile, file, emit_sub, &cx, emit_id, emit_c);
    }
    if mode == Mode::MODE_TOOL_SERVER {
        ts.std_dir = std_dir.clone();
        if ts_stdio {
            return tsrv::run_stdio(ts);
        }
        return tsrv::run_socket(ts, ts_socket);
    }
    if mode == Mode::MODE_LSP {
        // `super-c lsp --capabilities`: print the advertised capability JSON and exit (machine-
        // readable; editors and tests read it without a protocol session).
        for i in 2..argv.len() {
            if argv[i] == "--capabilities" {
                let caps = lsp_srv::capabilities_with(true, true, true);
                println("{}", caps.as_str());
                return 0;
            }
            if argv[i] == "--version" {
                println("{}", M"({"name":"super-c lsp","version":"0.3"})");
                return 0;
            }
        }
        let rc = lsp_srv::run(&std_dir, co.target);
        return rc;
    }
    if manifest_mode {
        let mo = bman::load("build.toml", co.bootstrap_tags);
        let mut rc = 1;
        if !mo.is_none() {
            let mut man = mo.unwrap();
            // --arch= (else the host) is the axis `@arch` gates on.
            man.arch = co.arch;
            man.target = co.target;
            man.override_profiles(co.opt, co.cg_on, co.cg_off);
            if co.target_cpu.len() != 0 {
                man.target_cpu = co.target_cpu.clone();
            }
            for k in 0..co.no_trusted_code.len() {
                man.no_trusted_code.push(co.no_trusted_code.at(k).clone());
            }
            for k in 0..co.forbid_capabilities.len() {
                man.forbid_capabilities.push(co.forbid_capabilities.at(k).clone());
            }
            if !bsys::check_features(&man, &co.target_features) {
                return 1;
            }
            let cx = bsys::BuildCtx {
                jobs: jobs,
                std_dir: std_dir.as_str(),
                // CLI --const-eval-* wins; else the manifest's value; else (0) the engine default.
                ce_steps: if co.ce_steps != 0 {
                    co.ce_steps
                } else {
                    man.ce_steps
                },
                ce_mem: if co.ce_mem != 0 {
                    co.ce_mem
                } else {
                    man.ce_mem
                },
                target: co.target,
                bootstrap_tags: co.bootstrap_tags,
                lint: co.lint,
                transpiler: transpiler,
                target_features: co.target_features.as_str(),
                simd_width: co.simd_width,
                simd_dispatch: co.simd_dispatch.as_str(),
                sysroot: bo.sysroot,
                opt_report: opt_report,
                layout_report: layout_report,
                emit_dts: emit_dts,
            };
            if bo.out_dir.len() != 0 {
                man.out_dir = String::from_str(bo.out_dir);
            }
            let hooked = mode == Mode::MODE_BUILD || mode == Mode::MODE_RELEASE || mode == Mode::MODE_RUN;
            if hooked && man.hooks.len() != 0 && stdlib::getenv("SC_TOOLS_RUN") == null {
                // A project with hooks builds through its tool compiler, which runs them.
                rc = bsys::manifest_tools(&man, &argv, &cx);
            } else if mode == Mode::MODE_CLEAN {
                rc = bsys::manifest_clean(&man, clean_full);
            } else if mode == Mode::MODE_TEST {
                topts.enabled = true;
                rc = bsys::manifest_test(&man, bo.profile, &cx, &topts);
            } else if mode == Mode::MODE_BENCH {
                rc = bsys::manifest_bench(&man, bo.profile, bench_norun, bench_filter, bench_against, &cx);
            } else if mode == Mode::MODE_COMMAND {
                rc = bsys::manifest_run(&man, file, bo.profile, &cx);
            } else if mode == Mode::MODE_RUN {
                // Cargo run: build the manifest binary and exec it.
                rc = bsys::manifest_run_bin(&man, bo.profile, out_bin, bo.bin_sel, &cx);
            } else if emit_c {
                rc = bsys::manifest_emit_c(&man, bo.profile, &cx);
            } else if out_bin.len() != 0 && bo.lib_sel {
                eprintln("error: -o names one binary; --lib builds the library targets");
                rc = 1;
            } else if out_bin.len() != 0 {
                rc = bsys::manifest_build(&man, bo.profile, out_bin, bo.bin_sel, &cx);
            } else {
                rc = bsys::manifest_build_all(&man, bo.profile, bo.bin_sel, bo.lib_sel, &cx);
            }
        }
        return rc;
    }
    // No manifest here, so the profile the CLI asked for has to be resolved from the built-ins: without
    // this a `super-c release foo.spc` linked with no -O at all while reporting success.
    // A script build has no manifest: the baseline of the instruction set and the command line's list.
    let mut feats = cpu_set;
    let mut ferr = String::new();
    if !cf::apply(&co.target_features, co.target, co.arch, true, &mut feats, &mut ferr) {
        eprintln("error: {}", ferr.as_str());
        return 1;
    }
    // The target selectors and the engine's own steps act on build.toml's targets; a file has none.
    if bo.bin_sel.len() != 0 || bo.lib_sel || transpiler.len() != 0 {
        eprintln("error: --bin, --lib and --transpiler need build.toml; '{}' builds alone", file);
        return 1;
    }
    let so = script::ScriptOpts {
        path: file,
        std_dir: std_dir.as_str(),
        ce_steps: co.ce_steps,
        ce_mem: co.ce_mem,
        topts: &topts,
        out_bin: out_bin,
        target: co.target,
        arch: co.arch,
        features: cf::close(feats),
        simd_width: co.simd_width,
        simd_dispatch: co.simd_dispatch.as_str(),
        bootstrap_tags: co.bootstrap_tags,
        lint: co.lint,
        jobs: jobs,
        out_dir: bo.out_dir,
        sysroot: bo.sysroot,
        profile: bo.profile,
        opt: co.opt,
        cg_on: co.cg_on,
        cg_off: co.cg_off,
        lir_out: null,
        opt_report: opt_report,
        layout_report: layout_report,
        emit_dts: emit_dts,
        no_trusted_code: &co.no_trusted_code,
        forbid_capabilities: &co.forbid_capabilities,
    };
    let rc = script::run_script(&so);
    return rc;
}
