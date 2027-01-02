// CLI subcommand drivers (audit, doc, hotspot, inspect, api, run-lir).
import driver::util as *;
import cli::opts as *;
import cli::lint_fmt as *;
import stdlib;
import ast::ast as *;
import std::platform::fs;
import std::platform::env;
import std::platform::path;
import std::platform::process;
import std::parallel::runtime as prt;
import module::loader as loader;
import target::table as tgt;
import ir::interp as iri;
import driver::extc as *;
import driver::test as *;
import driver::emit as *;
import driver::audit as audit;
import driver::api_diff as apidiff;
import driver::hotspot as hotspot;
import driver::inspect as inspect;
import doc::driver as docdrv;
import doc::doctest as doctest;
import doc::strip as docstrip;
import build_system::manifest as bman;
import build_system::build as bsys;
import build_system::objcache as ocache;
import api::lir as alir;
import driver::script as script;
import ir::cpu_features as cf;

pub(package) fn audit_run(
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

const fn strip_rel_slashes(s: str) str {
    let mut start: usize = 0;
    while start + 1 < s.len() && s[start] == b'.' && (s[start + 1] == b'/' || s[start + 1] == b'\\') {
        start += 2;
    }
    let mut end = s.len();
    while end > start && (s[end - 1] == b'/' || s[end - 1] == b'\\') {
        end -= 1;
    }
    return s.slice(start, end);
}

const fn path_targets_std(pa: str, std_dir: str) bool {
    let np = strip_rel_slashes(pa);
    if np == "std" || np.starts_with("std/") || np.starts_with("std\\") {
        return true;
    }
    let ns = strip_rel_slashes(std_dir);
    if ns.len() == 0 {
        return false;
    }
    if np == ns {
        return true;
    }
    if np.len() > ns.len() && np.starts_with(ns) && (np[ns.len()] == b'/' || np[ns.len()] == b'\\') {
        return true;
    }
    return false;
}

fn doc_push_unique(dst: &mut Vector<String>, seen: &mut Set<String>, path: String) {
    if !seen.contains(&path) {
        seen.insert(path.clone());
        dst.push(path);
    }
}

fn doc_collect_path(
    pa: str,
    files: &mut Vector<String>,
    seen: &mut Set<String>,
    guides: &mut Vector<String>,
    seen_guides: &mut Set<String>,
    nested: &mut Vector<String>,
) i32 {
    if is_dir(pa) {
        let mut tmp = Vector::<String>::new();
        if spc_collect_in(pa, "doc", &mut tmp, nested) != 0 {
            return 1;
        }
        for i in 0..tmp.len() {
            doc_push_unique(files, seen, tmp[i].clone());
        }
        doc_push_unique(guides, seen_guides, String::from_str(strip_rel_slashes(pa)));
        return 0;
    }
    if fs::stat(pa).is_err() {
        eprintln("doc: cannot find '{}'", pa);
        return 1;
    }
    if pa.ends_with(".md") {
        doc_push_unique(guides, seen_guides, String::from_str(pa));
    } else {
        doc_push_unique(files, seen, String::from_str(pa));
    }
    return 0;
}

fn doc_collect_default(
    has_man: bool,
    man_root: str,
    man_lib_root: str,
    files: &mut Vector<String>,
    seen: &mut Set<String>,
    guides: &mut Vector<String>,
    seen_guides: &mut Set<String>,
    nested: &mut Vector<String>,
) {
    if is_dir("src") {
        let mut tmp = Vector::<String>::new();
        let _ = spc_collect_in("src", "doc", &mut tmp, nested);
        for j in 0..tmp.len() {
            doc_push_unique(files, seen, tmp[j].clone());
        }
        doc_push_unique(guides, seen_guides, String::from_str("src"));
    }
    if is_dir("docs") {
        doc_push_unique(guides, seen_guides, String::from_str("docs"));
    }
    if has_man {
        if man_root.len() != 0 && !man_root.starts_with("src/") && fs::stat(man_root).is_ok() {
            doc_push_unique(files, seen, String::from_str(man_root));
        }
        if man_lib_root.len() != 0 && !man_lib_root.starts_with("src/") && fs::stat(man_lib_root).is_ok() {
            doc_push_unique(files, seen, String::from_str(man_lib_root));
        }
    }
    if files.len() == 0 {
        let eo = dir_entries(".");
        if !eo.is_none() {
            let names = eo.unwrap();
            for i in 0..names.len() {
                let n = names.at(i).as_str();
                if n.ends_with(".spc") {
                    doc_push_unique(files, seen, String::from_str(n));
                }
            }
        }
    }
}

pub(package) fn doc_run(
    paths: &Vector<String>,
    includes: &Vector<String>,
    whole: bool,
    co: &CommonOpts,
    std_dir: str,
    jobs: u32,
    out_dir: str,
    site_name: str,
    wasm_path: str,
    include_std: bool,
    include_private: bool,
    emit_markdown: bool,
    emit_llms: i32,
    open_browser: bool,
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
    let mut seen = Set::<String>::new();
    let mut guides = Vector::<String>::new();
    let mut seen_guides = Set::<String>::new();
    let mut nested = Vector::<String>::new();
    let has_man = has_manifest(".");
    let mut default_name = String::new();
    let mut man_root = String::new();
    let mut man_lib_root = String::new();
    let mut man_out = String::new();
    let mut man_name = String::new();
    let mut man_wasm = String::new();
    let mut man_includes = Vector::<String>::new();
    let mut man_std = false;
    let mut man_private = false;
    let mut man_markdown = false;
    let mut man_llms = true;
    let mut man_llms_set = false;
    if has_man {
        let mo = bman::load("build.toml", co.bootstrap_tags);
        if !mo.is_none() {
            let man = mo.unwrap();
            if man.bin.len() != 0 {
                default_name = man.bin.clone();
            } else if man.lib_name.len() != 0 {
                default_name = man.lib_name.clone();
            }
            man_root = man.root.clone();
            man_lib_root = man.lib_root.clone();
            man_out = man.doc_out_dir.clone();
            man_name = man.doc_name.clone();
            man_wasm = man.doc_wasm.clone();
            for k in 0..man.doc_include.len() {
                man_includes.push(man.doc_include.at(k).clone());
            }
            man_std = man.doc_std;
            man_private = man.doc_private;
            man_markdown = man.doc_markdown;
            man_llms = man.doc_llms;
            man_llms_set = man.doc_llms_set;
        }
    }
    let mut eff_std = include_std || man_std;
    if whole {
        doc_collect_default(
            has_man,
            &man_root,
            &man_lib_root,
            &mut files,
            &mut seen,
            &mut guides,
            &mut seen_guides,
            &mut nested,
        );
        for k in 0..man_includes.len() {
            let pa = man_includes.at(k).as_str();
            if path_targets_std(pa, std_dir) {
                eff_std = true;
            }
            if doc_collect_path(pa, &mut files, &mut seen, &mut guides, &mut seen_guides, &mut nested) != 0 {
                return 1;
            }
        }
        for k in 0..includes.len() {
            let pa = includes.at(k).as_str();
            if path_targets_std(pa, std_dir) {
                eff_std = true;
            }
            if doc_collect_path(pa, &mut files, &mut seen, &mut guides, &mut seen_guides, &mut nested) != 0 {
                return 1;
            }
        }
        if eff_std && std_dir.len() != 0 && is_dir(std_dir) {
            let mut tmp = Vector::<String>::new();
            let _ = spc_collect_in(std_dir, "doc", &mut tmp, &mut nested);
            for j in 0..tmp.len() {
                doc_push_unique(&mut files, &mut seen, tmp[j].clone());
            }
        }
        if run_tests && fs::stat("README.md").is_ok() {
            doc_push_unique(&mut files, &mut seen, String::from_str("README.md"));
        }
    } else {
        for k in 0..paths.len() {
            let pa = paths.at(k).as_str();
            if path_targets_std(pa, std_dir) {
                eff_std = true;
            }
            if doc_collect_path(pa, &mut files, &mut seen, &mut guides, &mut seen_guides, &mut nested) != 0 {
                return 1;
            }
        }
        for k in 0..includes.len() {
            let pa = includes.at(k).as_str();
            if path_targets_std(pa, std_dir) {
                eff_std = true;
            }
            if doc_collect_path(pa, &mut files, &mut seen, &mut guides, &mut seen_guides, &mut nested) != 0 {
                return 1;
            }
        }
    }
    if run_tests {
        let mut dt_files = Vector::<String>::new();
        let mut dt_seen = Set::<String>::new();
        for i in 0..files.len() {
            doc_push_unique(&mut dt_files, &mut dt_seen, files[i].clone());
        }
        for i in 0..guides.len() {
            let g = guides.at(i).as_str();
            if g.ends_with(".md") {
                doc_push_unique(&mut dt_files, &mut dt_seen, String::from_str(g));
            }
        }
        if dt_files.len() == 0 {
            eprintln("doc: no source files found");
            return 1;
        }
        let bin = exe_path();
        let (rc, s) = doctest::run_doctests(&bin, &dt_files, std_dir);
        println("doc-test: {} passed, {} failed, {} ignored", s.passed, s.failed, s.ignored);
        return rc;
    }
    if files.len() == 0 && guides.len() == 0 {
        eprintln("doc: no source files found");
        return 1;
    }
    if mode_inventory || mode_excuses || mode_strip {
        if files.len() == 0 {
            eprintln("doc: no source files found");
            return 1;
        }
        return docstrip::run_comment_tool(&files, mode_strip, write_in_place, keep_triple, keep_header, mode_excuses);
    }
    let mut opts = docdrv::default_opts();
    if out_dir.len() != 0 {
        opts.out_dir = String::from_str(out_dir);
    } else if man_out.len() != 0 {
        opts.out_dir = man_out;
    }
    if site_name.len() != 0 {
        opts.site_name = String::from_str(site_name);
    } else if man_name.len() != 0 {
        opts.site_name = man_name;
    } else if default_name.len() != 0 {
        opts.site_name = default_name;
    } else {
        let cwd = canon_cwd();
        opts.site_name = String::from_str(loader::basename_of(&cwd));
    }
    opts.guide_paths = guides;
    opts.include_std = eff_std;
    opts.include_private = include_private || man_private;
    opts.emit_markdown = emit_markdown || man_markdown;
    opts.emit_llms = if emit_llms >= 0 {
        emit_llms != 0
    } else if man_llms_set {
        man_llms
    } else {
        true
    };
    opts.open_browser = open_browser;
    opts.check_only = check_only;
    opts.jobs = jobs;
    opts.std_dir = String::from_str(std_dir);
    if wasm_path.len() != 0 {
        opts.wasm_path = String::from_str(wasm_path);
    } else if man_wasm.len() != 0 {
        opts.wasm_path = man_wasm;
    }
    opts.target = co.target;
    opts.arch = co.arch;
    opts.ce_steps = co.ce_steps;
    opts.ce_mem = co.ce_mem;
    let alt = lint_alt();
    let rdir: str = if has_man || alt.len() != 0 || files.len() == 0 {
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

// Execute `super-c hotspot`: optionally build and run an instrumented/sampled binary (or ingest
// `profile_file`), recompile the package for static LIR/cost analysis, and render the hotspot report.
pub(package) fn hotspot_run(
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
            let hs_out_dir = if is_manifest {
                if bo.out_dir.len() != 0 {
                    String::from_str(bo.out_dir)
                } else {
                    format("{}/hotspot", man_opt.as_ref().unwrap().out_dir.as_str())
                }
            } else {
                String::new()
            };
            // Place manifest hotspot binary two levels under project root (`<out_dir>/hotspot`)
            // so sibling asset lookup (`std/`) matches `build/release/`; profile before static
            // analysis so `fork`/`exec` runs with no worker pool threads active.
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
                    deny_warnings: false,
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

    // Static analysis pass: load and typecheck the package to pair LIR costs with runtime samples.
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

// Execute `super-c inspect`: compile a file or manifest target in memory through LIR, optional
// `lir::opt`, and native/Wasm disassembly without linking, writing text or JSON output.
pub(package) fn inspect_run(
    file: str,
    co: &CommonOpts,
    bo: &BuildOpts,
    cpu_set: cf::CpuFeatureSet,
    std_dir: str,
    jobs: u32,
    want_lir: bool,
    want_opt_lir: bool,
    want_asm: bool,
    include_std: bool,
    json: bool,
    fn_filter: str,
    out_path: str,
) i32 {
    let mut lf = cpu_set;
    let mut lerr = String::new();
    let mut man_opt: Option<bman::Manifest> = None;
    let is_manifest = file.len() == 0;
    let mut root_file = String::from_str(file);
    let mut alt_dir = String::new();
    let mut ce_steps = co.ce_steps;
    let mut ce_mem = co.ce_mem;
    let eff_profile: str = if bo.profile.len() != 0 {
        bo.profile
    } else {
        "debug"
    };
    if is_manifest {
        chdir_to_manifest();
        if !has_manifest(".") {
            eprintln("inspect: no build.toml found and no source file given");
            return 1;
        }
        let mo = bman::load("build.toml", co.bootstrap_tags);
        if mo.is_none() {
            return 1;
        }
        let mut man = mo.unwrap();
        if man.profile_index(eff_profile) < 0 {
            eprintln("inspect: unknown profile '{}'", eff_profile);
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
                eprintln("inspect: no binary target named '{}'", bo.bin_sel);
                return 1;
            }
        } else if man.root.len() != 0 {
            root_file = man.root.clone();
        } else if man.lib_root.len() != 0 {
            root_file = man.lib_root.clone();
        } else {
            eprintln("inspect: build.toml has no root or lib target");
            return 1;
        }
        alt_dir = String::from_str(loader::dirname_of(&root_file));
        man_opt = Some(man);
    } else {
        let bi_check = bman::builtins_only();
        if bi_check.profile_index(eff_profile) < 0 {
            eprintln("inspect: unknown profile '{}'", eff_profile);
            return 1;
        }
        if !cf::apply(&co.target_features, co.target, co.arch, true, &mut lf, &mut lerr) {
            eprintln("error: {}", lerr.as_str());
            return 1;
        }
        if bo.bin_sel.len() != 0 {
            eprintln("inspect: --bin requires build.toml; '{}' inspects alone", file);
            return 1;
        }
    }

    let closed_feats = cf::close(lf);
    ce_steps = pick(ce_steps != 0, ce_steps, 1000000u32);
    ce_mem = pick(ce_mem != 0, ce_mem, 64u64 << 20);
    let simd_w = if co.simd_width != 0 {
        co.simd_width
    } else if is_manifest {
        man_opt.as_ref().unwrap().simd_width
    } else {
        0u32
    };
    let simd_disp = if co.simd_dispatch.len() != 0 {
        co.simd_dispatch.clone()
    } else if is_manifest {
        man_opt.as_ref().unwrap().simd_dispatch.clone()
    } else {
        String::new()
    };

    loader::set_load_target(co.arch, closed_feats);
    loader::set_load_jobs(jobs);
    let root_dir = loader::dirname_of(&root_file);
    let mut p = loader::package_new(root_dir, &alt_dir, std_dir);
    p.build_target = co.target;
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

    let any_stage = want_lir || want_opt_lir || want_asm;
    let iopts = inspect::InspectOpts {
        want_lir: if any_stage {
            want_lir
        } else {
            json
        },
        want_opt_lir: if any_stage {
            want_opt_lir
        } else {
            json
        },
        want_asm: if any_stage {
            want_asm
        } else {
            true
        },
        include_std: include_std,
        json: json,
        fn_filter: String::from_str(fn_filter),
    };
    let mut res = inspect::InspectResult::empty();
    if !inspect_package(&mut p, co.target, &iopts, &mut res) {
        return 1;
    }
    let rendered = if json {
        inspect::render_json(&res)
    } else {
        inspect::render_text(&res)
    };
    if out_path.len() != 0 {
        if !apidiff::write_text_file(out_path, &rendered) {
            eprintln("inspect: cannot write '{}'", out_path);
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

pub(package) fn api_run(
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

pub(package) fn run_lir(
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
