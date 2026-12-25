// A script compile (`super-c <file.spc>`): load the file and its imports with the build settings the
// command line gives, then emit and link through the one compile entry point (`run_package`). Shared by
// the command line and the compiler API, which asks for the program's LIR (`lir_out`).
import stdio;
import stdlib;
import std::parallel::runtime as prt;
import module::loader as loader;
import ast::ast as *;
import ir::interp as iri;
import ir::cpu_features as cf;
import driver::util as *;
import driver::test as *;
import driver::emit as *;
import build_system::manifest as bman;
import build_system::build as bsys;
import build_system::objcache as ocache;
import utils::wasm_dts as wdts;

/// Compile script `path` with std from `std_dir` and the command line's settings (see `super-c --help`);
pub(package) struct ScriptOpts<'a> {
    pub(package) path: str<'a>,
    pub(package) std_dir: str<'a>,
    pub(package) ce_steps: u32,
    pub(package) ce_mem: u64,
    pub(package) topts: *const TestOpts,
    pub(package) out_bin: str<'a>,
    pub(package) target: i32,
    pub(package) arch: i32,
    pub(package) features: cf::CpuFeatureSet,
    pub(package) simd_width: u32,
    pub(package) simd_dispatch: str<'a>,
    pub(package) bootstrap_tags: bool,
    pub(package) lint: bool,
    pub(package) jobs: u32,
    pub(package) out_dir: str<'a>,
    pub(package) sysroot: str<'a>,
    pub(package) profile: str<'a>,
    pub(package) opt: i32,
    pub(package) cg_on: u64,
    pub(package) cg_off: u64,
    pub(package) lir_out: *mut String,
    pub(package) opt_report: str<'a>,
    pub(package) layout_report: str<'a>,
    pub(package) emit_dts: str<'a>,
    pub(package) no_trusted_code: *const Vector<String>,
    pub(package) forbid_capabilities: *const Vector<String>,
}

/// Compile and link (or run, under `topts.enabled`) a standalone `.spc` file without a `build.toml`.
/// Returns the exit status. `opt`, `cg_on` and `cg_off` are the `-O` and `-f` flags over the profile's
/// (`build_system::build::apply_flags`). With `lir_out` set, the program's LIR text form lands there.
pub(package) fn run_script(o: &ScriptOpts) i32 {
    let path = o.path;
    let std_dir = o.std_dir;
    let ce_steps = o.ce_steps;
    let ce_mem = o.ce_mem;
    let topts = o.topts;
    let out_bin = o.out_bin;
    let target = o.target;
    let arch = o.arch;
    let features = o.features;
    let simd_width = o.simd_width;
    let simd_dispatch = o.simd_dispatch;
    let bootstrap_tags = o.bootstrap_tags;
    let lint = o.lint;
    let jobs = o.jobs;
    let out_dir = o.out_dir;
    let sysroot = o.sysroot;
    let profile = o.profile;
    let opt = o.opt;
    let cg_on = o.cg_on;
    let cg_off = o.cg_off;
    let lir_out = o.lir_out;
    let opt_report = o.opt_report;
    let layout_report = o.layout_report;
    let emit_dts = o.emit_dts;
    loader::set_load_jobs(jobs);
    let tl0 = ticks_ms();
    // The build settings the prelude's build constants spell, set before the load.
    let mut p = loader::package_new(loader::dirname_of(path), "", std_dir);
    p.arch = arch;
    p.features = features;
    p.simd_width = pick(simd_width != 0, simd_width, 256);
    let mut bi = bman::builtins_only();
    bi.override_profiles(opt, cg_on, cg_off);
    let disp = if profile.len() == 0 && simd_dispatch.len() == 0 && opt >= 2 && opt != bman::OPT_Z {
        ""
    } else {
        bsys::dispatch_for(&bi, profile, simd_dispatch)
    };
    p.simd_dispatch = String::from_str(disp);
    bsys::apply_profile(&bi, profile, &mut p);
    if profile.len() == 0 {
        bsys::apply_flags(opt, cg_on, cg_off, &mut p);
    }
    p.sysroot = String::from_str(sysroot);
    p.test_build = unsafe (*topts).enabled;
    p.profile = String::from_str(profile);
    p.profiles = bsys::profile_names(&bi);
    p.bootstrap = bootstrap_tags;
    let mut cirv = iri::interp_master((&mut p) as *mut loader::Package, ce_steps, ce_mem);
    let cdir = ocache::prelude_dir();
    if prelude_stage(&mut p, &mut cirv, std_dir, path, target, jobs, &cdir) {
        p.load_user(path, std_dir, target);
    }
    p.opt_report = String::from_str(opt_report);
    p.layout_report = String::from_str(layout_report);
    if emit_dts == "*" {
        p.dts_out = wdts::default_path(out_bin);
    } else {
        p.dts_out = String::from_str(emit_dts);
    }
    if o.no_trusted_code != null {
        let ntc = unsafe &*o.no_trusted_code;
        for k in 0..ntc.len() {
            p.no_trusted_code.push(ntc.at(k).clone());
        }
    }
    if o.forbid_capabilities != null {
        let fcap = unsafe &*o.forbid_capabilities;
        for k in 0..fcap.len() {
            p.forbid_capabilities.push(fcap.at(k).clone());
        }
    }
    p.prove_dir = ocache::prove_dir();
    p.obj_dir = ocache::obj_dir();
    if stdlib::getenv("SC_CEMIT_STATS") != null {
        eprintln("phase load: {} ms", ticks_ms() - tl0);
    }
    loader::set_load_jobs(1);
    // `--out-dir` applies to a bare build exactly as to a manifest one: the emitted tree goes under the
    // named directory.
    if out_dir.len() != 0 {
        let mut g = String::from_str(out_dir);
        g.push_byte(b'/');
        g.push_str(p.profile_name());
        g.push_str("/raw");
        p.gen_root = g;
    }
    // A standalone script is a binary with no test suite to count as callers: unreachable pub
    // functions are dead weight. Project trees get this from the whole-workspace lint instead,
    // where @test roots keep test-only helpers alive.
    let manf = stdio::fopen("build.toml", "rb");
    if manf != null {
        unsafe stdio::fclose(manf);
    } else {
        p.lint_pub = lint;
    }
    let mut rc: i32 = 1;
    if !p.ok && jobs != 1 {
        prt::shutdown(); // parallel loading started the pool; the leak gate needs it gone
    }
    if p.ok {
        p.jobs = jobs;
        p.cir = &mut cirv;
        // One process builds a tree at a time, as in a manifest build.
        default_gen_root(&mut p);
        let lk = bsys::tree_lock(loader::dirname_of(&p.gen_root));
        if lk.held() {
            p.lir_out = lir_out;
            rc = run_package(&mut p, topts, out_bin, target, lint, null);
        }
    }
    return rc;
}
