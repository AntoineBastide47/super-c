// Public build planning, execution, and lifecycle hook API (`api::build`).
// Exposes dry-run build plans (`plan`), build execution with structured telemetry (`build`),
// and process-scoped `Hook` registration (`install`) across analysis, emission, IR, and artifact stages.
import api::errors as *;
import api::lir as alir;
import api::backend as be;
import build_system::ext as ext;
import build_system::build as bsys;
import build_system::manifest as mf;
import driver::util as dutil;
import module::loader as loader;
import lir::ir as lir;
import target::table as tgt;
import ir::cpu_features as cf;

/// Hook diagnostic severity: fatal error (fails the build stage).
pub const SEV_ERROR: u8 = 1;
/// Hook diagnostic severity: non-fatal warning.
pub const SEV_WARNING: u8 = 2;

/// Target and output-directory metadata passed to every build `Hook` callback.
pub struct BuildInfo {
    /// Active build profile name from `build.toml` (for example, `"debug"` or `"release"`).
    pub profile: String,
    /// Target operating system axis name from the target table.
    pub os: String,
    /// Target instruction-set architecture axis name from the target table.
    pub isa: String,
    /// Build output directory path under which artifacts and `hooks/<hook-id>/` outputs are written.
    pub dir: String,
}

/// Module graph entry describing a loaded module and its direct import indices.
pub struct ModuleInfo {
    /// `::`-separated logical module path.
    pub path: String,
    /// Filesystem path from which the module source was loaded.
    pub file: String,
    /// True when the module is auto-imported as part of the standard prelude.
    pub prelude: bool,
    /// Dense 0-based indices into the enclosing `modules` slice for each direct import.
    pub imports: Vector<u32>,
}

/// Diagnostic emitted by a build `Hook` during a build stage.
pub struct HookDiagnostic {
    /// Identifier of the `Hook` that emitted this diagnostic.
    pub hook: String,
    /// Severity code: `SEV_ERROR` (`1`, fails the stage) or `SEV_WARNING` (`2`).
    pub severity: u8,
    /// Optional source file path associated with the diagnostic (empty when unlocated).
    pub file: String,
    /// Human-readable diagnostic text.
    pub message: String,
}

/// Collector passed to `Hook` callbacks for emitting diagnostics and generated artifacts.
pub struct HookOutput {
    hook: String,
    diags: Vector<HookDiagnostic>,
    arts: Vector<be::Artifact>,
}

extend HookOutput {
    /// Record an unlocated fatal error diagnostic for the active hook.
    pub fn error(self: &mut Self, message: str) {
        self.report(SEV_ERROR, "", message);
    }

    /// Record an unlocated warning diagnostic for the active hook.
    pub fn warning(self: &mut Self, message: str) {
        self.report(SEV_WARNING, "", message);
    }

    /// Record a diagnostic with severity (`SEV_ERROR` or `SEV_WARNING`) and optional `file`.
    pub fn report(self: &mut Self, severity: u8, file: str, message: str) {
        self.diags.push(
            HookDiagnostic {
                hook: self.hook.clone(),
                severity: severity,
                file: String::from_str(file),
                message: String::from_str(message),
            },
        );
    }

    /// Queue a named output artifact to be written under `<build-dir>/hooks/<hook-id>/<name>`.
    pub fn artifact(self: &mut Self, name: str, bytes: Vector<u8>) {
        self.arts.push(be::Artifact { name: String::from_str(name), bytes: bytes });
    }
}

/// Build lifecycle extension invoked at analysis, emission, LIR, and artifact stages.
/// `id` must be unique and composed of `[A-Za-z0-9._-]`; override `reads_ir` to opt into `after_ir`.
pub interface Hook {
    fn id(self: &Self) str;

    fn version(self: &Self) u32;

    fn config(self: &Self) str {
        return "";
    }

    fn reads_ir(self: &Self) bool {
        return false;
    }

    fn before_analysis(self: &mut Self, b: &BuildInfo, out: &mut HookOutput) Result<Unit, ApiError> {
        return Ok(Unit {});
    }

    fn before_emission(self: &mut Self, b: &BuildInfo, modules: Slice<ModuleInfo>, out: &mut HookOutput) Result<
        Unit,
        ApiError
    > {
        return Ok(Unit {});
    }

    fn after_ir(self: &mut Self, b: &BuildInfo, prog: &alir::Program, out: &mut HookOutput) Result<Unit, ApiError> {
        return Ok(Unit {});
    }

    fn after_artifacts(self: &mut Self, b: &BuildInfo, artifacts: Slice<String>, out: &mut HookOutput) Result<
        Unit,
        ApiError
    > {
        return Ok(Unit {});
    }
}

/// `Hook` adapter running an `api::backend::Backend` during the `after_ir` stage.
pub struct BackendHook {
    id: String,
    b: Box<dyn be::Backend>,
}

extend BackendHook {
    /// Wrap backend `b` as a build hook identified by `id`.
    pub fn new(id: str, b: Box<dyn be::Backend>) BackendHook {
        return BackendHook { id: String::from_str(id), b: b };
    }
}

extend BackendHook as Hook {
    /// Return this hook's identifier.
    pub fn id(self: &Self) str {
        return self.id.as_str();
    }

    /// Return the wrapped backend's `api_version`.
    pub fn version(self: &Self) u32 {
        return self.b.api_version();
    }

    /// Opt into `after_ir` LIR capture.
    pub fn reads_ir(self: &Self) bool {
        return true;
    }

    /// Run the wrapped backend on `prog` and publish its sorted artifacts to `out`.
    pub fn after_ir(self: &mut Self, b: &BuildInfo, prog: &alir::Program, out: &mut HookOutput) Result<Unit, ApiError> {
        out.arts = be::run(&mut self.b, prog, &b.os, &b.isa)?;
        return Ok(Unit {});
    }
}

// Process-global hook registry owned by `Installed` and bridged to `build_system::ext::HookSet`.
// `set.ctx` self-references this heap allocation; valid until `Installed::free` clears `ext::install`.
struct Hooks {
    pub list: Vector<Box<dyn Hook>>, // registered hooks sorted lexicographically by `Hook::id`
    pub set: ext::HookSet, // C-style callback trampoline installed into `build_system::ext`
    pub diags: Vector<HookDiagnostic>, // diagnostics accumulated across stages since last `build`
    pub written: Vector<String>, // paths of hook artifacts published to disk during the build
}

/// Guard keeping hooks installed via `install` active until dropped.
pub struct Installed {
    h: Box<Hooks>,
}

extend Installed as Free {
    /// Uninstall process hooks and release hook state.
    pub fn free(self: &mut Self) {
        ext::install(null);
        self.h.free();
    }
}

const fn valid_id(id: str) bool {
    if id.len() == 0 || id == "." || id == ".." {
        return false;
    }
    for i in 0..id.len() {
        let c = id.byte_at(i);
        if !(c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'.' || c == b'-' || c == b'_') {
            return false;
        }
    }
    return true;
}

/// Install `hooks` (sorted by ID) for subsequent builds in this process until the returned guard drops.
/// Errors: `InvalidArgument` if hooks are already installed or any hook ID is invalid or duplicated.
pub fn install(hooks: Vector<Box<dyn Hook>>) Result<Installed, ApiError> {
    if ext::hooks() != null {
        return Err(ApiError::new(Code::InvalidArgument, "hooks are installed already"));
    }
    let mut list = hooks;
    list.sort_by(
        |x: &Box<dyn Hook>, y: &Box<dyn Hook>| {
            let yi = y.id();
            return x.id().cmp(&yi);
        },
    );
    let mut ident = String::new();
    let mut reads = false;
    for i in 0..list.len() {
        let id = list[i].id();
        if !valid_id(id) || i > 0 && list[i - 1].id() == id {
            return Err(
                ApiError::new(Code::InvalidArgument, format("'{}' is not a hook id, or it repeats", id).as_str()),
            );
        }
        ident.format_into("{}\t{}\t{}\n", id, list[i].version(), list[i].config());
        reads = reads || list[i].reads_ir();
    }
    let mut h = Box::new(
        Hooks {
            list: list,
            set: ext::HookSet { ctx: null, id: dutil::str_id(&ident) | 1, reads_ir: reads, run: run_stage },
            diags: Vector::<HookDiagnostic>::new(),
            written: Vector::<String>::new(),
        },
    );
    let hp = h.deref_mut() as *mut Hooks;
    unsafe (*hp).set.ctx = hp;
    ext::install(unsafe &(*hp).set);
    return Ok(Installed { h: h });
}

fn modules_of(p: &loader::Package) Vector<ModuleInfo> {
    let n = p.modules.len();
    let mut out = Vector::<ModuleInfo>::with_capacity(n);
    for i in 0..n {
        let mut imps = Vector::<u32>::new();
        if i + 1 < p.idx().mod_imports.len() {
            for k in p.idx().mod_imports[i]..p.idx().mod_imports[i + 1] {
                imps.push(p.idx().imports[k as usize]);
            }
        }
        out.push(
            ModuleInfo {
                path: p.modules[i].path.clone(),
                file: p.modules[i].file.clone(),
                prelude: p.modules[i].prelude,
                imports: imps,
            },
        );
    }
    return out;
}

fn run_stage(ctx: *mut void, d: &ext::StageData) bool {
    let hs = unsafe &mut *(ctx as *mut Hooks);
    let b = BuildInfo {
        profile: unsafe (*d.profile).clone(),
        os: String::from_str(tgt::os(d.os).name),
        isa: String::from_str(tgt::isa(d.isa).name),
        dir: unsafe (*d.dir).clone(),
    };
    let mods = if d.stage == ext::STAGE_BEFORE_EMISSION {
        modules_of(unsafe &*d.pkg)
    } else {
        Vector::<ModuleInfo>::new()
    };
    let mut prog = Option::<alir::Program>::None;
    if d.stage == ext::STAGE_AFTER_IR {
        let pb = unsafe (*d.prog).ptr_bytes;
        prog = Some(alir::Program::of_package(replace(unsafe &mut *d.prog, lir::Package::new(pb))));
    }
    let mut ok = true;
    for i in 0..hs.list.len() {
        let h = &mut hs.list[i];
        let mut out = HookOutput {
            hook: String::from_str(h.id()),
            diags: Vector::<HookDiagnostic>::new(),
            arts: Vector::<be::Artifact>::new(),
        };
        let r = if d.stage == ext::STAGE_BEFORE_ANALYSIS {
            h.before_analysis(&b, &mut out)
        } else if d.stage == ext::STAGE_BEFORE_EMISSION {
            h.before_emission(&b, &mods, &mut out)
        } else if d.stage == ext::STAGE_AFTER_IR && h.reads_ir() {
            h.after_ir(&b, prog.as_ref().unwrap(), &mut out)
        } else if d.stage == ext::STAGE_AFTER_IR {
            Result::<Unit, ApiError>::Ok(Unit {})
        } else {
            h.after_artifacts(&b, unsafe (*d.artifacts).as_slice(), &mut out)
        };
        if let Err(e) = r {
            out.error(format("the hook failed: {}", e.message.as_str()).as_str());
        }
        if let Err(e) = be::sort_artifacts(&mut out.arts) {
            out.error(&e.message);
        } else {
            let dir = loader::join2(loader::join2(&b.dir, "hooks").as_str(), &out.hook);
            for k in 0..out.arts.len() {
                let path = loader::join2(&dir, &out.arts[k].name);
                if !publish(&dir, &path, &out.arts[k].bytes) {
                    out.error(format("cannot write '{}'", path.as_str()).as_str());
                }
                hs.written.push(path);
            }
        }
        for k in 0..out.diags.len() {
            let dg = &out.diags[k];
            let sev = if dg.severity == SEV_ERROR {
                "error"
            } else {
                "warning"
            };
            if dg.file.len() != 0 {
                eprintln("{}: {}: hook '{}': {}", dg.file.as_str(), sev, dg.hook.as_str(), dg.message.as_str());
            } else {
                eprintln("{}: hook '{}': {}", sev, dg.hook.as_str(), dg.message.as_str());
            }
            ok = ok && dg.severity != SEV_ERROR;
        }
        out.diags.reverse();
        while let Some(dg) = out.diags.pop() {
            hs.diags.push(dg);
        }
    }
    if let Some(pg) = &mut prog {
        let _ = replace(unsafe &mut *d.prog, pg.take_package());
    }
    return ok;
}

fn publish(dir: str, path: str, bytes: &Vector<u8>) bool {
    let text = unsafe str::from_raw(bytes.as_ptr(), bytes.len());
    if let Some(old) = loader::read_file(path) {
        if old.as_str() == text {
            return true;
        }
    }
    dutil::mkdir_p(dir);
    return dutil::write_file_atomic(path, text);
}

/// Parameters controlling `plan` and `build` against `build.toml` in the current directory.
pub struct Request {
    /// Profile name to resolve from `build.toml` (empty selects the manifest's default profile).
    pub profile: String,
    /// Path to the Super-C `std` library root directory.
    pub std_dir: String,
    /// Maximum parallel worker jobs (`0` uses the build system's default concurrency).
    pub jobs: u32,
}

/// Resolved profile settings included in a `Plan`.
pub struct ProfileInfo {
    /// Resolved profile name.
    pub name: String,
    /// Optimization level integer configured by the profile (`0`–`3`).
    pub opt_level: i32,
    /// Linker flag tokens (`ldflags`) passed to the linker driver.
    pub ldflags: Vector<String>,
    /// Additional raw linker arguments (`link_args`) appended to the link command.
    pub link_args: Vector<String>,
    /// True when symbol stripping is enabled for linked outputs.
    pub strip: bool,
    /// True when runtime integer overflow checks are enabled (inverse of wrapping arithmetic).
    pub overflow_checks: bool,
}

/// Custom `[step.*]` manifest task description and up-to-date status included in a `Plan`.
pub struct StepInfo {
    /// Step name declared under `[step.<name>]` in `build.toml`.
    pub name: String,
    /// Command and argument vector executed when the step runs.
    pub argv: Vector<String>,
    /// Declared input file paths tracked for staleness checks.
    pub inputs: Vector<String>,
    /// Declared output file paths expected after the step succeeds.
    pub outputs: Vector<String>,
    /// Environment variable entries (`KEY=VALUE`) configured for the step process.
    pub env: Vector<String>,
    /// True when input/output fingerprint caching is enabled for this step.
    pub cache: bool,
    /// True when all declared outputs are already up to date with respect to `inputs`.
    pub current: bool,
}

/// Dry-run build plan computed without spawning child processes (`plan`).
pub struct Plan {
    /// Resolved profile configuration selected for the build.
    pub profile: ProfileInfo,
    /// Target operating system axis name.
    pub os: String,
    /// Target instruction-set architecture axis name.
    pub isa: String,
    /// Enabled target CPU feature names beyond the target `(os, isa)` baseline.
    pub features: Vector<String>,
    /// Output binary/library artifact paths produced by all manifest targets.
    pub artifacts: Vector<String>,
    /// Custom manifest build steps with their evaluated up-to-date status.
    pub steps: Vector<StepInfo>,
    /// Full loaded module graph rooted at the manifest's entry file.
    pub modules: Vector<ModuleInfo>,
    /// Sorted identifiers of all process-installed build `Hook`s active for this plan.
    pub hooks: Vector<String>,
}

/// One object compilation unit recorded in a `TargetBuild`.
pub struct CompileUnit {
    /// Output object file path for this compilation unit.
    pub object: String,
    /// True when the object file was freshly compiled during this build (`false` if cache hit).
    pub compiled: bool,
}

/// Per-target execution summary recorded in `Report`.
pub struct TargetBuild {
    /// Final output artifact path for this manifest target.
    pub artifact: String,
    /// True when code emission ran for this target (`false` if skipped as up to date).
    pub emitted: bool,
    /// Object compilation units belonging to this target, sorted lexicographically by `object`.
    pub units: Vector<CompileUnit>,
    /// Linker command argv recorded when linking ran.
    pub link: Vector<String>,
    /// True when the link step executed for this target.
    pub linked: bool,
    /// Names of custom `[step.*]` tasks executed for this target.
    pub steps_run: Vector<String>,
    /// Elapsed code-emission / transpilation time in milliseconds.
    pub transpile_ms: i64,
    /// Elapsed link time in milliseconds.
    pub link_ms: i64,
}

/// Complete outcome and telemetry returned by `build`.
pub struct Report {
    /// True when the manifest build completed with exit status `0`.
    pub ok: bool,
    /// Per-target build summaries in manifest target order.
    pub targets: Vector<TargetBuild>,
    /// Total child processes spawned across the build.
    pub processes: u32,
    /// Diagnostics emitted by installed build `Hook`s during the build.
    pub diagnostics: Vector<HookDiagnostic>,
    /// Sorted, deduplicated filesystem paths of artifacts written by installed build `Hook`s.
    pub hook_artifacts: Vector<String>,
}

fn manifest<'a>() Result<mf::Manifest<'a>, ApiError> {
    return switch mf::load("build.toml", false) {
        Some(m) => Ok(m),
        None => Err(ApiError::new(Code::InvalidArgument, "the current directory holds no usable build.toml")),
    };
}

const fn context<'a>(m: &mf::Manifest, req: &'a Request) bsys::BuildCtx<'a> {
    return bsys::BuildCtx {
        jobs: req.jobs,
        std_dir: req.std_dir.as_str(),
        ce_steps: m.ce_steps,
        ce_mem: m.ce_mem,
        target: m.target,
        bootstrap_tags: false,
        lint: false,
        deny_warnings: false,
        transpiler: "",
        target_features: "",
        simd_width: 0,
        simd_dispatch: "",
        sysroot: "",
        opt_report: "",
        layout_report: "",
        emit_dts: "",
    };
}

/// Compute the resolved build plan for `build.toml` in the current directory without spawning processes.
/// Errors: `InvalidArgument` if `build.toml` is missing/invalid or `req.profile` is unknown.
pub fn plan(req: &Request) Result<Plan, ApiError> {
    let m = manifest()?;
    let prof = bsys::resolve_profile(&m, &req.profile);
    let pi = m.profile_index(prof);
    if pi < 0 {
        return Err(ApiError::new(Code::InvalidArgument, format("unknown profile '{}'", prof).as_str()));
    }
    let pr = m.profiles.at(pi as usize);
    let mut feats = Vector::<String>::new();
    let fs = bsys::features_for(&m, prof, "");
    let base = tgt::baseline(m.target, m.arch);
    for i in 0..cf::FEATURE_COUNT {
        if cf::has(fs, i) && !cf::has(base, i) {
            feats.push(String::from_str(cf::row(i).name));
        }
    }
    let mut out = Plan {
        profile: ProfileInfo {
            name: String::from_str(prof),
            opt_level: pr.opt,
            ldflags: pr.ldflags.clone(),
            link_args: pr.link_args.clone(),
            strip: pr.strip,
            overflow_checks: !pr.arith_wraps(),
        },
        os: String::from_str(tgt::os(m.target).name),
        isa: String::from_str(tgt::isa(m.arch).name),
        features: feats,
        artifacts: Vector::<String>::new(),
        steps: Vector::<StepInfo>::new(),
        modules: Vector::<ModuleInfo>::new(),
        hooks: Vector::<String>::new(),
    };
    bsys::artifact_paths(&m, prof, m.target, &mut out.artifacts);
    ext::deny_processes(true);
    defer {
        ext::deny_processes(false);
    }
    for i in 0..m.steps.len() {
        let st = &m.steps[i];
        out.steps.push(
            StepInfo {
                name: st.name.clone(),
                argv: st.argv.clone(),
                inputs: st.inputs.clone(),
                outputs: st.outputs.clone(),
                env: st.env.clone(),
                cache: st.cache,
                current: bsys::step_current(&m, i),
            },
        );
    }
    let p = loader::package_load_rooted(&m.root, loader::dirname_of(&m.root), "", &req.std_dir, false, m.target);
    p.ensure_index();
    out.modules = modules_of(&p);
    let h = ext::hooks();
    if h != null {
        let hs = unsafe &*((*h).ctx as *const Hooks);
        for i in 0..hs.list.len() {
            out.hooks.push(String::from_str(hs.list[i].id()));
        }
    }
    return Ok(out);
}

/// Execute the manifest build for `req` and return per-target timings, outputs, and hook diagnostics.
/// Errors: `InvalidArgument` if `build.toml` is unusable or names an unsupported target CPU feature.
pub fn build(req: &Request) Result<Report, ApiError> {
    let m = manifest()?;
    if !bsys::check_features(&m, "") {
        return Err(ApiError::new(Code::InvalidArgument, "the manifest names a CPU feature the target does not have"));
    }
    let cx = context(&m, req);
    let mut rep = ext::Report { targets: Vector::<ext::TargetReport>::new(), processes: 0 };
    ext::set_report(&mut rep);
    let rc = bsys::manifest_build_all(&m, &req.profile, "", false, &cx);
    ext::set_report(null);
    let mut out = Report {
        ok: rc == 0,
        targets: Vector::<TargetBuild>::with_capacity(rep.targets.len()),
        processes: rep.processes,
        diagnostics: Vector::<HookDiagnostic>::new(),
        hook_artifacts: Vector::<String>::new(),
    };
    for i in 0..rep.targets.len() {
        let t = &mut rep.targets[i];
        let mut units = Vector::<CompileUnit>::with_capacity(t.units.len());
        for k in 0..t.units.len() {
            let u = &mut t.units[k];
            units.push(CompileUnit { object: replace(&mut u.object, String::new()), compiled: u.compiled });
        }
        units.sort_by(
            |x: &CompileUnit, y: &CompileUnit| {
                let yo = y.object.as_str();
                return x.object.as_str().cmp(&yo);
            },
        );
        out.targets.push(
            TargetBuild {
                artifact: replace(&mut t.artifact, String::new()),
                emitted: t.emitted,
                units: units,
                link: replace(&mut t.link, Vector::<String>::new()),
                linked: t.linked,
                steps_run: replace(&mut t.steps_run, Vector::<String>::new()),
                transpile_ms: t.transpile_ms,
                link_ms: t.link_ms,
            },
        );
    }
    let h = ext::hooks();
    if h != null {
        let hs = unsafe &mut *((*h).ctx as *mut Hooks);
        out.diagnostics = replace(&mut hs.diags, Vector::<HookDiagnostic>::new());
        out.hook_artifacts = replace(&mut hs.written, Vector::<String>::new());
        out.hook_artifacts.sort();
        out.hook_artifacts.dedup();
    }
    return Ok(out);
}
