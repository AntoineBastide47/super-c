// Process-global hook, active-build, and report slots connecting `api::build` to the build engine.
// Installed pointers are borrowed raw for the active build's thread and must outlive the matching
// clear call (`install(null)`, `end()`, `set_report(null)`).
import module::loader as loader;
import lir::ir as lir;

pub(package) const STAGE_BEFORE_ANALYSIS: u32 = 0;
pub(package) const STAGE_BEFORE_EMISSION: u32 = 1;
pub(package) const STAGE_AFTER_IR: u32 = 2;
pub(package) const STAGE_AFTER_ARTIFACTS: u32 = 3;

/// Context payload passed to user build hooks at each pipeline stage (`STAGE_*`), exposing read-only
/// package state, mutable LIR when `reads_ir` is set, and emitted artifact paths.
pub(package) struct StageData {
    pub(package) stage: u32,
    pub(package) profile: *const String,
    pub(package) dir: *const String,
    pub(package) os: i32,
    pub(package) isa: i32,
    pub(package) pkg: *const loader::Package,
    pub(package) prog: *mut lir::Package,
    pub(package) artifacts: *const Vector<String>,
}

/// Registered build-hook callback table keyed by target `id`; `reads_ir` forces LIR availability before firing.
pub(package) struct HookSet {
    pub(package) ctx: *mut void,
    pub(package) id: u64,
    pub(package) reads_ir: bool,
    pub(package) run: fn(*mut void, &StageData) bool,
}

static mut G_HOOKS: *const HookSet = null;

/// Install process-wide build hooks until `install(null)`; `h` must stay valid until cleared.
pub(package) fn install(h: *const HookSet) {
    unsafe G_HOOKS = h;
}

pub(package) fn hooks() *const HookSet {
    return unsafe G_HOOKS;
}

pub(package) fn reads_ir() bool {
    return unsafe G_HOOKS != null && unsafe (*G_HOOKS).reads_ir;
}

/// Active build-target identity published to hook callbacks during the current build step.
pub(package) struct Current {
    pub(package) profile: String,
    pub(package) dir: String,
    pub(package) os: i32,
    pub(package) isa: i32,
    pub(package) id: u64,
}

static mut G_CUR: *const Current = null;

/// Mark `c` as the active build context until `end()`; `c` must stay valid until then.
pub(package) fn begin(c: *const Current) {
    unsafe G_CUR = c;
}

pub(package) fn end() {
    unsafe G_CUR = null;
}

pub(package) fn id() u64 {
    if unsafe G_CUR == null {
        return 0;
    }
    return unsafe (*G_CUR).id;
}

pub(package) fn run_stage(stage: u32, p: *const loader::Package, prog: *mut lir::Package) bool {
    let h = unsafe G_HOOKS;
    let c = unsafe G_CUR;
    if h == null || c == null {
        return true;
    }
    let d = StageData {
        stage: stage,
        profile: unsafe &(*c).profile,
        dir: unsafe &(*c).dir,
        os: unsafe (*c).os,
        isa: unsafe (*c).isa,
        pkg: p,
        prog: prog,
        artifacts: null,
    };
    return unsafe (*h).run((*h).ctx, &d);
}

/// Single compiled (or cache-reused) object unit recorded in a `TargetReport`.
pub(package) struct CompileUnit {
    pub(package) object: String,
    pub(package) compiled: bool,
}

/// Per-target build execution summary capturing emitted artifacts, compiled units, link inputs, and timings.
pub(package) struct TargetReport {
    pub(package) artifact: String,
    pub(package) emitted: bool,
    pub(package) units: Vector<CompileUnit>,
    pub(package) link: Vector<String>,
    pub(package) linked: bool,
    pub(package) steps_run: Vector<String>,
    pub(package) transpile_ms: i64,
    pub(package) link_ms: i64,
}

/// Top-level structured build report aggregating every built target and spawned subprocess count.
pub(package) struct Report {
    pub(package) targets: Vector<TargetReport>,
    pub(package) processes: u32,
}

static mut G_REPORT: *mut Report = null;

/// Record build telemetry into `r` until `set_report(null)`; `r` must stay valid until cleared.
pub(package) fn set_report(r: *mut Report) {
    unsafe G_REPORT = r;
}

pub(package) fn report() *mut Report {
    return unsafe G_REPORT;
}

static mut G_NO_PROCESS: bool = false;

pub(package) fn deny_processes(on: bool) {
    unsafe G_NO_PROCESS = on;
}

pub(package) fn may_start_process() bool {
    if unsafe G_NO_PROCESS {
        return false;
    }
    if unsafe G_REPORT != null {
        unsafe (*G_REPORT).processes += 1;
    }
    return true;
}
