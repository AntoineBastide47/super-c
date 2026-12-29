// `build.toml` schema loader, validator, built-in profile definitions (`debug`, `release`, `bench`,
// `test`), and `-O`/`-f` code-generation flag resolution (`CG_*`).
// Unknown sections and keys are hard errors except under `bootstrap = true`.
import driver_shim as shim;
import build_system::toml as toml;
import module::loader as loader;
import utils::errors as diag;
import driver::util as dutil;
import ir::cpu_features as cf;
import utils::diag_codes as dc;

/// Named build profile (`[profile.<name>]`) controlling optimization level, debug info, overflow checks,
/// target features, linker flags, and codegen pass masks (`cg_on` / `cg_off`).
pub(package) struct Profile<'a> {
    pub(package) name: str<'a>,
    pub(package) ldflags: Vector<String>,
    pub(package) link_args: Vector<String>,
    pub(package) strip: bool,
    pub(package) opt: i32,
    pub(package) debug: bool,
    pub(package) lockdep: bool,
    pub(package) overflow_checks: i32,
    pub(package) target_features: Vector<String>,
    pub(package) has_features: bool,
    pub(package) cg_on: u64,
    pub(package) cg_off: u64,
}

pub(package) const OPT_NONE: i32 = -1;
pub(package) const OPT_S: i32 = 4;
pub(package) const OPT_Z: i32 = 5;

pub(package) const CG_OMIT_FRAME_POINTER: u64 = 1;
pub(package) const CG_INLINE: u64 = 2;
pub(package) const CG_INLINE_FUNCTIONS: u64 = 4;
pub(package) const CG_UNROLL: u64 = 8;
pub(package) const CG_UNSWITCH: u64 = 16;
pub(package) const CG_VERSION_LOOPS: u64 = 32;
pub(package) const CG_PROTECT: u64 = 64;
pub(package) const CG_PROTECT_STRONG: u64 = 128;
pub(package) const CG_PROTECT_ALL: u64 = 256;
const CG_PROTECTS: u64 = CG_PROTECT | CG_PROTECT_STRONG | CG_PROTECT_ALL;
pub(package) const CG_ASSOC_MATH: u64 = 512;
pub(package) const CG_RECIP_MATH: u64 = 1024;
pub(package) const CG_FINITE_MATH: u64 = 2048;
pub(package) const CG_NO_SIGNED_ZEROS: u64 = 4096;
pub(package) const CG_FP_CONTRACT: u64 = 8192;
pub(package) const CG_FAST_MATH: u64 = CG_ASSOC_MATH | CG_RECIP_MATH | CG_FINITE_MATH | CG_NO_SIGNED_ZEROS | CG_FP_CONTRACT;
pub(package) const CG_FUNCTION_SECTIONS: u64 = 16384;
pub(package) const CG_DATA_SECTIONS: u64 = 32768;
pub(package) const CG_VECTORIZE: u64 = 65536;
pub(package) const CG_STRICT_ALIASING: u64 = 131072;
pub(package) const CG_NO_PLT: u64 = 262144;
pub(package) const CG_SIBLING_CALLS: u64 = 524288;
pub(package) const CG_CONTRACT_CHECKS: u64 = 1048576;
pub(package) const CG_NO_PROVE: u64 = 2097152;
pub(package) const CG_BLOCK_COUNTS: u64 = 4194304;
pub(package) const CG_FOLD_FUNCTIONS: u64 = 8388608;
pub(package) const CG_RELAXED_ACQUIRE: u64 = 16777216;
pub(package) const CG_BRANCH_HINTS: u64 = 33554432;
pub(package) const CG_SAMPLE_PROFILE: u64 = 67108864;
const fn negated(b: u64) bool {
    return b == CG_NO_SIGNED_ZEROS || b == CG_NO_PLT || b == CG_NO_PROVE;
}

const CG_NAMES: [(str<'static>, u64); 28] = [
    ("omit-frame-pointer", CG_OMIT_FRAME_POINTER),
    ("inline", CG_INLINE),
    ("inline-functions", CG_INLINE_FUNCTIONS),
    ("unroll-loops", CG_UNROLL),
    ("unswitch-loops", CG_UNSWITCH),
    ("version-loops-for-bounds", CG_VERSION_LOOPS),
    ("stack-protector", CG_PROTECT),
    ("stack-protector-strong", CG_PROTECT_STRONG),
    ("stack-protector-all", CG_PROTECT_ALL),
    ("fast-math", CG_FAST_MATH),
    ("associative-math", CG_ASSOC_MATH),
    ("reciprocal-math", CG_RECIP_MATH),
    ("finite-math-only", CG_FINITE_MATH),
    ("signed-zeros", CG_NO_SIGNED_ZEROS),
    ("fp-contract=fast", CG_FP_CONTRACT),
    ("function-sections", CG_FUNCTION_SECTIONS),
    ("data-sections", CG_DATA_SECTIONS),
    ("vectorize", CG_VECTORIZE),
    ("strict-aliasing", CG_STRICT_ALIASING),
    ("plt", CG_NO_PLT),
    ("optimize-sibling-calls", CG_SIBLING_CALLS),
    ("contract-checks", CG_CONTRACT_CHECKS),
    ("prove", CG_NO_PROVE),
    ("block-counts", CG_BLOCK_COUNTS),
    ("fold-functions", CG_FOLD_FUNCTIONS),
    ("relaxed-acquire", CG_RELAXED_ACQUIRE),
    ("branch-hint-check", CG_BRANCH_HINTS),
    ("sample-profile", CG_SAMPLE_PROFILE),
];

const fn cg_bit(name: str) u64 {
    let names: [](str, u64) = CG_NAMES;
    for k in 0..names.len() {
        if names[k].0 == name {
            return names[k].1;
        }
    }
    return 0;
}

const fn cg_put(b: u64, set: bool, on: &mut u64, off: &mut u64) {
    let g = if (b & CG_PROTECTS) != 0 {
        CG_PROTECTS
    } else {
        b
    };
    if set {
        *on = *on & ~g | b;
        *off = *off & ~b | g & ~b;
    } else {
        *off |= g;
        *on &= ~g;
    }
}

pub(package) const fn cg_flag(arg: str, on: &mut u64, off: &mut u64) bool {
    if arg == "-ffp-contract=off" {
        cg_put(CG_FP_CONTRACT, false, on, off);
        return true;
    }
    if arg == "-fno-weak-relaxed-atomics" {
        cg_put(CG_RELAXED_ACQUIRE, true, on, off);
        return true;
    }
    if arg == "-fweak-relaxed-atomics" {
        cg_put(CG_RELAXED_ACQUIRE, false, on, off);
        return true;
    }
    let neg = arg.starts_with("-fno-");
    if !neg && !arg.starts_with("-f") {
        return false;
    }
    let b = cg_bit(
        arg.slice(
            if neg {
                5
            } else {
                2
            },
            arg.len(),
        ),
    );
    if b != 0 {
        cg_put(b, neg == negated(b), on, off);
    }
    return b != 0;
}

pub(package) const fn cg_key(key: str, v: bool, on: &mut u64, off: &mut u64) bool {
    let b = cg_bit(key);
    if b != 0 {
        cg_put(b, v != negated(b), on, off);
    }
    return b != 0;
}

pub(package) const fn opt_flag(arg: str) i32 {
    if arg.len() != 3 || !arg.starts_with("-O") {
        return OPT_NONE;
    }
    let c = arg[2];
    if c >= b'0' && c <= b'3' {
        return c - b'0';
    }
    return if c == b's' {
        OPT_S
    } else if c == b'z' {
        OPT_Z
    } else {
        OPT_NONE
    };
}

pub(package) fn cg_spell(opt: i32, on: u64, off: u64, out: &mut String) {
    if opt == OPT_S {
        out.push_str(" -Os");
    } else if opt == OPT_Z {
        out.push_str(" -Oz");
    } else if opt != OPT_NONE {
        out.format_into(" -O{}", opt);
    }
    let names: [](str, u64) = CG_NAMES;
    for k in 0..names.len() {
        let b = names[k].1;
        let (set, clear) = if negated(b) {
            ((off & b) == b, (on & b) == b)
        } else {
            ((on & b) == b, (off & b) == b && (b & CG_PROTECTS) == 0)
        };
        if b == CG_FP_CONTRACT && clear {
            out.push_str(" -ffp-contract=off");
        } else if set {
            out.format_into(" -f{}", names[k].0);
        } else if clear {
            out.format_into(" -fno-{}", names[k].0);
        }
    }
    if (off & CG_PROTECTS) != 0 && (on & CG_PROTECTS) == 0 {
        out.push_str(" -fno-stack-protector");
    }
}

pub(package) const fn cg_effective(opt: i32, on: u64, off: u64) u64 {
    let mut f: u64 = 0;
    if opt > 0 {
        f |= CG_OMIT_FRAME_POINTER | CG_INLINE | CG_FUNCTION_SECTIONS | CG_DATA_SECTIONS | CG_FOLD_FUNCTIONS;
    }
    if opt >= 2 {
        f |= CG_INLINE_FUNCTIONS;
    }
    if opt == 2 || opt == 3 {
        f |= CG_UNROLL;
    }
    if opt >= 2 && opt != OPT_Z {
        f |= CG_VECTORIZE;
    }
    if opt == 2 || opt == 3 {
        f |= CG_VERSION_LOOPS;
    }
    if opt == 3 {
        f |= CG_UNSWITCH;
    }
    if opt >= 2 {
        f |= CG_STRICT_ALIASING | CG_SIBLING_CALLS;
    }
    let mut res = (f | on) & ~off;
    if (res & CG_SAMPLE_PROFILE) != 0 {
        res &= ~CG_OMIT_FRAME_POINTER;
    }
    return res;
}

pub(package) const fn link_gc(cg: u64, macho: bool) str<'static> {
    if (cg & (CG_FUNCTION_SECTIONS | CG_DATA_SECTIONS)) == 0 {
        return "";
    }
    return if macho {
        "-Wl,-dead_strip"
    } else {
        "-Wl,--gc-sections"
    };
}

pub(package) const fn link_fold(cg: u64) str<'static> {
    if (cg & CG_FOLD_FUNCTIONS) == 0 || link_gc(cg, false).len() == 0 {
        return "";
    }
    return "-Wl,--icf=safe";
}

/// Additional binary target declared under `[bins]` mapping an executable `name` to its entry `root`.
pub(package) struct BinTarget {
    pub(package) name: String,
    pub(package) root: String,
}

/// Custom pre-build or post-build command step with declared `inputs`/`outputs` for timestamp caching.
pub(package) struct Step {
    pub(package) name: String,
    pub(package) argv: Vector<String>,
    pub(package) inputs: Vector<String>,
    pub(package) outputs: Vector<String>,
    pub(package) env: Vector<String>,
    pub(package) cache: bool,
}

/// User-defined `super-c run <name>` command alias declared under `[commands]`.
pub(package) struct Command<'a> {
    pub(package) name: str<'a>,
    pub(package) run: Vector<String>,
    pub(package) needs_build: bool,
    pub(package) env_k: Vector<String>,
    pub(package) env_v: Vector<String>,
}

/// Validated `build.toml` project manifest holding target defaults, profiles, bins, steps, dependencies,
/// and lint/codegen overrides consumed by the build system and LSP.
pub(package) struct Manifest<'a> {
    pub(package) arch: i32,
    pub(package) target: i32,
    pub(package) toml: Vector<toml::TomlItem>,
    pub(package) bin: String,
    pub(package) root: String,
    pub(package) out_dir: String,
    pub(package) test_dir: String,
    pub(package) bench_dir: String,
    pub(package) ldflags: Vector<String>,
    pub(package) ldlibs: Vector<String>,
    pub(package) jobs: u32,
    pub(package) ce_steps: u32,
    pub(package) ce_mem: u64,
    pub(package) prove_steps: u32,
    pub(package) std_internals: bool,
    pub(package) default_profile: String,
    pub(package) profiles: Vector<Profile<'a>>,
    pub(package) commands: Vector<Command<'a>>,
    pub(package) bins: Vector<BinTarget>,
    pub(package) lib_name: String,
    pub(package) lib_root: String,
    pub(package) lib_static: bool,
    pub(package) lib_shared: bool,
    pub(package) lib_exports_c: bool,
    pub(package) shards: Vector<loader::ShardRule>,
    pub(package) target_features: Vector<String>,
    pub(package) target_cpu: String,
    pub(package) simd_width: u32,
    pub(package) simd_dispatch: String,
    pub(package) tools: Vector<String>,
    pub(package) tools_compiler: String,
    pub(package) hooks: Vector<String>,
    pub(package) steps: Vector<Step>,
    pub(package) lint_exclude: Vector<String>,
    pub(package) no_trusted_code: Vector<String>,
    pub(package) forbid_capabilities: Vector<String>,
    pub(package) doc_name: String,
    pub(package) doc_out_dir: String,
    pub(package) doc_wasm: String,
    pub(package) doc_include: Vector<String>,
    pub(package) doc_std: bool,
    pub(package) doc_private: bool,
    pub(package) doc_markdown: bool,
    pub(package) doc_llms: bool,
    pub(package) doc_llms_set: bool,
    pub(package) src_id: u64,
    pub(package) mtime: i64,
}

// Bootstrap constraint: the release compiler dispatches generic `Free` to a named `free` symbol.
extend Manifest as Free {
    pub fn free(self: &mut Self) {
        self.toml.free();
        self.bin.free();
        self.root.free();
        self.out_dir.free();
        self.test_dir.free();
        self.bench_dir.free();
        self.ldflags.free();
        self.ldlibs.free();
        self.default_profile.free();
        self.profiles.free();
        self.commands.free();
        self.bins.free();
        self.lib_name.free();
        self.lib_root.free();
        self.shards.free();
        self.target_features.free();
        self.target_cpu.free();
        self.simd_dispatch.free();
        self.tools.free();
        self.tools_compiler.free();
        self.hooks.free();
        self.steps.free();
        self.lint_exclude.free();
        self.no_trusted_code.free();
        self.forbid_capabilities.free();
        self.doc_name.free();
        self.doc_out_dir.free();
        self.doc_wasm.free();
        self.doc_include.free();
    }
}

extend Profile {
    fn new(name: str) Self {
        return Profile {
            name: name,
            ldflags: Vector::<String>::new(),
            link_args: Vector::<String>::new(),
            strip: false,
            opt: OPT_NONE,
            debug: false,
            lockdep: false,
            overflow_checks: -1,
            target_features: Vector::<String>::new(),
            has_features: false,
            cg_on: 0,
            cg_off: 0,
        };
    }

    pub(package) const fn arith_wraps(self: &Self) bool {
        return wraps(self.overflow_checks, self.opt);
    }
}

pub(package) const fn wraps(checks: i32, _opt: i32) bool {
    return checks == 0;
}

pub(package) fn builtins_only<'a>() Manifest<'a> {
    let mut m = Manifest::new();
    m.add_builtin_profiles();
    return m;
}

pub(package) const fn project_path(path: str) bool {
    if path.len() == 0 || path.byte_at(0) == b'/' || path.byte_at(0) == b'\\' || path.find(":") >= 0 {
        return false;
    }
    for seg in path.split("/") {
        if seg == ".." {
            return false;
        }
    }
    return true;
}

fn check_steps(steps: &Vector<Step>, errs: &mut diag::Errors) {
    for i in 0..steps.len() {
        let st = &steps[i];
        let nm = st.name.as_str();
        if st.argv.len() == 0 || st.argv[0].len() == 0 {
            errs.emit(dc::MANIFEST_ERROR, 0, 1, format("[step.{}] needs an 'argv' that names its program", nm));
        }
        if st.outputs.len() == 0 {
            errs.emit(dc::MANIFEST_ERROR, 0, 1, format("[step.{}] needs 'outputs': the files it writes", nm));
        }
        for k in 0..st.inputs.len() + st.outputs.len() {
            let f = if k < st.inputs.len() {
                st.inputs[k].as_str()
            } else {
                st.outputs[k - st.inputs.len()].as_str()
            };
            if !project_path(f) {
                errs.emit(dc::MANIFEST_ERROR, 0, 1, format("[step.{}]: '{}' is not a path inside the project", nm, f));
            }
        }
        for k in 0..st.env.len() {
            let e = st.env[k].as_str();
            if e.len() == 0 || e.find("=") >= 0 {
                errs.emit(
                    dc::MANIFEST_ERROR,
                    0,
                    1,
                    format("[step.{}]: '{}' is not an environment variable name", nm, e),
                );
            }
        }
        for k in 0..st.outputs.len() {
            let o = st.outputs[k].as_str();
            for j in 0..steps.len() {
                if j < i && steps[j].outputs.contains(&st.outputs[k]) {
                    errs.emit(
                        dc::MANIFEST_ERROR,
                        0,
                        1,
                        format("[step.{}] and [step.{}] both write '{}'", steps[j].name.as_str(), nm, o),
                    );
                }
                if j <= i && steps[j].inputs.contains(&st.outputs[k]) {
                    errs.emit(
                        dc::MANIFEST_ERROR,
                        0,
                        1,
                        format(
                            "[step.{}] reads '{}', which [step.{}] writes: a step reads only what earlier steps write",
                            steps[j].name.as_str(),
                            o,
                            nm,
                        ),
                    );
                }
            }
        }
    }
}

fn take_arr(it: &toml::TomlItem, errs: &mut diag::Errors, dst: &mut Vector<String>) {
    if it.val.kind != toml::TV_ARR {
        errs.emit(
            dc::EXPECTS_ARRAY_STRINGS,
            it.at,
            it.key.len() as u32,
            format("'{}' expects an array of strings", it.key.as_str()),
        );
        return;
    }
    dst.clear();
    for i in 0..it.val.arr.len() {
        dst.push(it.val.arr.at(i).clone());
    }
}

fn norm_conv_dir(dir: &mut String, key: str, errs: &mut diag::Errors) {
    while dir.len() > 1 && dir.as_str()[dir.len() - 1] == b'/' {
        dir.truncate(dir.len() - 1);
    }
    let s = dir.as_str();
    let mut bad = s.len() == 0 || s[0] == b'/';
    for i in 0..s.len() {
        if s[i] == b'.' && i + 1 < s.len() && s[i + 1] == b'.' {
            bad = true;
        }
        if s[i] == b'\\' {
            bad = true;
        }
    }
    if bad {
        errs.emit(
            dc::MUST_PLAIN_WORKSPACE_RELATIVE_DIRECTORY_GOT,
            0,
            1,
            format("'{}' must be a plain workspace-relative directory, got '{}'", key, s),
        );
    }
}

// Must stay in exact `Mode` declaration order after `MODE_DEFAULT` in `src/main.spc`;
// `main` dispatches index `k` to `Mode(k + 1)` and `[command.NAME]` cannot shadow these names.
const COMMANDS: [str<'static>; 22] = [
    "build",
    "release",
    "fmt",
    "lint",
    "command",
    "run",
    "clean",
    "test",
    "bench",
    "lsp",
    "new",
    "init",
    "vendor",
    "bindgen",
    "tool-server",
    "update",
    "audit",
    "api",
    "hotspot",
    "lir",
    "doc",
    "inspect",
];

/// Return `name`'s index in `COMMANDS` (`Mode` order after `MODE_DEFAULT`), or `-1` if not built-in.
pub(package) const fn subcommand_index(name: str) i32 {
    let names: []str = COMMANDS;
    for k in 0..names.len() {
        if names[k] == name {
            return k as i32;
        }
    }
    return -1;
}

fn unknown(errs: &mut diag::Errors, bootstrap: bool, at: u32, len: u32, msg: String) {
    if !bootstrap {
        errs.emit(dc::MANIFEST_ERROR, at, len, msg);
    }
}

fn set_str(it: &toml::TomlItem, errs: &mut diag::Errors, dst: &mut String) {
    if it.val.kind != toml::TV_STR {
        errs.emit(dc::EXPECTS_STRING, it.at, it.key.len() as u32, format("'{}' expects a string", it.key.as_str()));
        return;
    }
    *dst = it.val.s.clone();
}

fn set_u32(it: &toml::TomlItem, errs: &mut diag::Errors, dst: &mut u32) {
    if it.val.kind != toml::TV_INT || it.val.i < 0 || it.val.i > 4294967295 {
        errs.emit(
            dc::EXPECTS_NON_NEGATIVE_INTEGER,
            it.at,
            it.key.len() as u32,
            format("'{}' expects a non-negative integer", it.key.as_str()),
        );
        return;
    }
    *dst = it.val.i as u32;
}

fn set_bool(it: &toml::TomlItem, errs: &mut diag::Errors, dst: &mut bool) {
    if it.val.kind != toml::TV_BOOL {
        errs.emit(
            dc::EXPECTS_TRUE_FALSE,
            it.at,
            it.key.len() as u32,
            format("'{}' expects true or false", it.key.as_str()),
        );
        return;
    }
    *dst = it.val.b;
}

/// Load and validate `path`, applying built-in profiles and defaults; prints diagnostics on failure.
/// When `bootstrap` is true, unknown sections and keys are ignored so an older release compiler can
/// build a newer tree; the newly built compiler reads the same manifest strictly.
pub(package) fn load(path: str, bootstrap: bool) Option<Manifest> {
    let mut mt: i64 = 0;
    let src_opt = loader::read_file_mt(path, &mut mt);
    if src_opt.is_none() {
        eprintln("build: cannot read '{}'", path);
        return None;
    }
    let src = src_opt.unwrap();
    let (mo, errs) = parse_check(&src, path, bootstrap);
    if mo.is_none() {
        return mo;
    }
    let mut m = mo.unwrap();
    m.src_id = dutil::str_id(&src);
    m.mtime = mt;
    return Some(m);
}

/// Parse and validate `src`, returning `(manifest, errors)`.
/// Non-empty `file` finalizes and logs diagnostics; empty `file` keeps raw spans for the LSP.
pub(package) fn parse_check<'a>(src: str, file: str, bootstrap: bool) (Option<Manifest<'a>>, diag::Errors) {
    let mut errs = diag::Errors::new();
    let items_opt = toml::parse_into(src, &mut errs);
    if items_opt.is_none() {
        if file.len() != 0 {
            errs.finalize(src, file);
            errs.log();
        }
        return (Option::<Manifest>::None, errs);
    }

    let mut m = Manifest::new();
    m.add_builtin_profiles();
    let items = items_opt.unwrap();
    let mut rejected = Vector::<String>::new();
    let mut saw_lib = false;
    for x in 0..items.len() {
        let it = items.at(x);
        let sec = it.section.as_str();
        let key = it.key.as_str();
        if key.len() == 0 {
            if sec == "lib" {
                saw_lib = true;
            }
            continue;
        }
        if sec == "" {
            if key == "bin" {
                set_str(it, &mut errs, &mut m.bin);
            } else if key == "root" {
                set_str(it, &mut errs, &mut m.root);
            } else if key == "out-dir" {
                set_str(it, &mut errs, &mut m.out_dir);
            } else if key == "test-dir" {
                set_str(it, &mut errs, &mut m.test_dir);
            } else if key == "bench-dir" {
                set_str(it, &mut errs, &mut m.bench_dir);
            } else if key == "ldflags" {
                take_arr(it, &mut errs, &mut m.ldflags);
            } else if key == "ldlibs" {
                take_arr(it, &mut errs, &mut m.ldlibs);
            } else if key == "jobs" {
                set_u32(it, &mut errs, &mut m.jobs);
            } else if key == "const-eval-steps" {
                set_u32(it, &mut errs, &mut m.ce_steps);
            } else if key == "prove-steps" {
                set_u32(it, &mut errs, &mut m.prove_steps);
            } else if key == "const-eval-memory" {
                if it.val.kind != toml::TV_INT || it.val.i < 0 {
                    errs.emit(
                        dc::CONST_EVAL_MEMORY_EXPECTS_NON_NEGATIVE,
                        it.at,
                        key.len() as u32,
                        format("'const-eval-memory' expects a non-negative integer (bytes)"),
                    );
                } else {
                    m.ce_mem = it.val.i as u64;
                }
            } else if key == "std_internals" {
                set_bool(it, &mut errs, &mut m.std_internals);
            } else if key == "lint-exclude" {
                take_arr(it, &mut errs, &mut m.lint_exclude);
                for k in 0..m.lint_exclude.len() {
                    let d = m.lint_exclude[k].as_str();
                    if !project_path(d) {
                        errs.emit(
                            dc::MANIFEST_ERROR,
                            it.at,
                            key.len() as u32,
                            format("'lint-exclude': '{}' is not a path inside the project", d),
                        );
                    }
                }
            } else if key == "no-trusted-code" {
                take_arr(it, &mut errs, &mut m.no_trusted_code);
            } else if key == "forbid-capabilities" {
                take_arr(it, &mut errs, &mut m.forbid_capabilities);
            } else if key == "default-profile" {
                set_str(it, &mut errs, &mut m.default_profile);
            } else if key == "target-features" {
                take_arr(it, &mut errs, &mut m.target_features);
            } else if key == "target-cpu" {
                set_str(it, &mut errs, &mut m.target_cpu);
            } else if key == "simd-width" {
                set_u32(it, &mut errs, &mut m.simd_width);
                if m.simd_width != 256 && m.simd_width != 512 {
                    errs.emit(
                        dc::SIMD_WIDTH_EXPECTS_256_512,
                        it.at,
                        key.len() as u32,
                        format("'simd-width' expects 256 or 512"),
                    );
                }
            } else if key == "simd-dispatch" {
                set_str(it, &mut errs, &mut m.simd_dispatch);
                let mut e9 = String::new();
                if !cf::dispatch_ok(&m.simd_dispatch, &mut e9) {
                    errs.emit(dc::MANIFEST_ERROR, it.at, key.len() as u32, e9);
                }
            } else {
                unknown(&mut errs, bootstrap, it.at, key.len() as u32, format("unknown key '{}'", key));
            }
        } else if sec.starts_with("profile.") && sec.len() > 8 {
            let name = sec.slice(8, sec.len());
            let mut pi = m.profile_index(name);
            if pi < 0 {
                m.profiles.push(Profile::new(name));
                pi = m.profiles.len() as i64 - 1;
            }
            let p = &mut m.profiles[pi as usize];
            if key == "ldflags" {
                take_arr(it, &mut errs, &mut p.ldflags);
            } else if key == "link-args" {
                take_arr(it, &mut errs, &mut p.link_args);
            } else if key == "opt-level" {
                let mut lvl: i32 = -1;
                if it.val.kind == toml::TV_INT && it.val.i >= 0 && it.val.i <= 3 {
                    lvl = it.val.i as i32;
                } else if it.val.kind == toml::TV_STR {
                    let v = it.val.s.as_str();
                    if v.len() == 1 && v[0] >= b'0' && v[0] <= b'3' {
                        lvl = v[0] - b'0';
                    } else if v == "s" {
                        lvl = OPT_S;
                    } else if v == "z" {
                        lvl = OPT_Z;
                    }
                }
                if lvl < 0 {
                    errs.emit(
                        dc::OPT_LEVEL_EXPECTS_0_1_2,
                        it.at,
                        key.len() as u32,
                        format("'opt-level' expects 0, 1, 2, 3, \"s\" or \"z\""),
                    );
                } else {
                    p.opt = lvl;
                }
            } else if key == "strip" {
                set_bool(it, &mut errs, &mut p.strip);
            } else if key == "debug" {
                set_bool(it, &mut errs, &mut p.debug);
            } else if key == "lockdep" {
                set_bool(it, &mut errs, &mut p.lockdep);
            } else if key == "target-features" {
                take_arr(it, &mut errs, &mut p.target_features);
                p.has_features = true;
            } else if key == "overflow-checks" {
                let mut on = false;
                set_bool(it, &mut errs, &mut on);
                p.overflow_checks = on as i32;
            } else if key == "fp-contract" {
                let v = it.val.s.as_str();
                if it.val.kind != toml::TV_STR || v != "fast" && v != "off" {
                    errs.emit(
                        dc::FP_CONTRACT_EXPECTS_FAST_OFF,
                        it.at,
                        key.len() as u32,
                        format("'fp-contract' expects \"fast\" or \"off\""),
                    );
                } else {
                    cg_put(CG_FP_CONTRACT, v == "fast", &mut p.cg_on, &mut p.cg_off);
                }
            } else if cg_bit(key) != 0 {
                let mut on = false;
                set_bool(it, &mut errs, &mut on);
                let _ = cg_key(key, on, &mut p.cg_on, &mut p.cg_off);
            } else {
                unknown(&mut errs, bootstrap, it.at, key.len() as u32, format("unknown profile key '{}'", key));
            }
        } else if sec.starts_with("command.") && sec.len() > 8 {
            let name = sec.slice(8, sec.len());
            if subcommand_index(name) >= 0 {
                let mut seen = false;
                for r in 0..rejected.len() {
                    if rejected.at(r).as_str() == name {
                        seen = true;
                    }
                }
                if !seen {
                    rejected.push(String::from_str(name));
                    errs.emit(
                        dc::BUILT_SUBCOMMAND_CANNOT_OVERRIDDEN_PICK_ANOTHER,
                        it.at,
                        sec.len() as u32,
                        format(
                            "'{}' is a built-in subcommand and cannot be overridden; pick another command name",
                            name,
                        ),
                    );
                }
                continue;
            }
            let mut ci = m.command_index(name);
            if ci < 0 {
                m.commands.push(
                    Command {
                        name: name,
                        run: Vector::<String>::new(),
                        needs_build: false,
                        env_k: Vector::<String>::new(),
                        env_v: Vector::<String>::new(),
                    },
                );
                ci = m.commands.len() as i64 - 1;
            }
            let c = &mut m.commands[ci as usize];
            if key == "run" {
                take_arr(it, &mut errs, &mut c.run);
            } else if key == "needs-build" {
                set_bool(it, &mut errs, &mut c.needs_build);
            } else if key == "env" {
                if it.val.kind != toml::TV_TBL {
                    errs.emit(
                        dc::ENV_EXPECTS_INLINE_TABLE_STRINGS,
                        it.at,
                        3,
                        format("'env' expects an inline table of strings"),
                    );
                } else {
                    for e in 0..it.val.tbl.len() {
                        c.env_k.push(it.val.tbl.at(e).k.clone());
                        c.env_v.push(it.val.tbl.at(e).v.clone());
                    }
                }
            } else {
                unknown(&mut errs, bootstrap, it.at, key.len() as u32, format("unknown command key '{}'", key));
            }
        } else if sec == "shards" || sec == "instance-shards" {
            if it.val.kind != toml::TV_INT || it.val.i < 1 || it.val.i > 255 {
                errs.emit(
                    dc::EXPECTS_COUNT_1_255,
                    it.at,
                    key.len() as u32,
                    format("'[{}]' expects a count from 1 to 255", sec),
                );
            } else {
                let mut ri = m.shards.len();
                for i in 0..m.shards.len() {
                    if m.shards.at(i).module.as_str() == key {
                        ri = i;
                    }
                }
                if ri == m.shards.len() {
                    m.shards.push(loader::ShardRule { module: String::from_str(key), tus: 1, insts: 1 });
                }
                if sec == "shards" {
                    m.shards.index_mut(ri).tus = it.val.i as u32;
                } else {
                    m.shards.index_mut(ri).insts = it.val.i as u32;
                }
            }
        } else if sec == "lib" {
            saw_lib = true;
            if key == "name" {
                set_str(it, &mut errs, &mut m.lib_name);
            } else if key == "root" {
                set_str(it, &mut errs, &mut m.lib_root);
            } else if key == "exports" {
                let mut e = String::new();
                set_str(it, &mut errs, &mut e);
                if e.as_str() == "c" {
                    m.lib_exports_c = true;
                } else if e.as_str() != "all" {
                    errs.emit(
                        dc::MANIFEST_ERROR,
                        it.at,
                        key.len() as u32,
                        format("[lib] exports takes \"all\" or \"c\", got '{}'", e.as_str()),
                    );
                }
            } else if key == "type" {
                let mut kinds = Vector::<String>::new();
                take_arr(it, &mut errs, &mut kinds);
                for k in 0..kinds.len() {
                    let kind = kinds.at(k).as_str();
                    if kind == "static" {
                        m.lib_static = true;
                    } else if kind == "shared" {
                        m.lib_shared = true;
                    } else {
                        errs.emit(
                            dc::UNKNOWN_LIBRARY_TYPE_STATIC_SHARED,
                            it.at,
                            4,
                            format("unknown library type '{}' (static | shared)", kind),
                        );
                    }
                }
            } else {
                unknown(&mut errs, bootstrap, it.at, key.len() as u32, format("unknown [lib] key '{}'", key));
            }
        } else if sec == "forbid-capabilities" {
            let mut caps = Vector::<String>::new();
            take_arr(it, &mut errs, &mut caps);
            if caps.len() != 0 {
                let mut rule = String::from_str(key);
                rule.push_byte(b'=');
                for ci in 0..caps.len() {
                    if ci != 0 {
                        rule.push_byte(b',');
                    }
                    rule.push_str(caps.at(ci).as_str());
                }
                m.forbid_capabilities.push(rule);
            }
        } else if sec == "tools" {
            if key == "analyzers" {
                take_arr(it, &mut errs, &mut m.tools);
            } else if key == "compiler" {
                set_str(it, &mut errs, &mut m.tools_compiler);
            } else if key == "hooks" {
                take_arr(it, &mut errs, &mut m.hooks);
            } else {
                unknown(&mut errs, bootstrap, it.at, key.len() as u32, format("unknown [tools] key '{}'", key));
            }
        } else if sec.starts_with("step.") && sec.len() > 5 {
            let name = sec.slice(5, sec.len());
            let mut si = m.steps.len();
            for i in 0..m.steps.len() {
                if m.steps[i].name.as_str() == name {
                    si = i;
                }
            }
            if si == m.steps.len() {
                m.steps.push(
                    Step {
                        name: String::from_str(name),
                        argv: Vector::<String>::new(),
                        inputs: Vector::<String>::new(),
                        outputs: Vector::<String>::new(),
                        env: Vector::<String>::new(),
                        cache: true,
                    },
                );
            }
            let st = &mut m.steps[si];
            if key == "argv" {
                take_arr(it, &mut errs, &mut st.argv);
            } else if key == "inputs" {
                take_arr(it, &mut errs, &mut st.inputs);
            } else if key == "outputs" {
                take_arr(it, &mut errs, &mut st.outputs);
            } else if key == "env" {
                take_arr(it, &mut errs, &mut st.env);
            } else if key == "cache" {
                set_bool(it, &mut errs, &mut st.cache);
            } else {
                unknown(&mut errs, bootstrap, it.at, key.len() as u32, format("unknown [step.{}] key '{}'", name, key));
            }
        } else if sec == "doc" {
            if key == "name" {
                set_str(it, &mut errs, &mut m.doc_name);
            } else if key == "out-dir" {
                set_str(it, &mut errs, &mut m.doc_out_dir);
            } else if key == "playground-wasm" {
                set_str(it, &mut errs, &mut m.doc_wasm);
            } else if key == "include" {
                take_arr(it, &mut errs, &mut m.doc_include);
                for k in 0..m.doc_include.len() {
                    let d = m.doc_include[k].as_str();
                    if !project_path(d) {
                        errs.emit(
                            dc::MANIFEST_ERROR,
                            it.at,
                            key.len() as u32,
                            format("[doc] 'include': '{}' is not a path inside the project", d),
                        );
                    }
                }
            } else if key == "std" {
                set_bool(it, &mut errs, &mut m.doc_std);
            } else if key == "private" {
                set_bool(it, &mut errs, &mut m.doc_private);
            } else if key == "markdown" {
                set_bool(it, &mut errs, &mut m.doc_markdown);
            } else if key == "llms-txt" {
                set_bool(it, &mut errs, &mut m.doc_llms);
                m.doc_llms_set = true;
            } else {
                unknown(&mut errs, bootstrap, it.at, key.len() as u32, format("unknown [doc] key '{}'", key));
            }
        } else if sec.starts_with("bin.") && sec.len() > 4 {
            let name = sec.slice(4, sec.len());
            let mut bi: i64 = -1;
            for i in 0..m.bins.len() {
                if m.bins.at(i).name.as_str() == name {
                    bi = i as i64;
                }
            }
            if bi < 0 {
                m.bins.push(BinTarget { name: String::from_str(name), root: String::new() });
                bi = m.bins.len() as i64 - 1;
            }
            if key == "root" {
                set_str(it, &mut errs, &mut m.bins[bi as usize].root);
            } else {
                unknown(&mut errs, bootstrap, it.at, key.len() as u32, format("unknown [bin.{}] key '{}'", name, key));
            }
        } else {
            unknown(&mut errs, bootstrap, it.at, key.len() as u32, format("unknown section '{}'", sec));
        }
    }
    m.toml = items;
    if m.out_dir.len() == 0 {
        m.out_dir.push_str("build");
    }
    if m.tools_compiler.len() == 0 {
        m.tools_compiler.push_str("vendor/superc");
    }
    if m.test_dir.len() == 0 {
        m.test_dir.push_str("tests");
    }
    if m.bench_dir.len() == 0 {
        m.bench_dir.push_str("bench");
    }
    norm_conv_dir(&mut m.test_dir, "test-dir", &mut errs);
    norm_conv_dir(&mut m.bench_dir, "bench-dir", &mut errs);
    if m.default_profile.len() == 0 {
        m.default_profile.push_str("debug");
    }
    if saw_lib {
        if m.lib_root.len() == 0 {
            m.lib_root.push_str("src/lib.spc");
        }
        if m.lib_name.len() == 0 {
            if m.bin.len() != 0 {
                m.lib_name.push_string(&m.bin);
            } else {
                errs.emit(
                    dc::LIB_NEEDS_NAME_WHEN_MANIFEST_DECLARES,
                    0,
                    1,
                    format("[lib] needs a 'name' when the manifest declares no 'bin'"),
                );
            }
        }
        if !m.lib_static && !m.lib_shared {
            m.lib_static = true;
        }
    }
    if m.root.len() == 0 && saw_lib {
        m.root.push_string(&m.lib_root);
    }
    if m.bin.len() == 0 && !saw_lib {
        errs.emit(
            dc::MISSING_REQUIRED_KEY_BIN_LIB_SECTION,
            0,
            1,
            format("missing required key 'bin' (or a [lib] section)"),
        );
    }
    if m.root.len() == 0 {
        errs.emit(dc::MISSING_REQUIRED_KEY_ROOT, 0, 1, format("missing required key 'root'"));
    }
    for i in 0..m.bins.len() {
        if m.bins.at(i).root.len() == 0 {
            errs.emit(dc::BIN_NEEDS_ROOT, 0, 1, format("[bin.{}] needs a 'root'", m.bins.at(i).name.as_str()));
        }
        if m.bins.at(i).name.as_str() == m.bin.as_str() {
            errs.emit(
                dc::BIN_COLLIDES_MANIFEST_S_PRIMARY_BIN,
                0,
                1,
                format("[bin.{}] collides with the manifest's primary 'bin'", m.bins.at(i).name.as_str()),
            );
        }
    }
    check_steps(&m.steps, &mut errs);
    if m.profile_index(&m.default_profile) < 0 {
        errs.emit(
            dc::DEFAULT_PROFILE_NOT_DEFINED,
            0,
            1,
            format("default-profile '{}' is not defined", m.default_profile.as_str()),
        );
    }
    if errs.has_errors() {
        if file.len() != 0 {
            errs.finalize(src, file);
            errs.log();
        }
        return (Option::<Manifest>::None, errs);
    }
    return (Option::<Manifest>::Some(m), errs);
}

extend Manifest {
    const fn new<'a>() Manifest<'a> {
        return Manifest { arch: unsafe shim::sc_host_arch(), target: unsafe shim::sc_host_platform() };
    }

    pub(package) const fn profile_index(self: &Self, name: str) i64 {
        for i in 0..self.profiles.len() {
            if self.profiles.at(i).name == name {
                return i as i64;
            }
        }
        return -1;
    }

    pub(package) const fn override_profiles(self: &mut Self, opt: i32, on: u64, off: u64) {
        for i in 0..self.profiles.len() {
            let p = &mut self.profiles[i];
            if opt != OPT_NONE {
                p.opt = opt;
            }
            p.cg_on = p.cg_on & ~off | on;
            p.cg_off = p.cg_off & ~on | off;
        }
    }

    pub(package) const fn command_index(self: &Self, name: str) i64 {
        for i in 0..self.commands.len() {
            if self.commands.at(i).name == name {
                return i as i64;
            }
        }
        return -1;
    }

    fn add_builtin_profiles(self: &mut Self) {
        {
            let mut p = Profile::new("debug");
            p.opt = 0;
            p.debug = true;
            self.profiles.push(p);
        }
        {
            let mut p = Profile::new("release");
            p.strip = true;
            p.opt = 3;
            self.profiles.push(p);
        }
        {
            let mut p = Profile::new("bench");
            p.opt = 3;
            p.debug = true;
            self.profiles.push(p);
        }
        {
            let mut p = Profile::new("test");
            p.opt = 1;
            self.profiles.push(p);
        }
    }
}
