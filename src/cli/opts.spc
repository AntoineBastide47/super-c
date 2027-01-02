// Shared CLI option parsing, project path discovery, and usage text.
import driver::util as *;
import stdio;
import ast::ast as *;
import std::platform::fs;
import std::platform::path;
import std::platform::process;
import target::table as tgt;
import driver::extc as *;
import driver::test as *;
import driver::emit as *;
import build_system::manifest as bman;
import driver::taskctl as tctl;
import ir::cpu_features as cf;

pub(package) fn dir_entries(dir: str) Option<Vector<String>> {
    let lo = list_dir(dir, false);
    if lo.is_none() {
        return lo;
    }
    let mut names = lo.unwrap();
    names.sort();
    return Some(names);
}

pub(package) fn project_paths() Vector<String> {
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

pub(package) fn has_manifest(dir: str) bool {
    let mut man = String::from_str(dir);
    man.push_str("/build.toml");
    return fs::stat(&man).map(|m: fs::Metadata| m.kind != fs::FileKind::Dir).unwrap_or(false);
}

pub(package) const fn under_any(path: str, dirs: &Vector<String>) bool {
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

pub(package) fn spc_collect_in(dir: str, cmd: str, files: &mut Vector<String>, nested: *mut Vector<String>) i32 {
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

// Cross-subcommand CLI flags parsed once before mode-specific argument handling and dispatch.
pub(package) struct CommonOpts {
    pub(package) ce_steps: u32,
    pub(package) ce_mem: u64,
    pub(package) target: i32,
    pub(package) arch: i32,
    pub(package) bootstrap_tags: bool,
    pub(package) lint: bool,
    pub(package) deny_warnings: bool,
    pub(package) bad: bool, // set on any unrecognized flag or invalid value
    pub(package) rejected: String,
    pub(package) target_features: String,
    pub(package) target_cpu: String,
    pub(package) simd_width: u32,
    pub(package) simd_dispatch: String,
    pub(package) opt: i32,
    pub(package) cg_on: u64, // bitmask of explicitly enabled codegen passes
    pub(package) cg_off: u64, // bitmask of explicitly disabled codegen passes
    pub(package) no_trusted_code: Vector<String>,
    pub(package) forbid_capabilities: Vector<String>,
    pub(package) diag_json: bool,
    pub(package) diag_json_path: String,
}

extend CommonOpts {
    pub(package) fn reject(self: &mut Self, arg: str) {
        if self.rejected.len() == 0 {
            self.rejected.push_str(arg);
        }
        self.bad = true;
    }

    pub(package) fn common_flag(self: &mut Self, arg: str) bool {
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
        } else if arg == "-Werror" || arg == "--deny-warnings" {
            self.deny_warnings = true;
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

// Build-profile, output directory, target selection, and parallelism flags shared by build-like subcommands.
pub(package) struct BuildOpts<'a> {
    pub(package) profile: str<'a>,
    pub(package) out_dir: str<'a>,
    pub(package) sysroot: str<'a>,
    pub(package) jobs: u32, // 0 means auto-detect via `bsys::cpu_count()`
    pub(package) bin_sel: str<'a>,
    pub(package) lib_sel: bool,
}

extend<'a> BuildOpts<'a> {
    pub(package) const fn build_flag(self: &mut Self, co: &mut CommonOpts, arg: str<'a>) bool {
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

pub(package) fn canon_cwd() String {
    return fs::realpath(".").unwrap_or(String::from_str("."));
}

pub(package) fn chdir_to_manifest() {
    if let Some(dir) = nearest_manifest() {
        let _ = process::set_current_dir(&dir);
    }
}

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

pub(package) fn print_usage(out: *mut stdio::FILE) {
    unsafe stdio::fputs(
        M"(super-c — a systems language that compiles to native code and to readable C

USAGE:
    super-c <command> [options]

COMMANDS:
    build   [<dir/file>]   compile and link a binary (uses build.toml if no file; --emit-c: its C)
    release [<dir/file>]   like build, with the release profile (opt-level 3, stripped)
    run                    build the project and run its binary
    test [<file>]          build and run the test suite (tests/ by convention), or a file's @test functions
    bench [<file>]         build and run benchmarks (bench/ by convention, or one .spc file)
    command <name>         run a [command.NAME] from build.toml
    clean [--full]         sweep the global cache and build/ (--full: delete build/ instead)
    fmt  [<path>...]       format source in place (or verify with --check)
    lint [<path>...]       report lint warnings (apply fixes with --fix)
    lsp [install|uninstall] run the language server over stdio (in a terminal, install editor LSP)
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
    doc [<path>...]        generate static HTML/Markdown docs (auto-includes src/, docs/, and llms.txt;
                           --include=PATH: add .spc/.md file or dir; --open: open in browser; --test: doc-tests;
                           --check: verify links; --inventory/--excuses/--strip: comment tools)
    inspect [<file>]       dump unoptimized LIR, optimized LIR, and disassembled machine code in memory
                           (--lir, --opt-lir, --asm, --std, --fn=NAME, --json, -o <path>, -O0..-O3, --target/--arch)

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
    --target-feature=L     CPU features: +name enables, -name disables (wasm32: simd128, relaxed-simd, atomics)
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
    -Werror, --deny-warnings  promote all warnings to errors and fail builds on warnings
    --no-trusted-code=PKG  forbid trusted code inside vendored package PKG (or `*` / `project`, repeatable)
    --forbid-capabilities=PKG=CAPS  forbid OS/FFI capabilities (fs,net,process,env,dylib,vm,signal,numa,platform,ffi,all) in PKG
    --diagnostics-json[=F] emit diagnostics as JSONL (to stderr, or to file F)
    --std                  audit: include std and ffi trusted sites; doc: include standard library modules
    --json                 audit: emit structured JSON output
    --check                fmt: report unformatted files, write nothing; doc: verify docs and links without writing; update: check for a newer release without installing
    -s, --simplify         fmt: first remove the turbofish lists and `let` annotations a body does
                           not need (checked: every expression keeps its type)
    --fix                  lint: apply machine-applicable fixes and re-lint
    --const                lint: also flag functions that could be 'const fn'
    --proofs               lint: also prove the contracts and flag the costly asserts whose rewrite
                           as a lemma proves the file in fewer steps (each rewrite proved);
                           with --fix, remove the proof steps no proof needs
    --docs                 lint: enforce module headers, `///` placement on pub/private items, and intra-doc links
    --name=TITLE           doc: site title for generated HTML, Markdown, and llms.txt
    --include=PATH         doc: include an extra .spc/.md file or directory, e.g. --include=std (repeatable)
    --wasm=PATH            doc: bundle super-c.wasm and std/ into play/ for the in-browser playground
    --open                 doc: open generated index.html in the default browser
    --private              doc: include non-public items and private fields
    --markdown             doc: also emit plain Markdown pages alongside HTML
    --llms-txt             doc: emit llms.txt API index (enabled by default; disable with --no-llms-txt)
    --no-llms-txt          doc: omit llms.txt API index
    --test                 doc: compile and run fenced Super-C doc-test blocks
    --inventory            doc: emit a JSONL inventory of all comments
    --excuses              doc: emit JSONL comment inventory filtered to excuse markers
    --strip                doc: strip comments from source files (prints to stdout unless --write)
    --write                doc: with --strip, overwrite files in place
    --keep-triple          doc: with --strip, preserve `///` doc comments
    --keep-header          doc: with --strip, preserve leading module header comments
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
