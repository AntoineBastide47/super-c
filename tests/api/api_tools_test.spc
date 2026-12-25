// Compiled-in tools: a project lists analyzer and hook modules in build.toml (`[tools]`); `super-c lint` and
// `super-c build` build them with the vendored compiler into a tool compiler, which lints the project and runs
// the analyzers, or builds it and runs the hooks.
import tests::cli_harness as cli;
import std::platform::fs;
import std::platform::process;

const LINTS: str = M"(import vendor::superc::src::api::analysis as an;
import vendor::superc::src::api::errors as er;
import vendor::superc::src::api::syntax as syn;

// Flags every comment that holds "TODO".
struct NoTodo {}

extend NoTodo as an::Analyzer {
    pub fn id(self: &Self) str {
        return "test.no-todo";
    }

    pub fn version(self: &Self) u32 {
        return 1;
    }

    pub fn run(self: &mut Self, pass: &mut an::Pass) Result<Unit, er::ApiError> {
        let mut hits = Vector::<syn::TextRange>::new();
        for k in pass.tree().tokens() {
            if k.kind() == syn::TokenKind::Comment && k.text().find("TODO") >= 0 {
                hits.push(k.range());
            }
        }
        for i in 0..hits.len() {
            pass.report(hits[i].start, hits[i].end, 2, "todo", "a TODO is left");
        }
        return Ok(Unit {});
    }
}

pub fn analyzers() Vector<Box<dyn an::Analyzer>> {
    let mut v = Vector::<Box<dyn an::Analyzer>>::new();
    v.push(Box::new(NoTodo {}));
    return v;
}
)";

const HOOKS: str = M"(import vendor::superc::src::api::build as bld;
import vendor::superc::src::api::errors as er;

// Writes the project's module count and warns once per build.
struct Count {}

extend Count as bld::Hook {
    pub fn id(self: &Self) str {
        return "test.count";
    }

    pub fn version(self: &Self) u32 {
        return 1;
    }

    pub fn before_emission(self: &mut Self, b: &bld::BuildInfo, modules: Slice<bld::ModuleInfo>, out: &mut bld::HookOutput) Result<
        Unit,
        er::ApiError
    > {
        let mut n: u8 = 0;
        for i in 0..modules.len() {
            if modules[i].path.as_str() == "main" {
                n += 1;
            }
        }
        let mut bytes = Vector::<u8>::new();
        bytes.push(b'0' + n);
        out.artifact("count.txt", bytes);
        out.warning("counted");
        return Ok(Unit {});
    }
}

pub fn hooks() Vector<Box<dyn bld::Hook>> {
    let mut v = Vector::<Box<dyn bld::Hook>>::new();
    v.push(Box::new(Count {}));
    return v;
}
)";

const APP: str = M"(// TODO: say more
fn main() i32 {
    return 0;
}
)";

// Attach the repository's compiler under `<proj>/vendor/superc`: symlink `src` on POSIX, copy on Windows/Wasm.
fn vendor_superc(proj: &cli::Proj, repo: str) {
    assert(proj.copyfile("vendor/superc/build.toml", format("{}/build.toml", repo).as_str()), "the manifest copies");
    let src = format("{}/src", repo);
    let dst = format("{}/vendor/superc/src", proj.dir());
    if !cli::on_windows() && !cli::on_wasm() && fs::symlink(&src, &dst).is_ok() {
        return;
    }
    cli::copy_tree(&src, &dst);
}

@test(timeout = 900)
fn lint_runs_the_projects_analyzers() {
    if cli::on_wasm() {
        return; // the tool compiler runs as a process
    }
    let repo = process::current_dir().unwrap();
    defer {
        let _ = process::set_current_dir(&repo);
    }
    let proj = cli::proj_new();
    vendor_superc(&proj, &repo);
    proj.mkfile("tools/lints.spc", LINTS);
    proj.mkfile("src/main.spc", APP);
    proj.mkfile("tools/hooks.spc", HOOKS);
    proj.mkfile(
        "build.toml",
        "bin = \"app\"\nroot = \"src/main.spc\"\n\n[profile.debug]\ndebug = false\nprove = false\n\n[tools]\nanalyzers = [\"tools/lints.spc\"]\nhooks = [\"tools/hooks.spc\"]\n",
    );
    let r = cli::superc_in(proj.dir(), "lint");
    if r.exit != 1 {
        r.show();
    }
    assert_eq(r.exit, 1);
    assert(
        r.out_has("src/main.spc:1:1: warning: a TODO is left [test.no-todo/todo]"),
        "the analyzer's finding is printed",
    );
    proj.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let clean = cli::superc_in(proj.dir(), "lint src/main.spc");
    if clean.exit != 0 {
        clean.show();
    }
    assert_eq(clean.exit, 0);
    let b = cli::superc_in(proj.dir(), "build");
    if !b.ok() {
        b.show();
    }
    assert(b.ok() && b.out_has("warning: hook 'test.count': counted"), "the build runs the project's hook");
    let count = cli::read_text(format("{}/build/debug/hooks/test.count/count.txt", proj.dir()).as_str());
    assert_eq(count.as_str(), "1");
    let mut app_cmd = format("\"{}/build/debug/app{}\"", proj.dir(), unsafe str::from_cstr(cli::binext()));
    let mut app_out = format("{}/.app_out", proj.dir());
    let ran = cli::exec_env(app_cmd.cstr(), app_out.cstr(), "");
    assert_eq(ran.exit, 0);
}

const MOCK_ANALYSIS: str = M"(pub interface Analyzer {
    fn name(self: &Self) str;
}

pub fn lint_tools(_std_dir: str, _dir: str, list: Vector<Box<dyn Analyzer>>) i32 {
    let mut out = String::from_str("analyzers:");
    for i in 0..list.len() {
        if i != 0 {
            out.push_byte(b',');
        }
        out.push_str(list[i].name());
    }
    out.push_byte(b';');
    println("{}", out.as_str());
    return 0;
}
)";

const MOCK_BUILD: str = M"(pub interface Hook {
    fn name(self: &Self) str;
}

pub struct Installed {}

pub struct MockErr {
    pub message: String,
}

pub fn install(hooks: Vector<Box<dyn Hook>>) Result<Installed, MockErr> {
    let mut out = String::from_str("hooks:");
    for i in 0..hooks.len() {
        if hooks[i].name() == "bad" {
            return Err(MockErr { message: String::from_str("duplicate hook id") });
        }
        if i != 0 {
            out.push_byte(b',');
        }
        out.push_str(hooks[i].name());
    }
    out.push_byte(b';');
    println("{}", out.as_str());
    return Ok(Installed {});
}
)";

const MOCK_CLI: str = M"(pub type LintTools = fn(str) i32;

pub fn run(args: Vector<str>, tools: Option<LintTools>) i32 {
    let cmd = if args.len() > 1 {
        args[1]
    } else {
        ""
    };
    println("cli:{};", cmd);
    if cmd == "lint" {
        if let Some(f) = tools {
            return f("std");
        }
    }
    return 0;
}
)";

fn mock_analyzer(ty: str, tag: str) String {
    return format(
        "import vendor::mock::src::api::analysis as an;\n\nstruct {} {{}}\n\nextend {} as an::Analyzer {{\n    pub fn name(self: &Self) str {{\n        return \"{}\";\n    }}\n}}\n\npub fn analyzers() Vector<Box<dyn an::Analyzer>> {{\n    let mut v = Vector::<Box<dyn an::Analyzer>>::new();\n    v.push(Box::new({} {{}}));\n    return v;\n}}\n",
        ty,
        ty,
        tag,
        ty,
    );
}

fn mock_hook(ty: str, tag: str) String {
    return format(
        "import vendor::mock::src::api::build as bld;\n\nstruct {} {{}}\n\nextend {} as bld::Hook {{\n    pub fn name(self: &Self) str {{\n        return \"{}\";\n    }}\n}}\n\npub fn hooks() Vector<Box<dyn bld::Hook>> {{\n    let mut v = Vector::<Box<dyn bld::Hook>>::new();\n    v.push(Box::new({} {{}}));\n    return v;\n}}\n",
        ty,
        ty,
        tag,
        ty,
    );
}

// Fast `[tools]` checks using a tiny mock compiler: error paths (missing/non-.spc module, unknown key,
// hook install failure, broken analyzer) and custom compiler path with multiple analyzers and hooks.
@test(timeout = 300)
fn tools_manifest_paths_and_errors() {
    if cli::on_wasm() {
        return; // the tool compiler runs as a process
    }
    let repo = process::current_dir().unwrap();
    defer {
        let _ = process::set_current_dir(&repo);
    }
    let proj = cli::proj_new();
    proj.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");

    // Missing analyzer file, non-.spc file, missing hook file, and unknown [tools] key.
    proj.mkfile(
        "build.toml",
        "bin = \"app\"\nroot = \"src/main.spc\"\n\n[tools]\nanalyzers = [\"tools/missing.spc\"]\n",
    );
    let r_miss = cli::superc_in(proj.dir(), "lint");
    assert_eq(r_miss.exit, 1);
    assert(r_miss.out_has("tools/missing.spc' is no .spc file"), "missing analyzer rejects");

    proj.mkfile("tools/lints.txt", "not super-c");
    proj.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n\n[tools]\nanalyzers = [\"tools/lints.txt\"]\n");
    let r_ext = cli::superc_in(proj.dir(), "lint");
    assert_eq(r_ext.exit, 1);
    assert(r_ext.out_has("tools/lints.txt' is no .spc file"), "non-.spc analyzer rejects");

    proj.mkfile(
        "build.toml",
        "bin = \"app\"\nroot = \"src/main.spc\"\n\n[tools]\nhooks = [\"tools/missing_hook.spc\"]\n",
    );
    let r_mh = cli::superc_in(proj.dir(), "build");
    assert_eq(r_mh.exit, 1);
    assert(r_mh.out_has("tools/missing_hook.spc' is no .spc file"), "missing hook rejects");

    proj.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n\n[tools]\nbogus = [\"tools/a1.spc\"]\n");
    let r_key = cli::superc_in(proj.dir(), "lint");
    assert(r_key.exit != 0 && r_key.out_has("unknown [tools] key 'bogus'"), "unknown [tools] key rejects");

    // Custom [tools] compiler with multiple analyzers and hooks across lint, build, and run.
    proj.mkfile("vendor/mock/build.toml", "bin = \"mock\"\nroot = \"src/api/cli.spc\"\n");
    proj.mkfile("vendor/mock/src/api/analysis.spc", MOCK_ANALYSIS);
    proj.mkfile("vendor/mock/src/api/build.spc", MOCK_BUILD);
    proj.mkfile("vendor/mock/src/api/cli.spc", MOCK_CLI);
    proj.mkfile("tools/a1.spc", mock_analyzer("A1", "a1").as_str());
    proj.mkfile("tools/a2.spc", mock_analyzer("A2", "a2").as_str());
    proj.mkfile("tools/h1.spc", mock_hook("H1", "h1").as_str());
    proj.mkfile("tools/h2.spc", mock_hook("H2", "h2").as_str());
    proj.mkfile("tools/hbad.spc", mock_hook("HBad", "bad").as_str());
    proj.mkfile(
        "build.toml",
        "bin = \"app\"\nroot = \"src/main.spc\"\n\n[tools]\ncompiler = \"vendor/mock\"\nanalyzers = [\"tools/a1.spc\", \"tools/a2.spc\"]\nhooks = [\"tools/h1.spc\", \"tools/h2.spc\"]\n",
    );
    let rl = cli::superc_in(proj.dir(), "lint");
    if !rl.ok() {
        rl.show();
    }
    assert(
        rl.ok() && rl.out_has("hooks:h1,h2;") && rl.out_has("cli:lint;") && rl.out_has("analyzers:a1,a2;"),
        "lint runs multiple analyzers and installs multiple hooks in order",
    );
    let mut tr = String::from_str(proj.dir());
    tr.push_str("/build/tools_root.spc");
    let tr_mt = fs::stat(&tr).unwrap().modified_ns;
    let rb = cli::superc_in(proj.dir(), "build");
    assert(rb.ok() && rb.out_has("hooks:h1,h2;") && rb.out_has("cli:build;"), "build forwards to the tool compiler");
    assert(fs::stat(&tr).unwrap().modified_ns == tr_mt, "unchanged tools_root.spc keeps its mtime across runs");
    let rr = cli::superc_in(proj.dir(), "run");
    assert(rr.ok() && rr.out_has("hooks:h1,h2;") && rr.out_has("cli:run;"), "run forwards to the tool compiler");

    // Hook install failure surfaces its error message and exits nonzero.
    proj.mkfile(
        "build.toml",
        "bin = \"app\"\nroot = \"src/main.spc\"\n\n[tools]\ncompiler = \"vendor/mock\"\nhooks = [\"tools/hbad.spc\"]\n",
    );
    let rbad = cli::superc_in(proj.dir(), "build");
    assert_eq(rbad.exit, 1);
    assert(rbad.out_has("error: duplicate hook id"), "hook install failure reports its error");

    // Analyzer compile error fails the tool build with a diagnostic naming the analyzer file.
    proj.mkfile("tools/a1.spc", "pub fn analyzers() i32 {\n    let b: bool = 3;\n    return 0;\n}\n");
    proj.mkfile(
        "build.toml",
        "bin = \"app\"\nroot = \"src/main.spc\"\n\n[tools]\ncompiler = \"vendor/mock\"\nanalyzers = [\"tools/a1.spc\"]\n",
    );
    let rerr = cli::superc_in(proj.dir(), "lint");
    assert(rerr.exit != 0 && rerr.out_has("a1.spc"), "broken analyzer reports a compile error");
}
