// The SDK's documented examples (`docs/compiler-api/examples`) check unmodified against a vendored copy of
// this compiler, build into one vendored binary, and run.
import api::session as ses;
import tests::cli_harness as cli;
import std::platform::fs;
import std::platform::process;

const SAMPLE: str = M"(fn twice(x: i32) i32 {
    return x + x;
}

fn main() i32 {
    let b: bool = 3;
    return twice(2) - 4;
}
)";

const DISPATCHER: str = M"(import ex_diagnostics;
import ex_rename;
import ex_lir;
import ex_build_hook;

fn main(args: Vector<str>) i32 {
    if args.len() < 2 {
        return 2;
    }
    let mut sub = Vector::<str>::new();
    for i in 1..args.len() {
        sub.push(args[i]);
    }
    if args[1] == "diagnostics" {
        return ex_diagnostics::run(sub);
    }
    if args[1] == "rename" {
        return ex_rename::run(sub);
    }
    if args[1] == "lir" {
        return ex_lir::run();
    }
    if args[1] == "build-hook" {
        return ex_build_hook::run(sub);
    }
    return 2;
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

// Run `exe` with `args` from working directory `dir`.
fn run_in(exe: str, dir: str, args: str) cli::CliResult {
    let mut cmd = if args.len() == 0 {
        format("\"{}\"", exe)
    } else {
        format("\"{}\" {}", exe, args)
    };
    let mut op = format("{}/.runout", dir);
    assert(process::set_current_dir(dir).is_ok(), "working directory enters");
    return cli::exec_env(cmd.cstr(), op.cstr(), "");
}

fn check_sdk_example_unmodified(name: str) {
    let repo = process::current_dir().unwrap();
    let std_dir = format("{}/std", repo.as_str());
    let proj = cli::proj_new();
    vendor_superc(&proj, &repo);
    let dir = format("{}/docs/compiler-api/examples/{}", repo.as_str(), name);
    assert(proj.copyfile("build.toml", format("{}/build.toml", dir.as_str()).as_str()), "the example's manifest");
    assert(proj.copyfile("main.spc", format("{}/main.spc", dir.as_str()).as_str()), "the example's source");
    let mut s = ses::Session::open_project(proj.dir(), ses::Config::host(&std_dir)).unwrap();
    assert(s.check().is_ok(), name);
    let mut errors: usize = 0;
    for d in s.diagnostics().unwrap() {
        if d.severity() == ses::SEV_ERROR {
            eprintln("{}: {}:{}: {}", name, d.file(), d.start(), d.message());
            errors += 1;
        }
    }
    assert_eq(errors, 0usize);
}

@test(timeout = 300)
fn the_sdk_example_diagnostics_checks_unmodified() {
    check_sdk_example_unmodified("diagnostics");
}

@test(timeout = 300)
fn the_sdk_example_rename_checks_unmodified() {
    check_sdk_example_unmodified("rename");
}

@test(timeout = 300)
fn the_sdk_example_lir_checks_unmodified() {
    check_sdk_example_unmodified("lir");
}

@test(timeout = 300)
fn the_sdk_example_build_hook_checks_unmodified() {
    check_sdk_example_unmodified("build-hook");
}

@test(timeout = 900)
fn the_sdk_examples_build_and_run() {
    let repo = process::current_dir().unwrap();
    defer {
        let _ = process::set_current_dir(&repo);
    }
    let std_dir = format("{}/std", repo.as_str());
    let proj = cli::proj_new();
    vendor_superc(&proj, &repo);
    let examples: [(str, str); 4] = [
        ("diagnostics", "ex_diagnostics.spc"),
        ("rename", "ex_rename.spc"),
        ("lir", "ex_lir.spc"),
        ("build-hook", "ex_build_hook.spc"),
    ];
    for (name, target) in examples {
        let src_path = format("{}/docs/compiler-api/examples/{}/main.spc", repo.as_str(), name);
        let src = cli::read_text(&src_path);
        assert(src.as_str().find("fn main(") >= 0, name);
        let wrapped = src.replace("fn main(", "pub fn run(");
        proj.mkfile(target, &wrapped);
    }
    proj.mkfile("main.spc", DISPATCHER);
    proj.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n\n[profile.debug]\ndebug = false\n");
    let built = cli::superc_in(proj.dir(), "build -fno-prove");
    if !built.ok() {
        built.show();
    }
    assert(built.ok(), "the combined SDK examples build");
    let exe = format("{}/build/debug/app{}", proj.dir(), unsafe str::from_cstr(cli::binext()));

    // 1. diagnostics: error on bad sample, clean on valid sample.
    proj.mkfile("diag_sample/build.toml", "bin = \"sample\"\nroot = \"main.spc\"\n");
    proj.mkfile("diag_sample/main.spc", SAMPLE);
    let rd = run_in(&exe, proj.dir(), format("diagnostics diag_sample \"{}\"", std_dir.as_str()).as_str());
    assert_eq(rd.exit, 1);
    assert(
        rd.out_has("main.spc:") && rd.out_has(": error [mismatched_types_expected_found]:"),
        "a located error with its code",
    );
    proj.mkfile("diag_clean/build.toml", "bin = \"clean\"\nroot = \"main.spc\"\n");
    proj.mkfile("diag_clean/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let rc = run_in(&exe, proj.dir(), format("diagnostics diag_clean \"{}\"", std_dir.as_str()).as_str());
    assert_eq(rc.exit, 0);
    assert(!rc.out_has(": error ["), "no errors on a clean project");

    // 2. rename: declaration and call-site edits with exact byte ranges, and invalid name rejection.
    proj.mkfile("sample.spc", SAMPLE);
    let rr = run_in(&exe, proj.dir(), format("rename sample.spc 3 double \"{}\"", std_dir.as_str()).as_str());
    assert_eq(rr.exit, 0);
    let decl = SAMPLE.find("twice(x") as usize;
    let call = SAMPLE.find("twice(2)") as usize;
    let want_decl = format("sample.spc:{}-{}: double", decl, decl + 5);
    let want_call = format("sample.spc:{}-{}: double", call, call + 5);
    assert(rr.out_has(&want_decl) && rr.out_has(&want_call), "the declaration and its call");
    let mut edit_lines: usize = 0;
    for line in rr.text().lines() {
        if line.trim().len() != 0 {
            edit_lines += 1;
        }
    }
    assert_eq(edit_lines, 2usize);
    let rbad = run_in(&exe, proj.dir(), format("rename sample.spc 3 123bad \"{}\"", std_dir.as_str()).as_str());
    assert_eq(rbad.exit, 1);
    assert(rbad.out_has("error:"), "an invalid rename name reports an error");

    // 3. lir: evaluation result and non-empty object size.
    let rl = run_in(&exe, proj.dir(), "lir");
    assert_eq(rl.exit, 0);
    assert(rl.out_has("add3(4, 5) = 12"), "the evaluation result");
    let ltxt = rl.text();
    let oat = ltxt.find("object: ");
    assert(oat >= 0, "the object size line");
    let orest = ltxt.slice(oat as usize + 8, ltxt.len());
    let oend = orest.find(" bytes");
    assert(oend > 0, "the object size unit");
    let obytes = orest.slice(0, oend as usize).parse_usize().unwrap_or(0);
    assert(obytes > 0, "the object is non-empty");

    // 4. build-hook: plan, build, hook artifact, and built binary execution.
    proj.mkfile("hook_sample/build.toml", "bin = \"sample\"\nroot = \"main.spc\"\n");
    proj.mkfile("hook_sample/main.spc", "import util;\n\nfn main() i32 {\n    return util::zero();\n}\n");
    proj.mkfile("hook_sample/util.spc", "pub fn zero() i32 {\n    return 0;\n}\n");
    let sample = format("{}/hook_sample", proj.dir());
    let rh = run_in(&exe, &sample, format("build-hook \"{}\"", std_dir.as_str()).as_str());
    if rh.exit != 0 {
        rh.show();
    }
    assert_eq(rh.exit, 0);
    assert(rh.out_has("plans build/debug/sample") && rh.out_has("linked true"), "the plan and the build");
    let list = cli::read_text(format("{}/build/debug/hooks/example.modules/modules.txt", sample.as_str()).as_str());
    assert(list.as_str().contains("main\n") && list.as_str().contains("util\n"), list.as_str());
    let sample_bin = format("{}/build/debug/sample{}", sample.as_str(), unsafe str::from_cstr(cli::binext()));
    assert(fs::stat(&sample_bin).is_ok(), "the binary");
    let mut scmd = format("\"{}\"", sample_bin.as_str());
    let mut sout = format("{}/.sample_out", sample.as_str());
    let sran = cli::exec_env(scmd.cstr(), sout.cstr(), "");
    assert_eq(sran.exit, 0);
}
