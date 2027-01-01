// The project-lifecycle subcommands: `new` and `init` scaffold, `run` builds and executes the primary
// binary, `command` runs a build.toml [command.NAME], and `clean` drops the build outputs. Driven from
// inside scratch directories.
import tests::cli_harness as cli;
import stdio;
import build_system::build as bsys;
import build_system::update as bupd;
import driver::util as du;
import lexer::lexer as lex;
import module::loader as loader;
import std::platform::env as penv;
import std::platform::fs;
import target::table as tgt;

@test
fn new_scaffolds_and_runs() {
    let p = cli::proj_new();
    let root = p.dir();
    // `new myapp` creates myapp/ with build.toml + src/main.spc.
    let n = cli::superc_in(root, "new myapp");
    assert(n.ok(), "new succeeds");
    let mut app = String::from_str(root);
    app.push_str("/myapp");
    let r = cli::superc_in(&app, "run");
    assert(r.ok(), "the scaffolded project runs");
    assert(r.out_has("Hello from myapp!"), "the scaffold's main runs");
}

@test
fn new_rejects_an_existing_directory() {
    let p = cli::proj_new();
    let root = p.dir();
    assert(cli::superc_in(root, "new dup").ok(), "first new succeeds");
    let r = cli::superc_in(root, "new dup");
    assert_eq(r.exit, 1);
    assert(r.out_has("already exists"), "the collision is reported");
}

@test
fn init_scaffolds_in_place() {
    let p = cli::proj_new();
    // A directory of a fixed name: the project takes it, and with it its cache root.
    p.mkfile("initapp/.keep", "");
    let root = format("{}/initapp", p.dir());
    let r = cli::superc_in(&root, "init");
    assert(r.ok(), "init scaffolds the current directory");
    let run = cli::superc_in(&root, "run");
    assert(run.ok(), "the initialized project runs");
    assert(run.out_has("Hello from initapp!"), "greeting printed");
}

@test
fn run_reports_the_program_exit_code() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 7;\n}\n");
    let root = p.dir();
    let r = cli::superc_in(root, "run");
    assert_eq(r.exit, 7);
}

@test
fn command_runs_a_manifest_command() {
    // A manifest command is a shell line: POSIX runs it through `/bin/sh -c` (so `echo` works),
    // while Windows spawns it with CreateProcess directly (no shell builtins) and the wasm guest has
    // no subprocesses at all. The portable coverage of manifest_run is the POSIX lane.
    if cli::on_wasm() || cli::on_windows() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "build.toml",
        "bin = \"app\"\nroot = \"src/main.spc\"\n[command.greet]\nrun = [\"echo manifest-command-ran\"]\n",
    );
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    let r = cli::superc_in(root, "command greet");
    assert(r.ok(), "the command runs");
    assert(r.out_has("manifest-command-ran"), "the command's shell line executed");
}

// `clean --full` removes the out-dir and the tree a bare build emits beside the sources; a directory the
// user named `build` that holds anything else stays, and a rebuild afterwards still works.
@test
fn clean_keeps_a_user_build_directory() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\nout-dir = \"out\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    p.mkfile("build/keep.txt", "mine\n");
    p.mkfile("src/build/debug/raw/__sc_manifest", "stale\n");
    p.mkfile("src/build/release/raw/main.o", "stale\n");
    p.mkfile("src/build/release/raw/__sc_manifest", "stale\n");
    let root = p.dir();
    let cache = format("{}/ocache", root);
    assert(cli::superc_env_in(root, "SC_CACHE_DIR", &cache, "build").ok(), "build first");
    assert(cli::superc_env_in(root, "SC_CACHE_DIR", &cache, "clean --full").ok(), "clean succeeds");
    let mut keep = String::from_str(root);
    keep.push_str("/build");
    assert_eq(cli::dir_count_suffix(&keep, "keep.txt"), 1);
    let mut out = String::from_str(root);
    out.push_str("/out");
    assert_eq(cli::dir_count_suffix(&out, ""), 0);
    let mut src = String::from_str(root);
    src.push_str("/src");
    assert_eq(cli::dir_count_suffix(&src, "build"), 0);
    assert(cli::superc_env_in(root, "SC_CACHE_DIR", &cache, "build").ok(), "rebuild after clean works");
    assert(cli::dir_count_suffix(&out, "") > 0, "the rebuild wrote its out-dir again");
}

// `new` names the project after the path's last component.
@test
fn new_names_the_project_after_the_last_path_component() {
    let p = cli::proj_new();
    let root = p.dir();
    assert(cli::superc_in(root, "new apps/demo").ok(), "new succeeds");
    let mut man = String::from_str(root);
    man.push_str("/apps/demo/build.toml");
    let text = cli::read_text(&man);
    assert(text.as_str().contains("bin = \"demo\""), "the binary is named after the last component");
}

// A vendor name is one directory under vendor/: `--force` deletes it, so `..` must never pass.
@test
fn vendor_rejects_a_path_as_name() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("dep/lib.spc", "pub fn one() i32 {\n    return 1;\n}\n");
    let root = p.dir();
    let r = cli::superc_in(root, "vendor dep .. --force");
    assert_eq(r.exit, 1);
    assert(r.out_has("is not a directory name"), "the name is refused");
    assert_eq(cli::dir_count_suffix(root, "build.toml"), 1);
}

// A `[command]` env value reaches the command verbatim, quotes included.
@test
fn command_env_keeps_quotes() {
    if cli::on_wasm() || cli::on_windows() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "build.toml",
        "bin = \"app\"\nroot = \"src/main.spc\"\n[command.show]\nenv = { V = \"it's\" }\nrun = [\"echo [$V]\"]\n",
    );
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    let r = cli::superc_in(root, "command show");
    assert(r.ok(), "the command runs");
    assert(r.out_has("[it's]"), "the value arrives unchanged");
}

// The emit stamp covers the directories import resolution listed: a new file that shadows an import
// makes the next build transpile again instead of reusing the old tree.
@test
fn emit_stamp_sees_a_new_shadowing_module() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "import lib;\n\nfn main() i32 {\n    return lib::v();\n}\n");
    p.mkfile("src/lib/lib.spc", "pub fn v() i32 {\n    return 3;\n}\n");
    let root = p.dir();
    assert_eq(cli::superc_env_in(root, "SC_STAMP_TEST", "1", "run").exit, 3);
    // `src/lib.spc` is probed before `src/lib/lib.spc`, so it now names the module.
    p.mkfile("src/lib.spc", "pub fn v() i32 {\n    return 5;\n}\n");
    assert_eq(cli::superc_env_in(root, "SC_STAMP_TEST", "1", "run").exit, 5);
}

// The emit stamp keys on the content of the compiler that emitted the tree: the same compiler skips the
// transpile, and a different one at the same path with the same mtime (a reinstall, an extracted archive)
// transpiles again. `phase load` prints only when the build transpiles.
@test
fn emit_stamp_keys_on_the_compiler_content() {
    if cli::on_wasm() || cli::on_windows() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 3;\n}\n");
    let root = p.dir();
    // tc/super-c: a copy of the compiler under test, with std/ and ffi/ beside it; tc/ref keeps its mtime.
    let here = fs::realpath(".");
    assert(here.is_ok(), "the working directory resolves");
    let hs = here.unwrap();
    let cwd = hs.as_str();
    p.mkfile("tc/.keep", "");
    let mut exe = String::new();
    exe.format_into("{}/tc/super-c", root);
    let mut cmds = Vector::<String>::new();
    cmds.push(format("cp {} {}", cli::superc_path(), exe.as_str()));
    cmds.push(format("cp -p {} {}/tc/ref", exe.as_str(), root));
    cmds.push(format("ln -s {}/std {}/tc/std", cwd, root));
    cmds.push(format("ln -s {}/ffi {}/tc/ffi", cwd, root));
    for i in 0..cmds.len() {
        assert_eq(cli::run_quiet(cmds.index_mut(i).cstr()), 0);
    }
    let first = cli::exe_env_in(&exe, root, "SC_CEMIT_STATS", "1", "run");
    assert_eq(first.exit, 3);
    assert(first.out_has("phase load"), "the first build transpiles");
    let same = cli::exe_env_in(&exe, root, "SC_CEMIT_STATS", "1", "run");
    assert_eq(same.exit, 3);
    assert(!same.out_has("phase load"), "the same compiler skips the transpile");
    // Another compiler at the same path and mtime, which behaves the same: another identity in the image
    // (the content hash its linker records, `driver::util::exe_id`), else an appended byte. A Mach-O
    // image's signature covers its identity: the copy is signed again. The new file is written beside the
    // copy and renamed over it: Linux refuses to open a file for writing while it counts a process as
    // executing it (ETXTBSY).
    let next = format("{}.next", exe.as_str());
    let mut cp = format("cp {} {}", exe.as_str(), next.as_str());
    assert_eq(cli::run_quiet(cp.cstr()), 0);
    let mut bytes = loader::read_file(&exe).unwrap();
    let mut at: usize = 0;
    let mut n: usize = 0;
    if du::image_id_span(unsafe Slice::<u8> { ptr: bytes.as_str().ptr(), len: bytes.len() }, &mut at, &mut n) {
        bytes.set_byte(at, bytes.as_str().byte_at(at) ^ 1);
    } else {
        bytes.push_str("x");
    }
    let f = stdio::fopen(&next, "wb");
    assert(f != null, "the new copy opens for writing");
    assert_eq(unsafe stdio::fwrite(bytes.as_str().ptr(), 1, bytes.len(), f), bytes.len());
    unsafe stdio::fclose(f);
    if PLATFORM == Platform::MacOS && n != 0 {
        let mut sign = format("codesign -f -s - {}", next.as_str());
        assert_eq(cli::run_quiet(sign.cstr()), 0);
    }
    let mut mv = format("mv {} {} && touch -r {}/tc/ref {}", next.as_str(), exe.as_str(), root, exe.as_str());
    assert_eq(cli::run_quiet(mv.cstr()), 0);
    let other = cli::exe_env_in(&exe, root, "SC_CEMIT_STATS", "1", "run");
    assert_eq(other.exit, 3);
    assert(other.out_has("phase load"), "a different compiler transpiles again");
    let again = cli::exe_env_in(&exe, root, "SC_CEMIT_STATS", "1", "run");
    assert_eq(again.exit, 3);
    assert(!again.out_has("phase load"), "the new compiler's own tree is reused");
}

// The emit stamp records the optimization level and the code-generation flags: a build at another level
// or with another flag transpiles again, and the same build skips the transpile. `phase load` prints only
// when the build transpiles.
@test
fn emit_stamp_keys_on_the_level_and_the_flags() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 3;\n}\n");
    let root = p.dir();
    let builds: []str = [
        "build --emit-c -O2",
        "build --emit-c -O2",
        "build --emit-c -O1",
        "build --emit-c -O1 -fno-inline",
        "build --emit-c -O1",
        "build --emit-c -O1",
    ];
    let loads: []bool = [true, false, true, true, true, false];
    for i in 0..builds.len() {
        let r = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", builds[i]);
        assert(r.ok(), builds[i]);
        assert(r.out_has("phase load") == loads[i], builds[i]);
    }
}

// `--transpiler` runs the transpile step through another command (here the compiler under test itself)
// and the engine links its objects: the program runs, the tree equals the one the engine's own
// frontend writes, and the emit stamp keys on the transpiler, so an unchanged build skips the transpile
// and a switch between transpilers transpiles again. A failing transpiler fails the build with its
// diagnostics. `phase load` prints only when the build transpiles.
@test
fn external_transpiler_builds_and_keys_the_emit_stamp() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "import lib;\n\nfn main() i32 {\n    return lib::v();\n}\n");
    p.mkfile("src/lib.spc", "@noinline\npub fn v() i32 {\n    return 3;\n}\n");
    let root = p.dir();
    let ext = format("build --out-dir=ext \"--transpiler={}\" -o app", cli::superc_path());
    let first = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", &ext);
    assert(first.ok(), "the build through the transpiler succeeds");
    assert(first.out_has("phase load"), "the first build transpiles");
    let app = format("{}/app{}", root, unsafe str::from_cstr(cli::binext()));
    assert_eq(cli::exe_env_in(&app, root, "SC_NONE", "", "").exit, 3);
    let same = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", &ext);
    assert(same.ok() && !same.out_has("phase load"), "the same transpiler skips the transpile");
    // The engine's own frontend emits the same tree, and it is another emitter for the stamp.
    assert(cli::superc_in(root, "build --out-dir=int -o app").ok(), "the frontend build");
    let own = cli::read_text(format("{}/int/debug/raw/lib.o", root).as_str());
    assert(own.len() != 0, "the frontend wrote the tree");
    assert(own.as_str() == cli::read_text(format("{}/ext/debug/raw/lib.o", root).as_str()).as_str(), "same tree");
    let back = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build --out-dir=ext -o app");
    assert(back.ok() && back.out_has("phase load"), "the frontend does not reuse the transpiler's tree");
    let again = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", &ext);
    assert(again.ok() && again.out_has("phase load"), "the transpiler does not reuse the frontend's tree");
    // A transpiler error fails the build and shows the transpiler's diagnostics.
    p.mkfile("src/lib.spc", "pub fn v() i32 {\n    return missing;\n}\n");
    let bad = cli::superc_in(root, &ext);
    assert(bad.exit != 0, "a failing transpiler fails the build");
    assert(bad.out_has("cannot find value 'missing'"), "the transpiler's diagnostic reaches the output");
    assert(bad.out_has("build: transpiler failed"), "the engine names the failed step");
}

// The emit stamp records the text the build read: an edit made while the build runs makes the next
// build transpile again instead of reusing the tree of the old text. The edit lands while the build is
// stopped right after its load: the per-TU cache image it opens then is a FIFO, whose writer's open
// returns once the build has opened it. An empty module keeps the stamp's fast path.
@test
fn emit_stamp_records_the_text_the_build_read() {
    if cli::on_wasm() || cli::on_windows() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "import lib;\nimport empty;\n\nfn main() i32 {\n    return lib::v();\n}\n");
    p.mkfile("src/empty.spc", "");
    p.mkfile("src/lib.spc", "pub fn v() i32 {\n    return 3;\n}\n");
    p.mkfile("lib.next", "pub fn v() i32 {\n    return 5;\n}\n");
    let root = p.dir();
    // The FIFO is the per-TU cache image: the cache must be on; restore on exit for `--test-no-fork`.
    let _no_tu_guard = cli::set_env("SC_NO_TU_CACHE", "");
    assert(unsafe penv::unset("SC_NO_TU_CACHE").is_ok(), "SC_NO_TU_CACHE is unset");
    assert_eq(cli::superc_env_in(root, "SC_STAMP_TEST", "1", "build -o app").exit, 0);
    p.mkfile("src/lib.spc", "pub fn v() i32 {\n    return 4;\n}\n");
    let mut cmd = format(
        "cd \"{}\" && rm build/debug/raw/.tu_cache && mkfifo build/debug/raw/.tu_cache && {{ \"{}\" build -o app >/dev/null 2>&1 & pid=$!; exec 3> build/debug/raw/.tu_cache; kill -STOP $pid; cat lib.next > src/lib.spc; rm build/debug/raw/.tu_cache; exec 3>&-; kill -CONT $pid; wait $pid; }}",
        root,
        cli::superc_path(),
    );
    assert_eq(cli::run_with(cmd.cstr(), null, null, null, ""), 0);
    let next = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "run");
    assert_eq(next.exit, 5);
    assert(next.out_has("phase load"), "the edit made during the build transpiles again");
    let same = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "run");
    assert_eq(same.exit, 5);
    assert(!same.out_has("phase load"), "an unchanged project skips the transpile");
}

// A manifest's own profile is a name PROFILE may be compared with, and its objects land in that
// profile's directory.
@test
fn manifest_profile_is_a_build_constant() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "build.toml",
        "bin = \"app\"\nroot = \"src/main.spc\"\nout-dir = \"out\"\n\n[profile.fast]\nopt-level = 1\n",
    );
    p.mkfile(
        "src/main.spc",
        "fn main() i32 {\n    if PROFILE == \"fast\" {\n        return 0;\n    }\n    return 1;\n}\n",
    );
    let root = p.dir();
    let r = cli::superc_in(root, "run --profile=fast");
    assert(r.ok(), "the fast profile takes the fast branch");
    let mut raw = String::from_str(root);
    raw.push_str("/out/fast/raw");
    assert_eq(cli::dir_count_suffix(&raw, "main.o"), 1);
    assert_eq(cli::superc_in(root, "run").exit, 1);
}

fn update_test_pack(pkg_dir: str, stem: str, archive: str) bool {
    let mut args = Vector::<String>::new();
    if archive.ends_with(".zip") {
        let sys_tar = "C:/Windows/System32/tar.exe";
        if fs::stat(sys_tar).is_ok() {
            du::push_arg(&mut args, sys_tar);
            du::push_arg(&mut args, "-C");
            du::push_arg(&mut args, pkg_dir);
            du::push_arg(&mut args, "-acf");
            du::push_arg(&mut args, archive);
            du::push_arg(&mut args, stem);
            return du::exec_at(sys_tar, &args, "") == 0;
        }
        let src = loader::join2(pkg_dir, stem);
        let cmd = format("Compress-Archive -Force -LiteralPath '{}' -DestinationPath '{}'", src.as_str(), archive);
        du::push_arg(&mut args, "powershell");
        du::push_arg(&mut args, "-NoProfile");
        du::push_arg(&mut args, "-NonInteractive");
        du::push_arg(&mut args, "-Command");
        args.push(cmd);
        return du::exec_args(&args, "") == 0;
    }
    du::push_arg(&mut args, "tar");
    du::push_arg(&mut args, "-C");
    du::push_arg(&mut args, pkg_dir);
    du::push_arg(&mut args, "-czf");
    du::push_arg(&mut args, archive);
    du::push_arg(&mut args, stem);
    return du::exec_args(&args, "") == 0;
}

fn file_url_of(dir: str) String {
    if dir.starts_with("/") {
        return format("file://{}", dir);
    }
    return format("file:///{}", dir);
}

fn run_exe_plain(exe: str, root: str, args: str) cli::CliResult {
    let mut cmd = if args.len() != 0 {
        format("\"{}\" {}", exe, args)
    } else {
        format("\"{}\"", exe)
    };
    let mut op = format("{}/.updout", root);
    return cli::exec_env(cmd.cstr(), op.cstr(), "");
}

@test
fn update_replaces_binary_and_respects_checkout_layout() {
    if cli::on_wasm() {
        return;
    }
    let os = tgt::host_os();
    let trow = tgt::target_of(os, tgt::host_isa());
    if trow.is_none() {
        return;
    }
    let asset = trow.unwrap().release_asset;
    if asset.len() == 0 {
        return;
    }
    let stem = if asset.ends_with(".tar.gz") {
        asset.slice(0, asset.len() - 7)
    } else {
        asset.slice(0, asset.len() - 4)
    };
    let bin_name = bsys::exe_name("super-c", os);
    let p = cli::proj_new();
    let root = p.dir();

    // Build a tiny real executable to serve as the "new" release binary.
    p.mkfile("next.spc", "fn main() i32 {\n    println(\"updated-ok\");\n    return 0;\n}\n");
    let next_bin = loader::join2(root, &bin_name);
    let bargs = format("build next.spc -o \"{}\"", next_bin.as_str());
    assert(cli::superc_in(root, &bargs).ok(), "build replacement binary");

    // Package mirror/<asset> with the new binary + std/ + ffi/.
    let pkg_dir = loader::join2(root, "pkg");
    let pkg_root = loader::join2(&pkg_dir, stem);
    du::mkdir_p(&pkg_root);
    let pkg_bin = loader::join2(&pkg_root, &bin_name);
    assert(du::copy_file(&next_bin, &pkg_bin), "stage replacement binary");
    let _ = fs::set_permissions(&pkg_bin, 0o755);
    p.mkfile(format("pkg/{}/std/fresh.txt", stem).as_str(), "fresh-std\n");
    p.mkfile(format("pkg/{}/ffi/fresh.txt", stem).as_str(), "fresh-ffi\n");
    p.mkfile(format("pkg/{}/prove/fresh.txt", stem).as_str(), "fresh-prove\n");
    p.mkfile(format("pkg/{}/prelude/fresh.txt", stem).as_str(), "fresh-prelude\n");
    let mirror = loader::join2(root, "mirror");
    du::mkdir_p(&mirror);
    let archive = loader::join2(&mirror, asset);
    assert(update_test_pack(&pkg_dir, stem, &archive), "pack release archive");
    let mirror_url = file_url_of(&mirror);

    // 1. Installed layout (`install.sh`: <prefix>/bin/super-c + <prefix>/{std,ffi,prove,prelude}).
    let inst_bin_dir = loader::join2(root, "inst/bin");
    du::mkdir_p(&inst_bin_dir);
    let inst_exe = loader::join2(&inst_bin_dir, &bin_name);
    assert(du::copy_file(cli::superc_path(), &inst_exe), "copy compiler into installed layout");
    let _ = fs::set_permissions(&inst_exe, 0o755);
    p.mkfile("inst/std/stale.txt", "stale\n");
    p.mkfile("inst/ffi/stale.txt", "stale\n");
    p.mkfile("inst/prove/stale.txt", "stale\n");
    p.mkfile("inst/prelude/stale.txt", "stale\n");

    assert_eq(bupd::update_from(&mirror_url, &inst_exe), 0);
    let run1 = run_exe_plain(&inst_exe, root, "");
    assert(run1.ok() && run1.out_has("updated-ok"), "replaced binary executes");
    assert_eq(cli::read_text(format("{}/inst/std/fresh.txt", root).as_str()).as_str(), "fresh-std\n");
    assert_eq(cli::read_text(format("{}/inst/ffi/fresh.txt", root).as_str()).as_str(), "fresh-ffi\n");
    assert_eq(cli::read_text(format("{}/inst/prove/fresh.txt", root).as_str()).as_str(), "fresh-prove\n");
    assert_eq(cli::read_text(format("{}/inst/prelude/fresh.txt", root).as_str()).as_str(), "fresh-prelude\n");
    assert(fs::stat(format("{}/inst/std/stale.txt", root).as_str()).is_err(), "stale std removed");
    assert(fs::stat(format("{}/inst/ffi/stale.txt", root).as_str()).is_err(), "stale ffi removed");
    assert(fs::stat(format("{}/inst/prove/stale.txt", root).as_str()).is_err(), "stale prove removed");
    assert(fs::stat(format("{}/inst/prelude/stale.txt", root).as_str()).is_err(), "stale prelude removed");

    // 2. Source checkout layout (.git present): binary replaced, tracked std/ untouched.
    let repo_dir = loader::join2(root, "repo");
    du::mkdir_p(&repo_dir);
    let repo_exe = loader::join2(&repo_dir, &bin_name);
    assert(du::copy_file(cli::superc_path(), &repo_exe), "copy compiler into repo layout");
    let _ = fs::set_permissions(&repo_exe, 0o755);
    p.mkfile("repo/.git/HEAD", "ref: refs/heads/main\n");
    p.mkfile("repo/std/mine.txt", "keep-me\n");

    assert_eq(bupd::update_from(&mirror_url, &repo_exe), 0);
    let run2 = run_exe_plain(&repo_exe, root, "");
    assert(run2.ok() && run2.out_has("updated-ok"), "checkout binary replaced");
    assert_eq(cli::read_text(format("{}/repo/std/mine.txt", root).as_str()).as_str(), "keep-me\n");

    // 3. Already up to date when the archive carries the same binary bytes.
    let same_pkg = loader::join2(root, "same_pkg");
    let same_root = loader::join2(&same_pkg, stem);
    du::mkdir_p(&same_root);
    let same_pkg_bin = loader::join2(&same_root, &bin_name);
    assert(du::copy_file(cli::superc_path(), &same_pkg_bin), "stage identical binary");
    let _ = fs::set_permissions(&same_pkg_bin, 0o755);
    let same_mirror = loader::join2(root, "same_mirror");
    du::mkdir_p(&same_mirror);
    let same_archive = loader::join2(&same_mirror, asset);
    assert(update_test_pack(&same_pkg, stem, &same_archive), "pack identical archive");
    let same_dir = loader::join2(root, "same");
    du::mkdir_p(&same_dir);
    let same_exe = loader::join2(&same_dir, &bin_name);
    assert(du::copy_file(cli::superc_path(), &same_exe), "copy compiler for up-to-date check");
    let _ = fs::set_permissions(&same_exe, 0o755);
    let same_url = file_url_of(&same_mirror);
    let before = fs::stat(&same_exe).unwrap();
    assert_eq(bupd::update_from(&same_url, &same_exe), 0);
    let after = fs::stat(&same_exe).unwrap();
    assert_eq(before.modified_ns, after.modified_ns);
    assert_eq(before.ino, after.ino);

    // 4. Failed download leaves existing binary intact; unexpected arguments are rejected.
    let miss_url = file_url_of(format("{}/missing", root).as_str());
    assert_eq(bupd::update_from(&miss_url, &same_exe), 1);
    assert(run_exe_plain(&same_exe, root, "--help").ok(), "binary intact after failed update");
    let r5 = cli::superc_in(root, "update --bogus");
    assert_eq(r5.exit, 1);
    assert(r5.out_has("unexpected argument"), "unexpected flag rejected");
}

@test
fn update_check_tag_parsing_and_ttl_cache() {
    // Semver parsing and comparison.
    let v = bupd::parse_tag("v0.17.58").unwrap();
    assert_eq(v.major, 0u64);
    assert_eq(v.minor, 17u64);
    assert_eq(v.patch, 58u64);
    assert(bupd::parse_tag("1.2.3").is_some(), "leading v is optional");
    assert(bupd::parse_tag("v0.17").is_none(), "two-part version rejected");
    assert(bupd::parse_tag("v0.17.58-rc1").is_none(), "suffix rejected");
    assert(bupd::parse_tag("").is_none(), "empty tag rejected");

    assert(bupd::is_newer_tag("v0.17.58", "v0.17.59"), "patch bump");
    assert(bupd::is_newer_tag("v0.17.58", "v0.18.0"), "minor bump");
    assert(bupd::is_newer_tag("v0.17.58", "v1.0.0"), "major bump");
    assert(!bupd::is_newer_tag("v0.17.58", "v0.17.58"), "equal tag is not newer");
    assert(!bupd::is_newer_tag("v0.17.59", "v0.17.58"), "older tag is not newer");
    assert(!bupd::is_newer_tag("", "v0.17.59"), "dev build has no tag comparison");

    // HTTP HEAD Location header extraction.
    let h1 = "HTTP/2 302 \r\nlocation: https://github.com/AntoineBastide47/super-c/releases/tag/v0.17.59\r\ncontent-length: 0\r\n\r\n";
    assert_eq(bupd::parse_location_tag(h1), "v0.17.59");
    let h2 = "HTTP/1.1 302 Found\nLocation: https://github.com/AntoineBastide47/super-c/releases/tag/v1.0.0?foo=1\n";
    assert_eq(bupd::parse_location_tag(h2), "v1.0.0");
    let h3 = "HTTP/2 404\r\nlocation: https://github.com/AntoineBastide47/super-c/releases\r\n";
    assert_eq(bupd::parse_location_tag(h3), "");

    // Cache file parsing.
    let (ts, tag) = bupd::parse_cache_entry("1700000000\tv0.17.59\n").unwrap();
    assert_eq(ts, 1700000000);
    assert_eq(tag, "v0.17.59");
    let (ts2, tag2) = bupd::parse_cache_entry("1700000000\t\r\n").unwrap();
    assert_eq(ts2, 1700000000);
    assert_eq(tag2, "");
    assert(bupd::parse_cache_entry("corrupt").is_none(), "missing tab rejected");

    // TTL cache behavior and dev/checkout suppression.
    let p = cli::proj_new();
    let root = p.dir();
    let cache = loader::join2(root, "cache/update-check");
    p.mkfile("inst/bin/super-c", "");
    let inst_exe = loader::join2(root, "inst/bin/super-c");
    p.mkfile("repo/.git/HEAD", "ref: refs/heads/main\n");
    p.mkfile("repo/super-c", "");
    let repo_exe = loader::join2(root, "repo/super-c");

    // 1. Local dev build (empty tag): completely silent, no cache touched.
    let (n_dev, r_dev) = bupd::check_notice("", &inst_exe, &cache, 100000);
    assert_eq(n_dev.len(), 0);
    assert(!r_dev, "dev build never refreshes");
    assert(fs::stat(&cache).is_err(), "dev build does not create cache file");

    // 2. Tagged release binary inside a compiler checkout: completely silent.
    let (n_repo, r_repo) = bupd::check_notice("v0.17.58", &repo_exe, &cache, 100000);
    assert_eq(n_repo.len(), 0);
    assert(!r_repo, "checkout binary never refreshes");
    assert(fs::stat(&cache).is_err(), "checkout binary does not create cache file");

    // 3. First run on an installed release binary: misses cache, stamps now, requests one refresh.
    let (n1, r1) = bupd::check_notice("v0.17.58", &inst_exe, &cache, 100000);
    assert_eq(n1.len(), 0);
    assert(r1, "cold cache requests background refresh");
    let (n1b, r1b) = bupd::check_notice("v0.17.58", &inst_exe, &cache, 100005);
    assert_eq(n1b.len(), 0);
    assert(!r1b, "stamped cache suppresses duplicate refresh within TTL");

    // 4. Fresh cache with a newer tag: prints notice with zero refresh.
    assert(du::write_file(&cache, "100000\tv0.17.59\n"), "seed fresh cache");
    let (n2, r2) = bupd::check_notice("v0.17.58", &inst_exe, &cache, 150000);
    assert(n2.as_str().find("v0.17.58 -> v0.17.59") >= 0, "notice names current and latest tags");
    assert(!r2, "fresh cache does not spawn refresh");

    // 5. Fresh cache with equal tag: quiet and no refresh.
    let (n3, r3) = bupd::check_notice("v0.17.59", &inst_exe, &cache, 150000);
    assert_eq(n3.len(), 0);
    assert(!r3, "up-to-date fresh cache does not refresh");

    // 6. Expired cache (>= 24h): shows cached notice, requests refresh once, stamps timestamp.
    let (n4, r4) = bupd::check_notice("v0.17.58", &inst_exe, &cache, 200000);
    assert(n4.as_str().find("v0.17.58 -> v0.17.59") >= 0, "expired cache still shows known newer tag");
    assert(r4, "expired cache requests background refresh");
    let (n5, r5) = bupd::check_notice("v0.17.58", &inst_exe, &cache, 200001);
    assert(n5.as_str().find("v0.17.58 -> v0.17.59") >= 0, "cached tag preserved while refreshing");
    assert(!r5, "re-stamped cache prevents concurrent refresh storm");
}

@test
fn bindgen_jobs_flag_matches_serial() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("hdrs/a.h", "int add_a(int x, int y);\n");
    p.mkfile("hdrs/b.h", "int add_b(int x, int y);\n");
    p.mkfile("hdrs/c.h", "int add_c(int x, int y);\n");
    p.mkfile("hdrs/sub/d.h", "int add_d(int x, int y);\n");
    let root = p.dir();
    let r1 = cli::superc_in(root, "bindgen hdrs -o out1 --jobs=1");
    let r4 = cli::superc_env_in(root, "SC_JOBSERVER", "none", "bindgen hdrs -o out4 --jobs=4");
    assert(r1.ok(), "bindgen --jobs=1 succeeds");
    assert(r4.ok(), "bindgen --jobs=4 succeeds");
    // Same per-header summary order modulo output directory name.
    assert(r1.out_has("bindgen: 4 header(s) -> out1"), "serial header summary");
    assert(r4.out_has("bindgen: 4 header(s) -> out4"), "parallel header summary");
    for rel in ["a.spc", "b.spc", "c.spc", "sub/d.spc"] {
        let p1 = format("{}/out1/{}", root, rel);
        let p4 = format("{}/out4/{}", root, rel);
        let f1 = loader::read_file(&p1).unwrap_or(String::new());
        let f4 = loader::read_file(&p4).unwrap_or(String::new());
        assert(f1.len() != 0 && f1 == f4, "parallel bindgen matches serial output byte for byte");
    }
    assert_eq(cli::superc_in(root, "bindgen hdrs -o out0 --jobs=0").exit, 1);
}

fn scan_hash_pair(text: str) (u64, u64) {
    let mut s = String::from_str(text);
    s.pad_nul(lex::SOURCE_PAD);
    let mut lx = lex::Lexer::new(&mut s, "test.spc");
    lx.scan_tokens();
    assert(!lx.has_errors(), "test snippet lexes cleanly");
    return loader::hash_token_stream(lx.bytes, &lx.tokens);
}

@test
fn hash_token_stream_comment_invariance() {
    let (t0, l0) = scan_hash_pair("pub fn f() i32 {\n    return 1;\n}\n");
    assert(t0 != 0 && l0 != 0, "hashes are non-zero");

    // Trailing end-of-line and EOF comments preserve both tok_id and loc_tok_id.
    let (t1, l1) = scan_hash_pair("pub fn f() i32 { // eol comment\n    return 1; // value\n}\n// trailing\n");
    assert_eq(t0, t1);
    assert_eq(l0, l1);

    // A line-shifting comment preserves tok_id but changes loc_tok_id (for debug/trap line numbers).
    let (t2, l2) = scan_hash_pair("// shifted\npub fn f() i32 {\n    return 1;\n}\n");
    assert_eq(t0, t2);
    assert(l0 != l2, "line shift changes loc_tok_id");

    // A column-shifting inline block comment preserves tok_id but changes loc_tok_id.
    let (t3, l3) = scan_hash_pair("/* pad */ pub fn f() i32 {\n    return 1;\n}\n");
    assert_eq(t0, t3);
    assert(l0 != l3, "column shift changes loc_tok_id");

    // Any real code or string-literal change alters both hashes.
    let (t4, l4) = scan_hash_pair("pub fn f() i32 {\n    return 2;\n}\n");
    assert(t0 != t4 && l0 != l4, "code change alters both hashes");
    let (ts1, ls1) = scan_hash_pair("pub fn s() str { return \"a // b\"; }\n");
    let (ts2, ls2) = scan_hash_pair("pub fn s() str { return \"a // c\"; }\n");
    assert(ts1 != ts2 && ls1 != ls2, "comment-like text inside string literal alters both hashes");

    // Empty and comment-only sources produce non-zero, identical hashes.
    let (te0, le0) = scan_hash_pair("");
    let (te1, le1) = scan_hash_pair("// only comments\n/* block */\n");
    assert(te0 != 0 && le0 != 0, "empty source hashes are non-zero");
    assert_eq(te0, te1);
    assert_eq(le0, le1);
}

@test
fn emit_stamp_ignores_position_preserving_comments() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let cache = format("{}/cache", p.dir());
    let _env = cli::set_env("SC_CACHE_DIR", &cache);
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/lib.spc", "pub fn val() i32 {\n    return 3;\n}\n");
    p.mkfile("src/main.spc", "import lib;\nfn main() i32 {\n    return lib::val();\n}\n");
    let root = p.dir();

    let cold = cli::superc_in(root, "build -o app");
    assert(cold.ok(), "initial build succeeds");

    // Position-preserving comment edit (end-of-line + EOF) hits .emit_stamp directly.
    p.mkfile("src/lib.spc", "pub fn val() i32 { // unchanged position\n    return 3;\n}\n// trailing note\n");
    let fast = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build -o app");
    assert(fast.ok(), "comment-only build succeeds");
    assert(!fast.out_has("phase load"), "position-preserving comment edit skips transpilation via .emit_stamp");

    // Even when .emit_stamp is bypassed, prover and .tu_cache both reuse the comment-edited module.
    p.mkfile("src/lib.spc", "pub fn val() i32 { // another eol note\n    return 3;\n}\n// second trailing note\n");
    let bypass = cli::superc_env_in(root, "SC_NO_EMIT_CACHE", "1 SC_CEMIT_STATS=1 SC_BUILD_STATS=-", "build -o app");
    assert(bypass.ok(), "SC_NO_EMIT_CACHE comment-only build succeeds");
    assert(bypass.out_has("prove: 0 to prove"), "prover skips comment-edited module");
    assert(bypass.out_has("\"stale\":0"), ".tu_cache replays all modules across position-preserving comment edit");

    // Line-shifting comment edit must re-emit (for line info) while still hitting the proof record.
    p.mkfile("src/lib.spc", "// shift line\npub fn val() i32 {\n    return 3;\n}\n");
    let shifted = cli::superc_env_in(root, "SC_CEMIT_STATS", "1", "build -o app");
    assert(shifted.ok(), "line-shifting comment edit builds");
    assert(shifted.out_has("phase load"), "line-shifting comment edit does not skip .emit_stamp");
    assert(shifted.out_has("prove: 0 to prove"), "line-shifting comment edit still hits canonical proof record");

    // Unclosed block comment is a lex error and must not be swallowed by .emit_stamp.
    p.mkfile("src/lib.spc", "pub fn val() i32 {\n    return 3;\n}\n/* unterminated\n");
    let bad = cli::superc_in(root, "build -o app");
    assert(bad.exit != 0, "unterminated block comment fails build");

    // Real code edit compiles and produces the updated exit code.
    p.mkfile("src/lib.spc", "pub fn val() i32 {\n    return 7;\n}\n");
    let run = cli::superc_in(root, "run");
    assert_eq(run.exit, 7);
}
