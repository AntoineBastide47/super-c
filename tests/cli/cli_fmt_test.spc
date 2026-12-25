// `super-c fmt` end to end: --check exit codes and path reporting, in-place rewrite of an unformatted
// file, idempotence of an already-formatted file, directory recursion, stdin, and the parse-failure
// path. Drives the built compiler as a subprocess over on-disk projects.
import tests::cli_harness as cli;
import module::loader as loader;

const UGLY: str = "fn  main( )i32{return   0;}\n";
const CLEAN: str = "fn main() i32 {\n    return 0;\n}\n";

fn read(root: str, rel: str) String {
    let mut p = String::from_str(root);
    p.push_byte(b'/');
    p.push_str(rel);
    return loader::read_file(&p).unwrap();
}

@test
fn fmt_check_reports_unformatted() {
    let p = cli::proj_new();
    p.mkfile("a.spc", UGLY);
    let root = p.dir();
    let mut args = String::from_str("fmt --check \"");
    args.push_str(root);
    args.push_str("/a.spc\"");
    let r = p.run_raw(&args);
    // --check writes nothing, prints the offending path, and exits 1.
    assert_eq(r.exit, 1);
    assert(r.out_has("a.spc"), "the unformatted path is named");
    // The file is untouched by --check.
    assert(read(root, "a.spc").as_str() == UGLY, "check does not rewrite");
}

@test
fn fmt_rewrites_in_place() {
    let p = cli::proj_new();
    p.mkfile("a.spc", UGLY);
    let root = p.dir();
    let mut args = String::from_str("fmt \"");
    args.push_str(root);
    args.push_str("/a.spc\"");
    let r = p.run_raw(&args);
    assert(r.ok(), "fmt rewrites and exits 0");
    // The rewrite is canonical, and a second --check now passes.
    assert(read(root, "a.spc").as_str() == CLEAN, "the file is now canonical");
    let mut cargs = String::from_str("fmt --check \"");
    cargs.push_str(root);
    cargs.push_str("/a.spc\"");
    assert(p.run_raw(&cargs).ok(), "the rewritten file is stable");
}

@test
fn fmt_recurses_a_directory() {
    let p = cli::proj_new();
    p.mkfile("src/a.spc", UGLY);
    p.mkfile("src/sub/b.spc", UGLY);
    let root = p.dir();
    let mut args = String::from_str("fmt \"");
    args.push_str(root);
    args.push_str("/src\"");
    assert(p.run_raw(&args).ok(), "fmt on a directory succeeds");
    assert(read(root, "src/a.spc").as_str() == CLEAN, "top-level file formatted");
    assert(read(root, "src/sub/b.spc").as_str() == CLEAN, "nested file formatted");
}

@test
fn fmt_stdin_to_stdout() {
    let p = cli::proj_new();
    p.mkfile("in.spc", UGLY);
    let root = p.dir();
    let mut inp = String::from_str(root);
    inp.push_str("/in.spc");
    let mut outp = String::from_str(root);
    outp.push_str("/out.txt");
    let mut cmd = String::from_str("\"");
    cmd.push_str(cli::superc_path());
    cmd.push_str("\" fmt -");
    let rc = cli::run_io(cmd.cstr(), inp.cstr(), outp.cstr(), null);
    assert_eq(rc, 0);
    // `-` reads stdin and writes the canonical form to stdout.
    assert(read(root, "out.txt").as_str() == CLEAN, "stdin formats to stdout");
}

@test
fn fmt_missing_file_errors() {
    let p = cli::proj_new();
    let root = p.dir();
    let mut args = String::from_str("fmt \"");
    args.push_str(root);
    args.push_str("/nope.spc\"");
    let r = p.run_raw(&args);
    assert_eq(r.exit, 1);
    assert(r.out_has("cannot read"), "a missing path is reported");
}

@test
fn fmt_unparseable_file_is_not_rewritten() {
    let p = cli::proj_new();
    let BAD: str = "fn main( { return }\n";
    p.mkfile("bad.spc", BAD);
    let root = p.dir();
    let mut args = String::from_str("fmt \"");
    args.push_str(root);
    args.push_str("/bad.spc\"");
    let r = p.run_raw(&args);
    // A file the compiler cannot parse: diagnostics, exit 1, and the bytes are left as they were.
    assert_eq(r.exit, 1);
    assert(r.out_shows("error: expected ')'") && r.out_shows("bad.spc:1:10"), "the parse error is reported");
    assert(read(root, "bad.spc").as_str() == BAD, "an unparseable file is never rewritten");
}

// A rewrite goes through a temp file and a rename; a symlinked source keeps its link, and the file it
// names gets the formatted text.
@test
fn fmt_rewrites_through_a_symlink() {
    if cli::on_wasm() || cli::on_windows() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("real/a.spc", UGLY);
    let root = p.dir();
    let mut ln = String::new();
    ln.format_into("ln -s \"{}/real/a.spc\" \"{}/link.spc\"", root, root);
    assert_eq(cli::run_quiet(ln.cstr()), 0);
    let mut args = String::from_str("fmt \"");
    args.push_str(root);
    args.push_str("/link.spc\"");
    assert_eq(p.run_raw(&args).exit, 0);
    assert(read(root, "real/a.spc").as_str() == CLEAN, "the link target is formatted");
    let mut chk = String::new();
    chk.format_into("test -L \"{}/link.spc\"", root);
    assert_eq(cli::run_quiet(chk.cstr()), 0);
    // No temp file is left beside either path.
    assert_eq(cli::dir_count_suffix(root, ".tmp"), 0);
    let mut real = String::from_str(root);
    real.push_str("/real");
    assert_eq(cli::dir_count_suffix(&real, ".tmp"), 0);
}

@test
fn fmt_jobs_flag_matches_serial() {
    let p = cli::proj_new();
    p.mkfile("src/a.spc", UGLY);
    p.mkfile("src/b.spc", CLEAN);
    p.mkfile("src/c.spc", UGLY);
    p.mkfile("src/sub/d.spc", UGLY);
    p.mkfile("src/sub/e.spc", "   \n");
    let root = p.dir();
    // Absolute path so the wasm guest (`wasmtime --dir=/`, no host cwd) opens the directory too.
    let src = format("\"{}/src\"", root);
    let chk1 = format("fmt --check --jobs=1 {}", src.as_str());
    let chk4 = format("fmt --check --jobs=4 {}", src.as_str());
    let chk0 = format("fmt --check --jobs=0 {}", src.as_str());
    let run4 = format("fmt --jobs=4 {}", src.as_str());
    let r1 = cli::superc_in(root, &chk1);
    let r4 = cli::superc_env_in(root, "SC_JOBSERVER", "none", &chk4);
    assert_eq(r1.exit, 1);
    assert_eq(r4.exit, 1);
    assert(r1.out_has("a.spc"), "--check reports unformatted files, not a missing path");
    // Parallel --check prints the same unformatted paths in the exact same order.
    assert(r1.text() == r4.text(), "--jobs=4 --check matches --jobs=1 output");
    // Invalid --jobs=0 is rejected.
    assert_eq(cli::superc_in(root, &chk0).exit, 1);
    // Parallel in-place formatting formats every file, including whitespace-only files.
    assert_eq(cli::superc_env_in(root, "SC_JOBSERVER", "none", &run4).exit, 0);
    assert(read(root, "src/a.spc").as_str() == CLEAN, "a.spc formatted");
    assert(read(root, "src/b.spc").as_str() == CLEAN, "b.spc unchanged");
    assert(read(root, "src/c.spc").as_str() == CLEAN, "c.spc formatted");
    assert(read(root, "src/sub/d.spc").as_str() == CLEAN, "sub/d.spc formatted");
    assert(read(root, "src/sub/e.spc").as_str() == "", "whitespace-only file emptied");
    assert_eq(cli::superc_env_in(root, "SC_JOBSERVER", "none", &chk4).exit, 0);
}
