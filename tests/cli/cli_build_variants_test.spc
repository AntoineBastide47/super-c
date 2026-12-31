// Build-system paths beyond a plain binary: `super-c test` over a manifest with a tests/ directory
// (the manifest test driver), and `[lib]` static and shared library builds (the library-artifact
// naming and link path). All use native subcommands, so they run on every lane.
import tests::cli_harness as cli;
import build_system::build as bsys;
import driver_shim as shim;
import std::platform::fs;

// The shards of `super-c test` balance by tests/durations.tsv: the longest test first, each to the shard
// with the least recorded time (a: 10 s alone; d, b, c: 8 + 1 + 1 s). Also covers `tests/` importing
// from `src/`. --test-record-durations merges the run's times into the file: every test of the suite
// listed, a name the suite no longer has dropped. A filtered run builds only the files with a match, so
// it keeps the lines of the other files. --test-durations names another weights file and
// --test-record-durations=F another output.
@test
fn manifest_test_shards_by_duration() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/util.spc", "pub fn add(a: i32, b: i32) i32 {\n    return a + b;\n}\n");
    p.mkfile("src/main.spc", "import util;\n\nfn main() i32 {\n    return util::add(2, 3) - 5;\n}\n");
    p.mkfile(
        "tests/t.spc",
        "import util;\n\n@test\nfn a() {\n    assert_eq(util::add(2, 3), 5);\n}\n@test\nfn b() {}\n@test\nfn c() {}\n@test\nfn d() {}\n",
    );
    p.mkfile(
        "tests/durations.tsv",
        "# weights\n10.00\ttests::t::a\n1.00\ttests::t::b\n1.00\ttests::t::c\n8.00\ttests::t::d\n3.00\ttests::t::gone\n",
    );
    let root = p.dir();
    let s1 = cli::superc_in(root, "test --test-shard=1/2");
    assert(s1.ok(), "shard 1 runs");
    assert(s1.out_has("running 1 test (shard 1/2)") && s1.out_has("test tests::t::a ... ok"), "the longest alone");
    let s2 = cli::superc_in(root, "test --test-shard=2/2");
    assert(s2.ok(), "shard 2 runs");
    assert(s2.out_has("running 3 tests (shard 2/2)"), "the other three");
    assert(!s2.out_has("tests::t::a ..."), "no test in both shards");
    p.mkfile("tests/u.spc", "@test\nfn e() {}\n");
    p.mkfile(
        "tests/durations.tsv",
        "# weights\n10.00\ttests::t::a\n1.00\ttests::t::b\n1.00\ttests::t::c\n8.00\ttests::t::d\n3.00\ttests::t::gone\n2.00\ttests::u::e\n",
    );
    let mut fp = String::from_str(root);
    fp.push_str("/tests/durations.tsv");
    let rf = cli::superc_in(root, "test --quiet --test-record-durations --filter=t::a");
    assert(rf.ok(), "a filtered recording run succeeds");
    let ff = cli::read_text(&fp);
    assert(ff.as_str().contains("\n2.00\ttests::u::e\n"), "a filtered run keeps the line of a file it did not build");
    assert(
        ff.as_str().contains("\n1.00\ttests::t::b\n") && !ff.as_str().contains("\n10.00\ttests::t::a\n"),
        "only the run test changes",
    );
    let r = cli::superc_in(root, "test --quiet --test-record-durations");
    assert(r.ok(), "a recording run succeeds");
    let f = cli::read_text(&fp);
    assert(f.as_str().starts_with("# super-c test --test-record-durations"), "the header names the writer");
    assert(
        f.as_str().contains("\ttests::t::a\n") && f.as_str().contains("\ttests::t::d\n") && f.as_str().contains(
            "\ttests::u::e\n",
        ),
        "every test is listed",
    );
    assert(!f.as_str().contains("tests::t::gone"), "a name the suite lost is dropped");
    // A CI lane's own file weighs the shards (b: 20 s alone), and a shard records only the tests it ran
    // into a file of its own; the suite's file stays as it was.
    p.mkfile(
        "lane.tsv",
        "20.00\ttests::t::b\n1.00\ttests::t::a\n1.00\ttests::t::c\n1.00\ttests::t::d\n1.00\ttests::u::e\n",
    );
    let l = cli::superc_in(
        root,
        "test --quiet --test-shard=1/2 --test-durations=lane.tsv --test-record-durations=shard1.tsv",
    );
    assert(l.ok(), "a lane shard runs");
    let mut sp = String::from_str(root);
    sp.push_str("/shard1.tsv");
    let sf = cli::read_text(&sp);
    assert(sf.as_str().contains("\ttests::t::b\n"), "the shard records its test");
    assert(!sf.as_str().contains("tests::t::a") && !sf.as_str().contains("tests::u::e"), "and no other");
    assert(cli::read_text(&fp).as_str() == f.as_str(), "the suite's file is unchanged");
    // `--test-filter-file` selects exact test names and `module::` prefixes, ignoring blanks and `#` comments.
    p.mkfile("only.txt", "# comment\n\ntests::t::a\ntests::u::\n");
    let ff_run = cli::superc_in(root, "test --no-build --test-filter-file=only.txt");
    assert(ff_run.ok(), "filter-file run succeeds");
    assert(
        ff_run.out_has("running 2 tests") && ff_run.out_has("test tests::t::a ... ok") && ff_run.out_has(
            "test tests::u::e ... ok",
        ),
        "filter-file runs exact and prefix matches",
    );
    assert(!ff_run.out_has("tests::t::b ..."), "filter-file excludes non-matching tests");
    let ff_bad = cli::superc_in(root, "test --no-build --test-filter-file=no_such_file.txt");
    assert(!ff_bad.ok(), "missing filter-file fails loudly");
}

// A library whose public function nothing in it calls, beside a private function nothing calls.
const LIB: str = "pub fn util() i32 {\n    return 42;\n}\n\nfn helper() i32 {\n    return 2;\n}\n";

// Build a [lib] with the static and/or shared artifact: it builds each artifact under its platform
// name and lints once. The private dead function is reported once; the public one is API and never
// reported.
fn library_build(stat: bool, shared: bool) {
    let p = cli::proj_new();
    let types = if stat && shared {
        "\"static\", \"shared\""
    } else if stat {
        "\"static\""
    } else {
        "\"shared\""
    };
    p.mkfile("build.toml", format("[lib]\nname = \"mylib\"\nroot = \"src/lib.spc\"\ntype = [{}]\n", types).as_str());
    p.mkfile("src/lib.spc", LIB);
    let root = p.dir();
    let r = cli::superc_in(root, "build");
    assert(r.ok(), types);
    let host = unsafe shim::sc_host_platform();
    for kind in 0..2 {
        let want = if kind == 0 {
            stat
        } else {
            shared
        };
        let leaf = bsys::lib_file("mylib", kind == 1, host);
        let rel = format("build/debug-lib/{}", leaf.as_str());
        assert(r.out_has(format("built {}", rel.as_str()).as_str()) == want, leaf.as_str());
        assert(fs::stat(format("{}/{}", root, rel.as_str()).as_str()).is_ok() == want, "the artifact exists");
    }
    let out = unsafe str::from_cstr(r.out);
    let at = out.find("unused function 'helper'");
    assert(at >= 0, "the private dead function is reported");
    assert(out.slice(at as usize + 1, out.len()).find("unused function 'helper'") < 0, "once");
    assert(!r.out_has("'util'"), "the public function is not reported");
}

@test
fn static_library_build() {
    library_build(true, false);
}

@test
fn shared_library_build() {
    library_build(false, true);
}

@test
fn static_and_shared_library_build() {
    library_build(true, true);
}

// An edit that lands in the same second as the previous compile of its unit still recompiles it:
// mtimes have second granularity, so the engine tracks what the emit sync rewrote in this build. The
// build's outputs are dated in the future and the edited source in the past, so the source is never newer
// than them, as in the same second.
@test
fn same_second_edit_recompiles() {
    if cli::on_windows() || cli::on_wasm() {
        return; // `touch -t` and `find` need a POSIX host
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 3;\n}\n");
    let root = p.dir();
    let first = cli::superc_in(root, "run");
    assert_eq(first.exit, 3);
    let mut later = format("find \"{}/build\" -type f -exec touch -t 203001010000 {{}} +", root);
    assert_eq(cli::run_quiet(later.cstr()), 0);
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 4;\n}\n");
    let mut back = format("touch -t 202001010000 \"{}/src/main.spc\"", root);
    assert_eq(cli::run_quiet(back.cstr()), 0);
    let second = cli::superc_in(root, "run");
    assert_eq(second.exit, 4);
}

// An object this build rewrote relinks the binary even when the binary is dated after it, which stands in
// for an edit in the same second as the previous link: the engine's own emission tells it what it
// rewrote, an external transpiler leaves the record `.emit_rewritten` (it names the rewritten object and
// not the unchanged one), and a transpiler that leaves none counts its whole tree as rewritten.
@test
fn rewritten_object_relinks_under_a_later_binary() {
    if cli::on_windows() || cli::on_wasm() {
        return; // `touch -t` and the `sh` transpiler need a POSIX host
    }
    for lane in 0..3 {
        let p = cli::proj_new();
        p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
        p.mkfile("src/main.spc", "import lib;\n\nfn main() i32 {\n    return lib::v();\n}\n");
        p.mkfile("src/lib.spc", "@noinline\npub fn v() i32 {\n    return 3;\n}\n");
        p.mkfile(
            "tr.sh",
            format("\"{}\" \"$@\" || exit $?\nrm -f build/debug/.emit_rewritten\n", cli::superc_path()).as_str(),
        );
        let root = p.dir();
        let args = if lane == 0 {
            String::from_str("build -o app")
        } else if lane == 1 {
            format("build \"--transpiler={}\" -o app", cli::superc_path())
        } else {
            String::from_str("build \"--transpiler=sh tr.sh\" -o app")
        };
        let app = format("{}/app", root);
        assert(cli::superc_in(root, &args).ok(), "the first build");
        assert_eq(cli::exe_env_in(&app, root, "SC_NONE", "", "").exit, 3);
        let mut later = format("touch -t 203001010000 \"{}\"", app.as_str());
        assert_eq(cli::run_quiet(later.cstr()), 0);
        p.mkfile("src/lib.spc", "@noinline\npub fn v() i32 {\n    return 4;\n}\n");
        assert(cli::superc_in(root, &args).ok(), "the build after the edit");
        assert_eq(cli::exe_env_in(&app, root, "SC_NONE", "", "").exit, 4);
        if lane == 1 {
            let rec = cli::read_text(format("{}/build/debug/.emit_rewritten", root).as_str());
            assert(rec.contains("lib.o\n") && !rec.contains("main.o"), "the record names the rewritten object alone");
        }
    }
}

// A build whose emission fails leaves the tree it compiles from as the last successful emission wrote
// it: a later build that emits that text again must not take it for a file older than its object.
@test
fn failed_emission_keeps_the_tree() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/main.spc", "fn main() i32 {\n    return 3;\n}\n");
    let root = p.dir();
    assert(cli::superc_in(root, "build").ok(), "the first build");
    let c = format("{}/build/debug/raw/main.o", root);
    let before = cli::read_text(&c);
    // The link flags, which the emission writes before any unit, cannot be written: a directory sits at
    // their path.
    let blocked = format("{}/build/debug/raw/__ldflags", root);
    let _ = fs::unlink(&blocked);
    assert(fs::mkdir_all(&blocked).is_ok(), "the block is in place");
    p.mkfile(
        "src/main.spc",
        "@link(\"m\")\nextern \"C\" {\n    fn abs(x: i32) i32;\n}\n\nfn main() i32 {\n    return unsafe abs(-3);\n}\n",
    );
    let bad = cli::superc_in(root, "build");
    assert(bad.exit != 0 && bad.out_has("__ldflags"), "unwritable link flags fail the emission");
    assert(before.len() > 16, "the full object file was read");
    assert(cli::read_text(&c).as_str() == before.as_str(), "the failed emission wrote no object");
}

// How many C files module `main` emits into `dir`: `main.c` and its parts `main__p<k>.c`.
fn shard_parts(dir: str) i32 {
    let mut n: i32 = 0;
    let mut d = fs::read_dir(dir).unwrap();
    while let Some(Ok(e)) = d.next() {
        let nm = e.name;
        n += (nm == "main.c" || nm.starts_with("main__p") && nm.ends_with(".c")) as i32;
    }
    return n;
}

// The compiler decides a module's shard count from its emitted size (about one shard per 256 KiB
// of C), keeps the count across rebuilds, and lets a `[shards]` entry in build.toml override it: the
// emitted C tree (`--emit-c`) shows it as the module's part files. Three emissions of a large program:
// they take the long timeout.
@test(timeout = 300)
fn shard_counts_follow_emitted_size() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    // 1,500 small functions render to several hundred KiB of C: more than one shard. `@used` keeps the
    // ones `main` does not call.
    let mut src = String::new();
    for i in 0..1500 {
        src.push_str("@used\nfn f");
        src.push_u64(i as u64);
        src.push_str("(a: i32) i32 {\n    let mut s = a;\n");
        for k in 0..6 {
            src.push_str("    s = s * 3 + ");
            src.push_u64((i * 7 + k) as u64);
            src.push_str(";\n    if s > 1000000 {\n        s = s - 1000000;\n    }\n");
        }
        src.push_str("    return s;\n}\n");
    }
    src.push_str("fn main() i32 {\n    return f0(1) + f1499(2) - f0(1) - f1499(2);\n}\n");
    p.mkfile("src/main.spc", &src);
    let root = p.dir();
    let r = cli::superc_in(root, "build --emit-c");
    assert(r.ok(), "the build succeeds");
    let mut gen = String::from_str(root);
    gen.push_str("/build/debug/raw");
    let parts = shard_parts(&gen);
    assert(parts >= 2, "the large module has more than one shard");
    let again = cli::superc_in(root, "build --emit-c");
    assert(again.ok(), "the rebuild succeeds");
    assert_eq(shard_parts(&gen), parts);
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n[shards]\n\"main\" = 1\n");
    let over = cli::superc_in(root, "build --emit-c");
    assert(over.ok(), "the override builds");
    assert_eq(shard_parts(&gen), 1);
}

// A `[lib]` build's dyn call of an interface of one conformance calls the method directly only for that
// type's table, and through the table for any other: code built apart from the library may pass it a
// value of another type (`Lower::guarded_call`).
@test
fn a_library_keeps_its_dyn_calls() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "[lib]\nname = \"shapes\"\nroot = \"src/lib.spc\"\ntype = [\"static\"]\n");
    p.mkfile(
        "src/lib.spc",
        "pub interface Shape {\n    fn area(self: &Self) u64;\n}\n\npub struct Sq {\n    pub s: u64,\n}\n\nextend Sq as Shape {\n    pub fn area(self: &Self) u64 {\n        return self.s * self.s;\n    }\n}\n\n@noinline\npub fn total(d: &dyn Shape) u64 {\n    return d.area();\n}\n",
    );
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "total", "build --profile=release");
    let ok = r.ok() && r.out_has("fn @") && r.out_has("Sq__Shape__vtbl") && r.out_has("call.ind");
    if !ok {
        r.show();
    }
    assert(ok, "the library's dyn call checks the table and keeps the call through it");
}

// `LayoutCalc` must resolve generative struct fields (such as `SoAPtrs<T>` inside `SoA<T>`) when
// laying out a containing aggregate or enum payload during C emission.
@test
fn emit_c_enum_payload_with_soa() {
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/main.spc",
        "import std::collections::soa as *;\n\n@derive(Copy)\nstruct Row {\n    pub id: u64,\n    pub ok: bool,\n}\n\nfn make() Result<SoA<Row>, i32> {\n    let mut a = SoA::<Row>::new();\n    a.push(Row { id: 7, ok: true });\n    return Ok(a);\n}\n\nfn main() i32 {\n    let a = make().unwrap();\n    return a.len() as i32 - 1;\n}\n",
    );
    let r = cli::superc_in(p.dir(), "build --emit-c");
    if !r.ok() {
        r.show();
    }
    assert(r.ok(), "C emission lays out Result<SoA<Row>, i32> without refusing");
}
