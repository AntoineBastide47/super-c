// The checked prelude image (`driver::prelude_image`): a build that loads it publishes what a build that
// checks the prelude publishes, and a std edit makes the next build check the prelude again. Also the
// std modules a prelude file imports, and the interface-default bound a conformance in another module
// must meet.
import tests::cli_harness as cli;
import driver::util as du;
import driver::prelude_image as pimg;
import module::loader as loader;
import driver_shim as shim;
import build_system::objcache as ocache;
import build_system::build as bsys;
import std::compress::lz4 as lz4;
import time;
import utils::persist as per;
import std::platform::clock;
import std::platform::fs;
import std::parallel::runtime as prt;

// Build `main.spc` under `root` into `o<tag>/app` with the copied std tree and the test's own cache;
// the type table goes to `tt<tag>.txt`. The table.
fn build(root: str, tag: str) String {
    let mut env = String::new();
    env.format_into("{}/cache SC_STD_DIR={}/sc/std SC_TYPE_TABLE={}/tt{}.txt", root, root, root, tag);
    let mut args = String::new();
    args.format_into("build -fno-prove main.spc -o {}/o{}/app --out-dir={}/o{}", root, tag, root, tag);
    let r = cli::superc_env_in(root, "SC_CACHE_DIR", &env, &args);
    assert(r.ok(), "the build succeeds");
    let mut tp = String::new();
    tp.format_into("{}/tt{}.txt", root, tag);
    return cli::read_text(&tp);
}

// The exit code of the program build `tag` made.
fn run(root: str, tag: str) i32 {
    let mut exe = String::new();
    exe.format_into("{}/o{}/app{}", root, tag, unsafe str::from_cstr(cli::binext()));
    return cli::exe_env_in(&exe, root, "SC_NONE", "1", "").exit;
}

@test
fn prelude_image_matches_a_checked_prelude_and_follows_std_edits() {
    let p = cli::proj_new();
    let root = p.dir();
    cli::copy_std(root);
    // A new std file: the prelude is checked again (a cold image records `zz_answer`, warm reuses it).
    p.mkfile("sc/std/zz_answer.spc", "pub fn zz_answer() i32 {\n    return 42;\n}\n");
    p.mkfile("main.spc", "fn main() i32 {\n    return zz_answer();\n}\n");
    let cold = build(root, "1");
    let warm = build(root, "2");
    assert(cold.equals(&warm), "the image publishes the table a checked prelude does");
    assert(run(root, "2") == 42, "the program runs");
    // A changed std file: the prelude is checked again (the old image would answer 42).
    p.mkfile("sc/std/zz_answer.spc", "pub fn zz_answer() i32 {\n    return 43;\n}\n");
    let _ = build(root, "3");
    assert(run(root, "3") == 43, "the edit reaches the program");
    // A prelude file that imports a binding: a project file or a root file of that module path would
    // get the std module, so the build names the clash.
    p.mkfile("sc/ffi/zz_bind.spc", "pub fn zz_one() i32 {\n    return 1;\n}\n");
    p.mkfile("sc/std/zz_user.spc", "import zz_bind;\n\npub fn zz_two() i32 {\n    return zz_bind::zz_one() + 1;\n}\n");
    p.mkfile("zz_bind.spc", "pub fn zz_one() i32 {\n    return 5;\n}\n");
    p.mkfile("main.spc", "import zz_bind;\n\nfn main() i32 {\n    return zz_bind::zz_one();\n}\n");
    let mut env = String::new();
    env.format_into("{}/cache SC_STD_DIR={}/sc/std", root, root);
    let r = cli::superc_env_in(root, "SC_CACHE_DIR", &env, "build -fno-prove main.spc");
    assert(
        r.exit != 0 && r.out_has("names module 'zz_bind', which the std prelude loads from"),
        "a project file clashes",
    );
    let r2 = cli::superc_env_in(root, "SC_CACHE_DIR", &env, "build -fno-prove zz_bind.spc");
    assert(r2.exit != 0 && r2.out_has("the root file 'zz_bind.spc' names module 'zz_bind'"), "a root file clashes");
}

// A std type whose layout a `const fn` of std computes: the prelude check runs it, and the image keeps that
// read (`Package.ce_reads`), so an edit of the function rebuilds a project module that reads the layout,
// though the project's own check runs nothing of it (the per-TU cache, `tuc::ce_sites`).
@test
fn prelude_image_keeps_the_functions_its_check_ran() {
    let p = cli::proj_new();
    let root = p.dir();
    cli::copy_std(root);
    let k0 = String::from_str(
        "pub const fn zz_k_of(x: u64) u64 {\n    return x * 3;\n}\n\npub struct ZzBuf {\n    pub d: [u8; zz_k_of(4) as usize],\n}\n",
    );
    p.mkfile("sc/std/zz_k.spc", &k0);
    p.mkfile("a.spc", "@noinline\npub fn f() i32 {\n    return sizeof(ZzBuf) as i32;\n}\n");
    p.mkfile("main.spc", "import a;\n\nfn main() i32 {\n    return a::f() - 12;\n}\n");
    let mut env = String::new();
    env.format_into("{}/cache SC_STD_DIR={}/sc/std", root, root);
    let mut exe = String::new();
    exe.format_into("{}/o/app{}", root, unsafe str::from_cstr(cli::binext()));
    // Twice: the prelude checked, then loaded from its image.
    for _ in 0..2 {
        assert(
            cli::superc_env_in(root, "SC_CACHE_DIR", &env, "build -fno-prove main.spc -o o/app --out-dir=o").ok(),
            "the build",
        );
    }
    assert(cli::exe_env_in(&exe, root, "SC_NONE", "1", "").exit == 0, "the std layout");
    p.mkfile("sc/std/zz_k.spc", k0.replace("x * 3", "x * 5").as_str());
    assert(
        cli::superc_env_in(root, "SC_CACHE_DIR", &env, "build -fno-prove main.spc -o o/app --out-dir=o").ok(),
        "the build after the edit",
    );
    assert(cli::exe_env_in(&exe, root, "SC_NONE", "1", "").exit == 8, "the edited layout");
}

// The prelude of std copy `sd` below `root`, loaded.
fn load_prelude(root: str, sd: str) loader::Package {
    let host = unsafe shim::sc_host_platform();
    let q = loader::package_load_prelude(root, "", sd, host, Vector::<String>::new(), Vector::<String>::new());
    assert(q.ok && q.modules.len() != 0, "the prelude loads");
    return q;
}

// A prelude file imports another, listed after it, which loads once, as a prelude module, and a std
// module that is no prelude file, of which the prelude reaches one function: the module's other function
// is checked before the prelude's types publish too, so its call of the helper both share gets the
// helper's type, not a stale id.
@test
fn a_prelude_file_imports_std_modules() {
    let p = cli::proj_new();
    let root = p.dir();
    cli::copy_std(root);
    p.mkfile(
        "sc/std/zz_lib/m.spc",
        "fn h() i32 {\n    return 2;\n}\n\npub fn f() i32 {\n    return h();\n}\n\npub fn g() i32 {\n    return h() + 1;\n}\n",
    );
    p.mkfile("sc/std/zz_p.spc", "import std::zz_lib::m;\n\npub fn zz_p() i32 {\n    return m::f();\n}\n");
    p.mkfile("sc/std/zz_o.spc", "import std::zz_p;\n\npub fn zz_o() i32 {\n    return zz_p::zz_p() + 40;\n}\n");
    p.mkfile("main.spc", "fn main() i32 {\n    return zz_o();\n}\n");
    let sd = format("{}/sc/std", root);
    // The serial loader and the parallel one, which replays the roots after reading them all.
    {
        defer {
            loader::set_load_jobs(1);
            prt::shutdown();
        }
        for jobs in [1u32, 2u32] {
            loader::set_load_jobs(jobs);
            let q = load_prelude(root, &sd);
            let mut copies: usize = 0;
            for i in 0..q.modules.len() {
                assert(q.modules.at(i).path.len() != 0, "every module has a path");
                if q.modules.at(i).file.as_str().ends_with("/zz_p.spc") {
                    copies += 1;
                    assert(q.modules.at(i).prelude, "the imported prelude file is a prelude module");
                }
            }
            assert_eq(copies, 1);
        }
    }
    let _ = build(root, "0");
    assert(run(root, "0") == 42, "the program runs");
}

// The image records the std text the prelude check read: a std file edited after the load (during the
// check) makes a reader reject the image, and an unchanged tree reads it.
@test
fn prelude_image_records_the_std_text_it_checked() {
    let p = cli::proj_new();
    let root = p.dir();
    cli::copy_std(root);
    let sd = format("{}/sc/std", root);
    let cache = format("{}/cache", root);
    let taken = clock::wall_ns();
    let q = load_prelude(root, &sd);
    let img = String::from_str("image");
    pimg::write(&cache, 1, 2, &q, &sd, pimg::dir_id(&sd), taken, &img);
    let mut at: usize = 0;
    assert(pimg::read(&cache, 1, 2, &q.std_root, &mut at).is_some(), "an unchanged std tree reads the image");
    let mut f = String::new();
    f.format_into("{}/option.spc", sd.as_str());
    let mut text = cli::read_text(&f);
    text.push_str("\n");
    p.mkfile("sc/std/option.spc", &text);
    pimg::write(&cache, 1, 2, &q, &sd, pimg::dir_id(&sd), taken, &img);
    assert(
        pimg::read(&cache, 1, 2, &q.std_root, &mut at).is_none(),
        "a std file edited after the load rejects the image",
    );
}

// A std file whose modification time is the one the image records, and lay two seconds or more before
// the load, keeps its recorded hash unread: an edit gives the file a new time and rejects the image, and
// the old time set back vouches for the file again.
@test
fn prelude_image_trusts_an_old_unchanged_modification_time() {
    let p = cli::proj_new();
    let root = p.dir();
    cli::copy_std(root);
    let sd = format("{}/sc/std", root);
    let f = format("{}/option.spc", sd.as_str());
    let old = clock::wall_ns() - 10000000000;
    assert(fs::set_times(&f, fs::FileTime::Keep, fs::FileTime::At(old)).is_ok(), "the time sets");
    let taken = clock::wall_ns();
    let q = load_prelude(root, &sd);
    let cache = format("{}/cache", root);
    let img = String::from_str("image");
    pimg::write(&cache, 1, 2, &q, &sd, pimg::dir_id(&sd), taken, &img);
    let mut text = cli::read_text(&f);
    text.push_str("\n");
    p.mkfile("sc/std/option.spc", &text);
    let mut at: usize = 0;
    assert(pimg::read(&cache, 1, 2, &q.std_root, &mut at).is_none(), "the edited file's new time rejects the image");
    assert(fs::set_times(&f, fs::FileTime::Keep, fs::FileTime::At(old)).is_ok(), "the time sets back");
    assert(pimg::read(&cache, 1, 2, &q.std_root, &mut at).is_some(), "the old time vouches for the file unread");
}

// An executable's identity is the content hash its linker records, read from its head: a Mach-O
// image's `LC_UUID` or an ELF image's build-id note, not the hash of the whole file. A file that is no
// such image is known by its content hash.
@platform(macos | linux)
@test
fn an_executable_is_known_by_the_identity_its_linker_records() {
    let exe = du::exe_path();
    assert(du::exe_id(&exe) != du::file_id(&exe), "the identity comes from the header");
    assert_eq(du::compiler_id(), du::exe_id(&exe));
    let p = cli::proj_new();
    p.mkfile("a.txt", "no image");
    let txt = format("{}/a.txt", p.dir());
    assert_eq(du::exe_id(&txt), du::file_id(&txt));
}

// The files in directory `dir`.
fn file_count(dir: str) usize {
    return du::list_dir(dir, false).unwrap().len();
}

// `super-c clean` runs the cache sweep, which deletes the prelude images no build reads again: one of an
// older format, one under a name no image has, one whose std files changed, and one whose `prelude_id`
// does not match the running compiler. The live images stay while used within a day and under the byte
// cap, and the five most recently used ones stay whatever their idle time or total size.
@test
fn sweep_deletes_stale_prelude_images() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let root = p.dir();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    cli::copy_std(root);
    let sd = format("{}/sc/std", root);
    let cache = format("{}/cache", root);
    let dir = format("{}/.prelude", cache.as_str());
    let me = du::prelude_id();
    let img = String::from_str("image");
    let q = load_prelude(root, &sd);
    pimg::write(&dir, 3, me, &q, &sd, pimg::dir_id(&sd), clock::wall_ns(), &img);
    let f = format("{}/option.spc", sd.as_str());
    let mut text = cli::read_text(&f);
    text.push_str("\n");
    p.mkfile("sc/std/option.spc", &text);
    let q2 = load_prelude(root, &sd);
    pimg::write(&dir, 1, me, &q2, &sd, pimg::dir_id(&sd), clock::wall_ns(), &img);
    pimg::write(&dir, 2, me ^ 1, &q2, &sd, pimg::dir_id(&sd), clock::wall_ns(), &img);
    let mut old = per::Writer::new();
    old.u64(2);
    old.u64(4);
    old.u64(me);
    old.u64(0);
    old.u64(0);
    old.u64(0);
    let mut oname = String::new();
    ocache::hex64(4, &mut oname);
    ocache::hex64(me, &mut oname);
    p.mkfile(format("cache/.prelude/{}.img", oname.as_str()).as_str(), &old.buf);
    p.mkfile("cache/.prelude/09bf53786c101f5a.img", "an image of an older layout");
    p.mkfile("cache/.prelude/.sweep", "1");
    assert(file_count(&dir) == 5, "five images");
    assert(cli::superc_env_in(root, "SC_CACHE_DIR", &cache, "clean").ok(), "clean succeeds");
    assert(file_count(&dir) == 1, "clean deletes the stale images");
    assert(du::file_mtime(format("{}/.sweep", dir.as_str()).as_str()) != 0, "sweep keeps its stamp");
    let mut at: usize = 0;
    assert(pimg::read(&dir, 1, me, &q2.std_root, &mut at).is_some(), "the live image stays");
    for k in 10..16u64 {
        pimg::write(&dir, k, me, &q2, &sd, pimg::dir_id(&sd), clock::wall_ns(), &img);
    }
    pimg::sweep(&dir, time::now());
    assert(file_count(&dir) == 7, "the images used within a day stay");
    pimg::sweep_cap(&dir, time::now(), 1);
    assert(file_count(&dir) == 5, "byte cap keeps at least the five most recently used images");
    for k in 20..22u64 {
        pimg::write(&dir, k, me, &q2, &sd, pimg::dir_id(&sd), clock::wall_ns(), &img);
    }
    pimg::sweep(&dir, time::now() + 2 * 86400);
    assert(file_count(&dir) == 5, "the five most recently used idle images stay");
}

// Projects with different binary names, extra custom `[profile.*]` tables, and standalone scripts share
// one `.prelude` directory below `SC_CACHE_DIR`, with no per-project or `.scripts` cache roots.
@test
fn projects_and_scripts_share_one_prelude_cache() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let root = p.dir();
    p.mkfile("a/build.toml", "bin = \"alpha\"\nroot = \"main.spc\"\n[profile.extra]\nfp-contract = \"fast\"\n");
    p.mkfile("a/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    p.mkfile("b/build.toml", "bin = \"beta\"\nroot = \"main.spc\"\n");
    p.mkfile("b/main.spc", "fn main() i32 {\n    return 0;\n}\n");
    p.mkfile("script.spc", "fn main() i32 {\n    return 0;\n}\n");
    let cache = format("{}/cache", root);
    let da = format("{}/a", root);
    let db = format("{}/b", root);
    assert(cli::superc_env_in(&da, "SC_CACHE_DIR", &cache, "build").ok(), "alpha builds");
    assert(cli::superc_env_in(&db, "SC_CACHE_DIR", &cache, "build").ok(), "beta builds");
    assert(cli::superc_env_in(root, "SC_CACHE_DIR", &cache, "build script.spc -o sbin").ok(), "script builds");
    let pdir = format("{}/.prelude", cache.as_str());
    assert_eq(file_count(&pdir), 1);
    let entries = du::list_dir(&cache, true).unwrap();
    for i in 0..entries.len() {
        let name = entries.at(i).as_str();
        assert(name == ".prelude" || name == ".prove" || name == ".obj", "cache base holds only shared directories");
    }
}

// A conformance in another module whose bounds the receiver does not meet gives no method, not even
// the interface default it would inherit.
@test
fn default_method_needs_its_conformance_bounds() {
    let p = cli::proj_new();
    p.mkfile(
        "lib/tag.spc",
        "pub interface Tag {\n    fn tag(self: &Self) i32 {\n        return 5;\n    }\n}\n\nextend<T: Tag> Vector<T> as Tag {\n    fn tag(self: &Vector<T>) i32 {\n        return 7 + self.at(0).tag();\n    }\n}\n",
    );
    p.mkfile(
        "main.spc",
        "import lib::tag as *;\n\nstruct S {\n    pub w: u32,\n}\n\nfn main() i32 {\n    let mut v = Vector::<S>::new();\n    v.push(S { w: 1 });\n    return v.tag();\n}\n",
    );
    let r = cli::superc_in(p.dir(), "build main.spc");
    assert(
        r.exit != 0 && r.out_has("cannot call 'Vector<S, Global>::tag': unsatisfied interface bounds"),
        "the bound fails",
    );
}

// User-package native objects share `<SC_CACHE_DIR>/.obj` across worktrees in release mode (zero new
// cache files on the second worktree and byte-identical binaries), keep distinct keys in debug mode
// (`comp_dir` isolation), bypass `.obj` under `SC_NO_EMIT_CACHE=1`, and respect the size cap on sweep.
@test
fn user_packages_share_native_object_cache_across_worktrees() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let root = p.dir();
    let toml = "bin = \"app\"\nroot = \"main.spc\"\n";
    let lib_src = "@noinline\npub fn compute(x: i32) i32 {\n    return (x * 7 + 3) ^ 19;\n}\n";
    let main_src = "import helper;\n\nfn main() i32 {\n    return helper::compute(5) - 53;\n}\n";
    p.mkfile("wt_a/build.toml", toml);
    p.mkfile("wt_a/helper.spc", lib_src);
    p.mkfile("wt_a/main.spc", main_src);
    p.mkfile("wt_b/build.toml", toml);
    p.mkfile("wt_b/helper.spc", lib_src);
    p.mkfile("wt_b/main.spc", main_src);
    let cache = format("{}/cache", root);
    let odir = format("{}/.obj", cache.as_str());
    let da = format("{}/wt_a", root);
    let db = format("{}/wt_b", root);
    assert(cli::superc_env_in(&da, "SC_CACHE_DIR", &cache, "release").ok(), "wt_a release builds");
    let n_rel_a = file_count(&odir);
    assert(n_rel_a > 0, "wt_a populates shared .obj cache");
    assert(cli::superc_env_in(&db, "SC_CACHE_DIR", &cache, "release").ok(), "wt_b release builds");
    let n_rel_b = file_count(&odir);
    assert_eq(n_rel_b, n_rel_a);
    let ext = unsafe str::from_cstr(cli::binext());
    let exe_a = format("{}/wt_a/build/release/app{}", root, ext);
    let exe_b = format("{}/wt_b/build/release/app{}", root, ext);
    let bin_a = cli::read_text(&exe_a);
    let bin_b = cli::read_text(&exe_b);
    assert(bin_a.equals(&bin_b), "cross-worktree release binaries are byte-identical");
    assert(cli::exe_env_in(&exe_b, &db, "SC_NONE", "1", "").exit == 0, "reused binary runs");
    // Debug builds include `comp_dir` only for pieces with relative paths (user modules), so `wt_b`
    // reuses all `std` debug objects from `wt_a` while still isolating its own user debug objects.
    assert(cli::superc_env_in(&da, "SC_CACHE_DIR", &cache, "build").ok(), "wt_a debug builds");
    let n_dbg_a = file_count(&odir);
    assert(n_dbg_a > n_rel_b, "wt_a debug writes distinct debug objects");
    assert(cli::superc_env_in(&db, "SC_CACHE_DIR", &cache, "build").ok(), "wt_b debug builds");
    let n_dbg_b = file_count(&odir);
    assert(n_dbg_b > n_dbg_a, "wt_b debug writes distinct objects for its own comp_dir");
    assert(n_dbg_b - n_dbg_a < n_dbg_a - n_rel_b, "wt_b shares std debug objects with wt_a");
    // `SC_NO_EMIT_CACHE=1` bypasses `.obj` writes even for a brand-new user function.
    p.mkfile("wt_c/build.toml", toml);
    p.mkfile("wt_c/helper.spc", "@noinline\npub fn compute(x: i32) i32 {\n    return x * 11 + 2;\n}\n");
    p.mkfile("wt_c/main.spc", "import helper;\n\nfn main() i32 {\n    return helper::compute(4) - 46;\n}\n");
    let dc = format("{}/wt_c", root);
    let env_off = format("{} SC_NO_EMIT_CACHE=1", cache.as_str());
    assert(cli::superc_env_in(&dc, "SC_CACHE_DIR", &env_off, "release").ok(), "wt_c builds with emit cache off");
    assert_eq(file_count(&odir), n_dbg_b);
    // `super-c clean` deletes `.o` files with a stale `codegen_id` prefix while keeping live entries.
    let stale_o = format("{}/0000000000000000_00000000000000000000000000000001.o", odir.as_str());
    p.mkfile("cache/.obj/0000000000000000_00000000000000000000000000000001.o", "stale");
    assert_eq(file_count(&odir), n_dbg_b + 1);
    assert(cli::superc_env_in(&da, "SC_CACHE_DIR", &cache, "clean").ok(), "clean sweeps stale .o");
    assert(du::file_mtime(&stale_o) == 0, "clean deletes stale codegen_id .o");
    assert_eq(file_count(&odir), n_dbg_b);
    // Size-cap eviction (`sweep_objs_cap`): removes stale `.tmp`, keeps `.sweep`, and evicts oldest first.
    let cap_dir = format("{}/cap_obj", root);
    p.mkfile("cap_obj/.sweep", "1");
    p.mkfile("cap_obj/a.obj", "0123456789");
    p.mkfile("cap_obj/b.obj", "0123456789");
    p.mkfile("cap_obj/c.obj", "0123456789");
    p.mkfile("cap_obj/stale.tmp", "temp");
    let now = time::now();
    bsys::sweep_objs_cap(&cap_dir, now + ocache::TMP_IDLE + 10, 20);
    assert(du::file_mtime(format("{}/.sweep", cap_dir.as_str()).as_str()) != 0, "sweep keeps .sweep");
    assert(du::file_mtime(format("{}/stale.tmp", cap_dir.as_str()).as_str()) == 0, "sweep removes stale .tmp");
    assert_eq(file_count(&cap_dir), 2);
}

// Pure-Super-C LZ4 block codec (`std::compress::lz4`): round-trips empty, short, repetitive, and
// incompressible buffers, compresses repetitive data, and rejects truncated or invalid streams.
@test
fn lz4_block_roundtrip_and_malformed_rejection() {
    let mut comp = Vector::<u8>::new();
    let mut dec = Vector::<u8>::new();
    let empty = Vector::<u8>::new();
    lz4::compress_block_into(&empty, &mut comp);
    assert_eq(comp.len(), 0);
    dec.truncate(0);
    assert(lz4::decompress_block_into(&comp, 0, &mut dec).is_ok(), "empty decodes");
    assert_eq(dec.len(), 0);

    // Short literal-only buffer.
    let mut short = Vector::<u8>::new();
    for b in [b'h', b'e', b'l', b'l', b'o'] {
        short.push(b);
    }
    comp.clear();
    dec.clear();
    lz4::compress_block_into(&short, &mut comp);
    assert(lz4::decompress_block_into(&comp, short.len(), &mut dec).is_ok(), "short decodes");
    assert_eq(dec.len(), short.len());
    for i in 0..short.len() {
        assert_eq(dec[i], short[i]);
    }

    // Repetitive buffer with long matches (> 15-byte literal and > 19-byte match lengths).
    let mut rep = Vector::<u8>::new();
    for i in 0..4096usize {
        rep.push((i % 13 * 17 + 5) as u8);
    }
    comp.clear();
    dec.clear();
    lz4::compress_block_into(&rep, &mut comp);
    assert(comp.len() * 4 < rep.len(), "repetitive data compresses >4x");
    assert(lz4::decompress_block_into(&comp, rep.len(), &mut dec).is_ok(), "repetitive decodes");
    assert_eq(dec.len(), rep.len());
    for i in 0..rep.len() {
        assert_eq(dec[i], rep[i]);
    }

    // Incompressible pseudo-random buffer.
    let mut rnd = Vector::<u8>::new();
    let mut x: u64 = 0x9E3779B97F4A7C15u64;
    for _ in 0..1024usize {
        x = x ^ x >> 12;
        x = x ^ x << 25;
        x = x ^ x >> 27;
        rnd.push((x.wrapping_mul(0x2545F4914F6CDD1Du64) >> 56) as u8);
    }
    comp.clear();
    dec.clear();
    lz4::compress_block_into(&rnd, &mut comp);
    assert(lz4::decompress_block_into(&comp, rnd.len(), &mut dec).is_ok(), "random decodes");
    assert_eq(dec.len(), rnd.len());
    for i in 0..rnd.len() {
        assert_eq(dec[i], rnd[i]);
    }

    // Malformed / truncated inputs fail cleanly.
    let mut bad = Vector::<u8>::new();
    bad.push(0x11u8); // 1 literal + match, truncated
    bad.push(b'a');
    dec.truncate(0);
    assert(lz4::decompress_block_into(&bad, 10, &mut dec).is_err(), "truncated match rejected");
    bad.push(0); // zero offset
    bad.push(0);
    dec.truncate(0);
    assert(lz4::decompress_block_into(&bad, 10, &mut dec).is_err(), "zero offset rejected");
    dec.truncate(0);
    assert(lz4::decompress_block_into(&comp, rnd.len() + 1, &mut dec).is_err(), "raw_len mismatch rejected");
}

// Stamped cache source hashes: `tuc_id()`, `prover_id()`, `codegen_id()`, and `prelude_id()` are
// always non-zero, and in a self-hosted compiler (`prover_id() != compiler_id()`) all four are
// stamped and distinct.
@test
fn source_hashes_are_stamped() {
    let tid = du::tuc_id();
    let pid = du::prover_id();
    let cid = du::codegen_id();
    let lid = du::prelude_id();
    let exe = du::compiler_id();
    assert(tid != 0, "tuc_id non-zero");
    assert(pid != 0, "prover_id non-zero");
    assert(cid != 0, "codegen_id non-zero");
    assert(lid != 0, "prelude_id non-zero");
    if pid != exe {
        assert(tid != exe, "compiler hash stamped");
        assert(cid != exe, "codegen hash stamped");
        assert(lid != exe, "prelude hash stamped");
        assert(tid != pid, "compiler and prover hashes distinct");
        assert(tid != cid, "compiler and codegen hashes distinct");
        assert(tid != lid, "compiler and prelude hashes distinct");
        assert(cid != lid, "codegen and prelude hashes distinct");
        assert(cid != pid, "codegen and prover hashes distinct");
        assert(lid != pid, "prelude and prover hashes distinct");
    }
}

// Relocatable bundled `prelude/` and `prove/` auto-discovery (`<std_root>/prelude`, `<std_root>/prove`):
// caches generated under one `std_root` hit cleanly when moved beside a copied `std`/`ffi` tree at a
// different path (with empty `SC_CACHE_DIR`), respect `SC_NO_CACHE=1`, and invalidate when `std/` changes.
@test
fn bundled_prelude_and_prove_relocate_across_std_roots() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let root = p.dir();
    let ta = format("{}/a", root);
    let tb = format("{}/b", root);
    du::mkdir_p(&ta);
    du::mkdir_p(&tb);
    cli::copy_std(&ta);
    cli::copy_std(&tb);
    p.mkfile(
        "seed.spc",
        "import string as ffi_string;\nfn main() i32 {\n    let _ = unsafe ffi_string::strnlen(\"a\\0\".ptr() as *const char, 2);\n    return 0;\n}\n",
    );
    p.mkfile(
        "app.spc",
        "import string as ffi_string;\nfn main() i32 {\n    let o: Option<i32> = Some(7);\n    let n = unsafe ffi_string::strnlen(\"abc\\0\".ptr() as *const char, 10) as i32;\n    return o.unwrap_or(0) - 7 + n - 3;\n}\n",
    );

    // 1. Seed `.prelude` and `.prove` under tree A (`a/sc/std`).
    let seed_env = format(
        "{}/seed_cache SC_PROVE_FULL_STD=std::option,std::result,std::range,std::box,std::error,string SC_STD_DIR={}/sc/std",
        root,
        ta.as_str(),
    );
    let r_seed = cli::superc_env_in(root, "SC_CACHE_DIR", &seed_env, "build seed.spc -o seed_bin");
    assert(r_seed.ok(), "seed build under tree A succeeds");
    assert(
        bsys::copy_tree(
            format("{}/seed_cache/.prelude", root).as_str(),
            format("{}/sc/prelude", tb.as_str()).as_str(),
            0,
        ),
        "copy bundled prelude beside tree B",
    );
    assert(
        bsys::copy_tree(format("{}/seed_cache/.prove", root).as_str(), format("{}/sc/prove", tb.as_str()).as_str(), 0),
        "copy bundled prove beside tree B",
    );

    // 2. Cold build under tree B (`b/sc/std`) with empty `SC_CACHE_DIR` hits both bundled caches
    // via `<std_root>/prelude` and `<std_root>/prove` auto-discovery without duplicating `.prelude`.
    let cold_env = format("{}/empty_cache SC_STD_DIR={}/sc/std SC_CEMIT_STATS=1", root, tb.as_str());
    let r_cold = cli::superc_env_in(root, "SC_CACHE_DIR", &cold_env, "build app.spc -o app_bin");
    assert(r_cold.ok(), "cold build against relocated bundled caches succeeds");
    assert(r_cold.out_has("prelude: hit (bundled)"), "relocated bundled prelude hits");
    let out_s = unsafe str::from_cstr(r_cold.out);
    let pk = out_s.find("prove: ");
    assert(pk >= 0, "prove stats printed");
    let rest = out_s.slice(pk as usize + 7, out_s.len());
    let sp1 = rest.find(" to prove, ");
    assert(sp1 > 0, "to-prove count present");
    let rest2 = rest.slice(sp1 as usize + 11, rest.len());
    let sp2 = rest2.find(" from the proof record,");
    assert(sp2 > 0, "from-record count present");
    let from_rec = rest2.slice(0, sp2 as usize).parse_i64().unwrap_or(0);
    assert(from_rec >= 5, "relocated bundled prove/<std_root> hits");
    let empty_pre = format("{}/empty_cache/.prelude", root);
    assert(!du::is_dir(&empty_pre) || file_count(&empty_pre) == 0, "bundled hit does not duplicate .prelude");
    let exe = format("{}/app_bin{}", root, unsafe str::from_cstr(cli::binext()));
    assert_eq(cli::exe_env_in(&exe, root, "SC_NONE", "1", "").exit, 0);

    // 3. `SC_NO_CACHE=1` disables bundled prelude too.
    let nocache_env = format("1 SC_CACHE_DIR={}/empty_cache SC_STD_DIR={}/sc/std SC_CEMIT_STATS=1", root, tb.as_str());
    let r_nc = cli::superc_env_in(root, "SC_NO_CACHE", &nocache_env, "build -fno-prove app.spc -o nc_bin");
    assert(r_nc.ok(), "SC_NO_CACHE build succeeds");
    assert(!r_nc.out_has("prelude: hit (bundled)"), "SC_NO_CACHE bypasses bundled prelude");

    // 4. Editing tree B's `std/` invalidates the bundled prelude image and picks up the change.
    p.mkfile("b/sc/std/zz_reloc_edit.spc", "pub fn zz_reloc_edit() i32 {\n    return 19;\n}\n");
    p.mkfile("app2.spc", "fn main() i32 {\n    return zz_reloc_edit();\n}\n");
    let r_ed = cli::superc_env_in(root, "SC_CACHE_DIR", &cold_env, "build -fno-prove app2.spc -o app2_bin");
    assert(r_ed.ok(), "build after std edit succeeds");
    assert(!r_ed.out_has("prelude: hit (bundled)"), "edited std rejects stale bundled prelude");
    let exe2 = format("{}/app2_bin{}", root, unsafe str::from_cstr(cli::binext()));
    assert_eq(cli::exe_env_in(&exe2, root, "SC_NONE", "1", "").exit, 19);
}
