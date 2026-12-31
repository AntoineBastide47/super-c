// Surgical workspace-image incremental rebuild (`.ws_image`, `.ws_objs`, `.ws_dirty`):
// fast-path hit, byte-for-byte identity vs cold build, edit-then-revert (`.ws_dirty`),
// same-module inline-body span refresh, post-fallback fast-path recovery, and soundness fallbacks
// (signature change, inline callee edit, new generic demand, contract violation, unused-item lint).
import tests::cli_harness as cli;
import std::platform::fs;

fn bin_path(root: str, dir: str) String {
    let mut s = String::new();
    s.format_into("{}/{}/debug/app{}", root, dir, unsafe str::from_cstr(cli::binext()));
    return s;
}

// Build `out` cold into the exact same output path (so debug OSO paths match) and verify the
// fast-path binary is byte-for-byte identical to a cold `SC_NO_CACHE=1 SC_NO_TU_CACHE=1` build.
fn assert_matches_cold(root: str) {
    let bin = bin_path(root, "out");
    let fast_bytes = cli::read_text(&bin);
    assert(fast_bytes.len() > 0, "fast binary exists");
    let out_dir = format("{}/out", root);
    let save_dir = format("{}/out_saved", root);
    let _ = fs::remove_all(&save_dir);
    assert(fs::rename(&out_dir, &save_dir).is_ok(), "move out aside");
    let cold = cli::superc_env_in(root, "SC_NO_CACHE", "1 SC_NO_TU_CACHE=1", "build --out-dir=out");
    assert(cold.ok(), "cold build succeeds");
    let cold_bytes = cli::read_text(&bin);
    let _ = fs::remove_all(&out_dir);
    assert(fs::rename(&save_dir, &out_dir).is_ok(), "restore out");
    assert(fast_bytes.equals(&cold_bytes), "fast-path binary is byte-for-byte identical to cold build");
}

fn run_app(root: str) cli::CliResult {
    let exe = bin_path(root, "out");
    return cli::exe_env_in(&exe, root, "SC_NONE", "1", "");
}

@test
fn ws_image_fast_path_hits_reverts_and_matches_cold_build() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let root = p.dir();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("helper.spc", "pub fn add_base(x: i32) i32 {\n    return x + 10;\n}\n");
    let worker_v1 = String::from_str(
        "import helper;\n\n@noinline\npub fn compute(x: i32) i32 {\n    let tag = banner();\n    println(\"{}\", tag);\n    return helper::add_base(x);\n}\n\nconst fn banner() str<'static> {\n    return \"tag:alpha\";\n}\n",
    );
    p.mkfile("worker.spc", &worker_v1);
    p.mkfile("main.spc", "import worker;\n\nfn main() i32 {\n    return worker::compute(5);\n}\n");

    // 1. Initial build saves `.ws_image` and `.ws_objs`.
    let r0 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_WS_TRACE=1", "build --out-dir=out");
    assert(r0.ok(), "initial build succeeds");
    let run0 = run_app(root);
    assert_eq(run0.exit, 15);
    assert(run0.out_has("tag:alpha"), "initial stdout matches");

    // 2. Multi-line body edit in `worker.spc` ABOVE `const fn banner()` shifts byte offsets of
    // `banner()`, testing both fast-path hit and same-module InlineStore span refresh.
    let worker_v2 = String::from_str(
        "import helper;\n\n@noinline\npub fn compute(x: i32) i32 {\n    let extra: i32 = 7;\n    let extra2: i32 = extra + 3;\n    let tag = banner();\n    println(\"{}\", tag);\n    return helper::add_base(x) + extra2;\n}\n\nconst fn banner() str<'static> {\n    return \"tag:alpha\";\n}\n",
    );
    p.mkfile("worker.spc", &worker_v2);
    let r1 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_WS_TRACE=1", "build --out-dir=out");
    assert(r1.ok(), "fast-path edit build succeeds");
    assert(r1.out_shows("fast-path total:"), "body-only edit hits ws_image fast path");
    let run1 = run_app(root);
    assert_eq(run1.exit, 25);
    assert(run1.out_has("tag:alpha"), "inlined const fn string stays exact after shift above it");
    assert_matches_cold(root);

    // 3. Revert `worker.spc` back to v1: `.ws_dirty` forces re-emission of `worker.spc` via fast path.
    p.mkfile("worker.spc", &worker_v1);
    let r2 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_WS_TRACE=1", "build --out-dir=out");
    assert(r2.ok(), "revert build succeeds");
    assert(r2.out_shows("fast-path total:"), "revert hits ws_image fast path via .ws_dirty");
    let run2 = run_app(root);
    assert_eq(run2.exit, 15);
    assert(run2.out_has("tag:alpha"), "reverted stdout matches");
    assert_matches_cold(root);
}

@test
fn ws_image_fallbacks_and_post_fallback_fast_path() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    let root = p.dir();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile(
        "util.spc",
        "pub fn tiny_inc(x: i32) i32\n    requires x >= 0 && x < 1000\n    ensures |r| r > 0 && r <= 1010\n{\n    return x + 1;\n}\n\npub fn id<T>(v: T) T {\n    return v;\n}\n\n@noinline\npub fn box_id<T>(v: T) T {\n    return v;\n}\n",
    );
    p.mkfile(
        "work.spc",
        "import util;\n\nfn priv_leaf() i32\n    ensures |r| r == 3\n{\n    return 3;\n}\n\n@noinline\npub fn checked(x: i32) i32\n    requires x >= 0 && x < 100\n    ensures |r| r > 0\n{\n    let a = util::id::<i32>(x);\n    if a < 0 || a >= 100 {\n        return 1;\n    }\n    return util::tiny_inc(a) + priv_leaf();\n}\n",
    );
    p.mkfile("main.spc", "import work;\n\n@noinline\nfn main() i32 {\n    return work::checked(4);\n}\n");

    // 0. Initial clean build saves `.ws_image`.
    let r0 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_WS_TRACE=1", "build --out-dir=out");
    assert(r0.ok(), "initial build succeeds");
    assert_eq(run_app(root).exit, 8);

    // 1. Signature change in `work.spc` (add a new `@noinline` function called from `checked`):
    // must fall back cleanly, run with new exit code, and save a fresh `.ws_image`.
    p.mkfile(
        "work.spc",
        "import util;\n\nfn priv_leaf() i32\n    ensures |r| r == 3\n{\n    return 3;\n}\n\n@noinline\nfn added_step(v: i32) i32\n    requires v >= 0 && v < 100\n    ensures |r| r >= 0 && r < 200\n{\n    return v + 10;\n}\n\n@noinline\npub fn checked(x: i32) i32\n    requires x >= 0 && x < 100\n    ensures |r| r > 0\n{\n    let a = util::id::<i32>(x);\n    if a < 0 || a >= 100 {\n        return 1;\n    }\n    return util::tiny_inc(a) + priv_leaf() + added_step(0);\n}\n",
    );
    let r1 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_WS_TRACE=1", "build --out-dir=out");
    assert(r1.ok(), "signature fallback succeeds");
    assert(!r1.out_has("fast-path total:"), "signature edit falls back to full build");
    assert_eq(run_app(root).exit, 18);

    // 2. Post-fallback body edit in `main.spc`: must hit fast path and match cold build!
    p.mkfile("main.spc", "import work;\n\n@noinline\nfn main() i32 {\n    return work::checked(5);\n}\n");
    let r2 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_WS_TRACE=1", "build --out-dir=out");
    assert(r2.ok(), "post-fallback body edit succeeds");
    assert(r2.out_shows("fast-path total:"), "post-fallback body edit hits ws_image fast path");
    assert_eq(run_app(root).exit, 19);
    assert_matches_cold(root);

    // 2b. Body edit in `work::added_step` (read by `main`'s proof): must bail at `gate1_prove_read`.
    p.mkfile(
        "work.spc",
        "import util;\n\nfn priv_leaf() i32\n    ensures |r| r == 3\n{\n    return 3;\n}\n\n@noinline\nfn added_step(v: i32) i32\n    requires v >= 0 && v < 100\n    ensures |r| r >= 0 && r < 200\n{\n    return v + 20;\n}\n\n@noinline\npub fn checked(x: i32) i32\n    requires x >= 0 && x < 100\n    ensures |r| r > 0\n{\n    let a = util::id::<i32>(x);\n    if a < 0 || a >= 100 {\n        return 1;\n    }\n    return util::tiny_inc(a) + priv_leaf() + added_step(0);\n}\n",
    );
    let r2b = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_WS_TRACE=1", "build --out-dir=out");
    assert(r2b.ok(), "prove-read callee edit succeeds");
    assert(r2b.out_shows("ws_fast bail: gate1_prove_read"), "prove-read callee edit bails at gate 1");
    assert_eq(run_app(root).exit, 29);

    // 3. Inline callee edit in `util.spc`: must bail (`gate1_inline_or_late`) and update caller.
    p.mkfile(
        "util.spc",
        "pub fn tiny_inc(x: i32) i32\n    requires x >= 0 && x < 1000\n    ensures |r| r > 0 && r <= 1010\n{\n    return x + 5;\n}\n\npub fn id<T>(v: T) T {\n    return v;\n}\n\n@noinline\npub fn box_id<T>(v: T) T {\n    return v;\n}\n",
    );
    let r3 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_WS_TRACE=1", "build --out-dir=out");
    assert(r3.ok(), "inline callee edit succeeds");
    assert(r3.out_shows("ws_fast bail: gate1_inline_or_late"), "inline callee edit bails at gate 1");
    assert_eq(run_app(root).exit, 33);

    // 4. New out-of-line generic demand (`box_id::<u64>`): must bail (`ext_new_demand`) and compile cleanly.
    p.mkfile(
        "work.spc",
        "import util;\n\nfn priv_leaf() i32\n    ensures |r| r == 3\n{\n    return 3;\n}\n\n@noinline\nfn added_step(v: i32) i32\n    requires v >= 0 && v < 100\n    ensures |r| r >= 0 && r < 200\n{\n    let big: u64 = util::box_id::<u64>(2);\n    let b = (big & 7) as i32;\n    return v + 20 + b;\n}\n\n@noinline\npub fn checked(x: i32) i32\n    requires x >= 0 && x < 100\n    ensures |r| r > 0\n{\n    let a = util::id::<i32>(x);\n    if a < 0 || a >= 100 {\n        return 1;\n    }\n    return util::tiny_inc(a) + priv_leaf() + added_step(0);\n}\n",
    );
    let r4 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_WS_TRACE=1", "build --out-dir=out");
    assert(r4.ok(), "new generic demand succeeds");
    assert(!r4.out_has("fast-path total:"), "new generic demand falls back");
    assert_eq(run_app(root).exit, 35);

    // 5. Contract violation on edited body (`ensures |r| r > 0` broken): must fail!
    p.mkfile(
        "work.spc",
        "import util;\n\nfn priv_leaf() i32\n    ensures |r| r == 3\n{\n    return 3;\n}\n\n@noinline\nfn added_step(v: i32) i32\n    requires v >= 0 && v < 100\n    ensures |r| r >= 0 && r < 200\n{\n    let big: u64 = util::box_id::<u64>(2);\n    let b = (big & 7) as i32;\n    return v + 20 + b;\n}\n\n@noinline\npub fn checked(x: i32) i32\n    requires x >= 0 && x < 100\n    ensures |r| r > 0\n{\n    let _ = util::id::<i32>(x);\n    let _ = util::tiny_inc(0) + priv_leaf() + added_step(0);\n    return 0;\n}\n",
    );
    let r5 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_WS_TRACE=1", "build --out-dir=out");
    assert(r5.exit != 0, "broken ensures contract fails under ws_image fast path");

    // 6. Drop last call to `priv_leaf()` so it becomes unused: must fall back and warn.
    p.mkfile(
        "work.spc",
        "import util;\n\nfn priv_leaf() i32\n    ensures |r| r == 3\n{\n    return 3;\n}\n\n@noinline\nfn added_step(v: i32) i32\n    requires v >= 0 && v < 100\n    ensures |r| r >= 0 && r < 200\n{\n    let big: u64 = util::box_id::<u64>(2);\n    let b = (big & 7) as i32;\n    return v + 20 + b;\n}\n\n@noinline\npub fn checked(x: i32) i32\n    requires x >= 0 && x < 100\n    ensures |r| r > 0\n{\n    let a = util::id::<i32>(x);\n    if a < 0 || a >= 100 {\n        return 1;\n    }\n    return util::tiny_inc(a) + added_step(0);\n}\n",
    );
    let r6 = cli::superc_env_in(root, "SC_CEMIT_STATS", "1 SC_WS_TRACE=1", "build --out-dir=out");
    assert(r6.ok(), "unused-function fallback succeeds");
    assert(r6.out_shows("unused function 'priv_leaf'"), "dropped reference reports unused function warning");
    assert_eq(run_app(root).exit, 32);
}
