// TCB auditing (`super-c audit [--std] [--json]`) and per-package trusted-code bans
// (`no-trusted-code` in build.toml and `--no-trusted-code=<pkg>`).
import tests::cli_harness as cli;

@test
fn audit_lists_trusted_sites_and_summarizes_std() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("vendor/helper/helper.spc", M"(pub unsafe fn raw_id(x: i32) i32 {
    return x;
}
)");
    p.mkfile(
        "main.spc",
        M"(import vendor::helper::helper as helper;

static mut COUNTER: i32 = 0;

@trusted
spec fn axiom(x: i32) bool
    ensures |r| r == true
;

@export("exported_add")
fn exported_add(x: i32) i32
    requires x >= 0
{
    return x + 1;
}

fn main() i32 {
    let v = unsafe helper::raw_id(1);
    unsafe {
        COUNTER = v;
    }
    return exported_add(unsafe COUNTER) - 2;
}
)",
    );
    let root = p.dir();
    let r = cli::superc_in(root, "audit");
    assert(r.ok(), "audit succeeds");
    assert(r.out_shows("static-mut [project] static mut COUNTER"), "reports static mut");
    assert(r.out_shows("trusted-attr [project] @trusted axiom"), "reports @trusted");
    assert(r.out_shows("export-requires [project] @export fn exported_add"), "reports @export requires");
    assert(r.out_shows("unsafe-expr [project] in main"), "reports unsafe expr");
    assert(r.out_shows("unsafe-block [project] in main"), "reports unsafe block");
    assert(r.out_shows("unsafe-fn [helper] unsafe fn raw_id"), "reports vendor unsafe fn");
    assert(r.out_shows("omitted; pass --std to list"), "summarizes std/ffi by default");

    // `--std` includes std/ffi entries directly.
    let rs = cli::superc_in(root, "audit --std");
    assert(rs.ok(), "audit --std succeeds");
    assert(rs.out_has("[std]"), "audit --std lists std sites");
    assert(!rs.out_has("omitted; pass --std"), "audit --std does not omit std");

    // `--json` produces structured JSON with schema_version and summary.
    let rj = cli::superc_in(root, "audit --json");
    assert(rj.ok(), "audit --json succeeds");
    assert(rj.out_has("\"schema_version\":1"), "json schema version");
    assert(rj.out_has("\"include_std\":false"), "json include_std flag");
    assert(rj.out_has("\"kind\":\"unsafe-fn\",\"package\":\"helper\""), "json vendor entry");
    assert(rj.out_has("\"kind\":\"static-mut\",\"package\":\"project\""), "json project entry");
}

@test
fn no_trusted_code_manifest_and_cli_bans_vendor() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("vendor/clean/clean.spc", "pub fn inc(x: i32) i32 {\n    return x + 1;\n}\n");
    p.mkfile(
        "vendor/risky/risky.spc",
        "pub fn peek(x: &i32) i32 {\n    let p = x as *const i32;\n    return unsafe *p;\n}\n",
    );
    p.mkfile(
        "main.spc",
        M"(import vendor::clean::clean as clean;
import vendor::risky::risky as risky;

fn main() i32 {
    let x = clean::inc(41);
    return risky::peek(&x) - 42;
}
)",
    );
    let root = p.dir();
    // Without ban, build succeeds.
    let ok_build = cli::superc_in(root, "build");
    assert(ok_build.ok(), "unbanned build succeeds");

    // Banning clean package still succeeds.
    let ok_clean = cli::superc_in(root, "build --no-trusted-code=clean");
    assert(ok_clean.ok(), "clean vendor passes --no-trusted-code");

    // Banning risky package via CLI fails both build and lint.
    let bad_cli = cli::superc_in(root, "build --no-trusted-code=risky");
    assert_eq(bad_cli.exit, 1);
    assert(bad_cli.out_has("forbids trusted code"), "CLI ban diagnostic");
    assert(bad_cli.out_has("unsafe-expr"), "CLI ban names construct");

    let bad_star = cli::superc_in(root, "lint --no-trusted-code=*");
    assert_eq(bad_star.exit, 1);
    assert(bad_star.out_has("forbids trusted code"), "wildcard ban fails lint");

    // Banning via build.toml fails build even without CLI flag.
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\nno-trusted-code = [\"risky\"]\n");
    let bad_man = cli::superc_in(root, "build");
    assert_eq(bad_man.exit, 1);
    assert(bad_man.out_has("package 'risky' forbids trusted code"), "manifest ban diagnostic");
}

@test
fn audit_and_lint_jobs_flag_matches_serial() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"src/main.spc\"\n");
    p.mkfile("src/a.spc", "pub unsafe fn f_a(x: i32) i32 {\n    return x + 1;\n}\n");
    p.mkfile("src/b.spc", "pub unsafe fn f_b(x: i32) i32 {\n    return x + 2;\n}\n");
    p.mkfile("src/c.spc", "static mut G_C: i32 = 0;\npub fn f_c() i32 {\n    return unsafe G_C;\n}\n");
    p.mkfile(
        "src/main.spc",
        M"(import a;
import b;
import c;

fn main() i32 {
    return unsafe a::f_a(0) + unsafe b::f_b(0) + c::f_c();
}
)",
    );
    let root = p.dir();
    let a1 = cli::superc_in(root, "audit --json --jobs=1");
    let a4 = cli::superc_env_in(root, "SC_JOBSERVER", "none", "audit --json --jobs=4");
    assert(a1.ok(), "audit --jobs=1 succeeds");
    assert(a4.ok(), "audit --jobs=4 succeeds");
    assert(a1.text() == a4.text(), "audit --jobs=4 matches --jobs=1 output");
    assert_eq(cli::superc_in(root, "audit --jobs=0").exit, 1);

    let l1 = cli::superc_in(root, "lint --jobs=1");
    let l4 = cli::superc_env_in(root, "SC_JOBSERVER", "none", "lint --jobs=4");
    assert(l1.ok(), "lint --jobs=1 succeeds");
    assert(l4.ok(), "lint --jobs=4 succeeds");
    assert(l1.text() == l4.text(), "lint --jobs=4 matches --jobs=1 output");
    assert_eq(cli::superc_in(root, "lint --jobs=0").exit, 1);
}
