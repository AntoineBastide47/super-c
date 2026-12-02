// The tools of the vector math classes (`tools/simd_math`): the coefficient generator reproduces the
// committed coefficients, and the reduced accuracy check holds. Their results do not depend on the
// vector lowering (`tests/simd/simd_math_test.spc` checks that every lowering gives the same bits), so
// this file's path names no `simd_`: CI's per-level `--filter=simd_` runs skip it.
import tests::cli_harness as cli;
import std::platform::fs;

// The repository root: the test's working directory.
fn repo_root() String {
    let real = fs::realpath(".");
    assert(real.is_ok(), "the working directory resolves");
    return real.unwrap();
}

// Build both `tools/simd_math` binaries once in one scratch project (sharing release objects and cache,
// without `bench.spc`), then verify exact coefficient reproduction and the reduced accuracy check.
@test(timeout = 300)
fn vector_math_tools_reproduce_coefficients_and_pass_accuracy() {
    if cli::on_wasm() {
        return;
    }
    let root = repo_root();
    let p = cli::proj_new();
    p.mkfile(
        "build.toml",
        "bin = \"simd-math-gen\"\nroot = \"gen.spc\"\n\n[bin.simd-math-check]\nroot = \"check.spc\"\n",
    );
    for f in ["gen.spc", "check.spc", "real.spc", "ref.spc", "remez.spc"] {
        let mut src = String::from_str(&root);
        src.format_into("/tools/simd_math/{}", f);
        assert(p.copyfile(f, &src), "the tool's source copies");
    }
    // One release build produces both binaries; the compiler runs under the suite's leak check.
    let build = cli::superc_in(p.dir(), "release");
    assert(build.ok(), "the tools build");
    let ext = unsafe str::from_cstr(cli::binext());
    let gen_exe = format("{}/simd-math-gen{}", p.dir(), ext);
    let check_exe = format("{}/build/release-bin-simd-math-check/simd-math-check{}", p.dir(), ext);

    let mut out = String::from_str(p.dir());
    out.push_str("/out");
    let _ = fs::mkdir_all(&out);
    let mut gargs = String::from_str("--jobs=1 ");
    gargs.push_str(&out);
    // The standalone tools leave the parallel runtime up at exit, so SC_LEAK_CHECK is disabled on the tools.
    let gr = cli::exe_env_in(&gen_exe, p.dir(), "SC_LEAK_CHECK", "0", &gargs);
    assert(gr.ok(), "the generator runs");
    for f in ["coeffs_f32.spc", "coeffs_f64.spc"] {
        let mut a = out.clone();
        a.format_into("/{}", f);
        let mut b = root.clone();
        b.format_into("/std/simd/math/{}", f);
        let ta = cli::read_text(&a);
        let tb = cli::read_text(&b);
        assert(ta.len() > 0, "the generator writes the coefficients");
        assert(ta.equals(&tb), "the generator reproduces the committed coefficients");
    }

    // Single worker inside the parallel test runner; every special value plus 10k samples per lane type.
    let cr = cli::exe_env_in(&check_exe, p.dir(), "SC_LEAK_CHECK", "0", "--jobs=1 --n=10000 --sample32=10000");
    assert(cr.ok(), "a result is over its class bound or a special value is wrong");
}
