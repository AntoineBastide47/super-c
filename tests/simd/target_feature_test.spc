// CPU features and the attributes over them: the feature table and its std mirror, `--target-feature`
// and `target-features`, `@target_feature`, `@value` register types, the memory annotations of
// foreign functions, and the checks of `@simd_impl` entries and the backend table.
import ir::cpu_features as cf;
import ir::core as ir;
import build_system::build as bsys;
import build_system::manifest as mf;
import std::cpu;
import std::simd;
import target::table as tgt;
import tests::harness as h;
import tests::cli_harness as cli;
import string as cstring;
import driver_shim as shim;

// The std enums follow the compiler's tables, name and discriminant: a mismatch fails the build of
// the test suite.
const fn features_match() bool {
    let ti = Reflect::type_info::<cpu::Feature>();
    if ti.variants.len != cf::FEATURE_COUNT {
        return false;
    }
    for i in 0..cf::FEATURE_COUNT {
        let v = ti.variants.get(i);
        if v.name != cf::row(i).variant || v.tag != i as i32 {
            return false;
        }
    }
    return true;
}

const fn ops_match() bool {
    let ti = Reflect::type_info::<simd::Op>();
    if ti.variants.len != ir::OP_COUNT as usize {
        return false;
    }
    for i in 0..ir::OP_COUNT {
        let v = ti.variants.get(i as usize);
        if v.name != ir::op_variant(i).as_str() || v.tag != i as i32 {
            return false;
        }
    }
    return true;
}

static_assert(features_match(), "std::cpu::Feature follows the compiler's feature table");
static_assert(ops_match(), "std::simd::Op follows the compiler's operation table");

// `+name` and a bare name enable, `-name` disables, in order; the closure adds what a feature
// implies; a name of another instruction set or an unknown one is an error listing the valid names.
@test
fn feature_lists_apply_in_order_and_close() {
    let base = tgt::baseline(3, 2);
    let mut s = cf::CpuFeatureSet { w: [0, 0] };
    let mut err = String::new();
    assert(cf::has(base, cf::F_SIMD128) && !cf::has(base, cf::F_RELAXED_SIMD), "wasm32's baseline is simd128");
    assert(cf::apply("+relaxed-simd", 3, 2, true, &mut s, &mut err), "a known name");
    assert(!cf::has(s, cf::F_SIMD128) && cf::has(cf::close(s), cf::F_SIMD128), "relaxed-simd implies simd128");
    assert(cf::apply("simd128,-relaxed-simd", 3, 2, true, &mut s, &mut err), "in order");
    assert(cf::has(s, cf::F_SIMD128) && !cf::has(s, cf::F_RELAXED_SIMD), "the later item wins");
    assert(!cf::apply("+relaxed-simd,-simd128", 3, 2, true, &mut s, &mut err), "a baseline feature");
    assert_eq(err.as_str(), "target feature 'simd128' is part of every wasm32 build");
    err.clear();
    assert(!cf::apply("+simd128,+neon", 3, 2, true, &mut s, &mut err), "another instruction set's feature");
    assert_eq(
        err.as_str(),
        "no target feature 'neon' for wasm32; the wasm32 features are: simd128, relaxed-simd, atomics",
    );
    err.clear();
    assert(!cf::apply("+bogus", 3, 2, true, &mut s, &mut err), "an unknown feature");
    assert_eq(
        err.as_str(),
        "unknown target feature 'bogus' for wasm32; the wasm32 features are: simd128, relaxed-simd, atomics",
    );
    assert(cf::has(tgt::baseline(2, 0), 2) && cf::has(tgt::baseline(2, 1), 3), "sse2 and neon are the baselines");
    err.clear();
    assert(!cf::apply("-sse2", 2, 0, true, &mut s, &mut err), "a baseline feature stays");
    assert_eq(err.as_str(), "target feature 'sse2' is part of every x86_64 build");
    // A lenient list (build.toml) skips another instruction set's features; an unknown name fails.
    let mut h = tgt::baseline(2, 1);
    assert(cf::apply("+simd128", 2, 1, false, &mut h, &mut err) && h.w[0] == tgt::baseline(2, 1).w[0], "skipped");
    err.clear();
    assert(!cf::apply("+simd128", 2, -1, true, &mut h, &mut err), "an unknown instruction set");
    assert_eq(err.as_str(), "no target feature 'simd128' for this instruction set; it has none");
}

// The aarch64 baselines per platform, and the one C flag of the features beyond them: Apple platforms
// name their default CPU, the others `armv8-a`; a platform's baseline feature stays.
@test
fn aarch64_baselines_and_c_flags() {
    let mac = tgt::baseline(1, 1);
    let lin = tgt::baseline(2, 1);
    let ios = tgt::baseline(4, 1);
    assert(
        cf::count(lin) == 1 && cf::count(ios) == 4 && cf::count(mac) == 12,
        "neon; aes, pmull, sha2; fp16 dotprod rdm sha3 sha512 crc lse rcpc",
    );
    assert(tgt::baseline(0, 1).w[0] == lin.w[0] && tgt::baseline(5, 1).w[0] == lin.w[0], "Windows and Android: neon");
    let mut f = String::new();
    cf::push_c_flags(mac, 1, 1, &mut f);
    cf::push_c_flags(lin, 2, 1, &mut f);
    cf::push_c_flags(ios, 4, 1, &mut f);
    assert_eq(f.as_str(), "");
    let mut s = lin;
    let mut err = String::new();
    assert(cf::apply("+dotprod,+i8mm,+rdm,+sve2", 2, 1, true, &mut s, &mut err), "optional features");
    cf::push_c_flags(cf::close(s), 2, 1, &mut f);
    assert_eq(f.as_str(), " -march=armv8.2-a+fp16+dotprod+i8mm+sve+sve2");
    f.clear();
    cf::push_c_flags(cf::close(cf::join(mac, s)), 1, 1, &mut f);
    assert_eq(f.as_str(), " -mcpu=apple-m1+i8mm+sve+sve2");
    f.clear();
    cf::push_c_flags(cf::with(ios, cf::F_DOTPROD), 4, 1, &mut f);
    assert_eq(f.as_str(), " -march=armv8.2-a+dotprod+aes+sha2");
    f.clear();
    cf::push_c_flags(cf::close(cf::with(cf::with(lin, 6), 9)), 2, 1, &mut f);
    assert_eq(f.as_str(), " -march=armv8.1-a+aes");
    // An Armv8.2-A feature implies the Armv8.1-A ones its flag brings; `sha3` implies `sha2`.
    let d = cf::close(cf::with(lin, cf::F_DOTPROD));
    assert(cf::has(d, 6) && cf::has(d, 12) && cf::has(d, 13), "dotprod: rdm, crc, lse");
    f.clear();
    cf::push_c_flags(cf::close(cf::with(lin, 11)), 2, 1, &mut f);
    assert_eq(f.as_str(), " -march=armv8.2-a+sha2+sha3");
    // FEAT_SHA512 and FEAT_SHA3 share `+sha3`, FEAT_PMULL and FEAT_AES `+aes`: each flag once.
    let both = cf::close(cf::with(cf::with(lin, cf::find("sha512", 1) as usize), cf::find("pmull", 1) as usize));
    f.clear();
    cf::push_c_flags(both, 2, 1, &mut f);
    assert_eq(f.as_str(), " -march=armv8.2-a+aes+sha2+sha3");
    f.clear();
    cf::push_target_attr(both, lin, 2, &mut f);
    assert(f.as_str().find("+aes+sha2+sha3") >= 0 && f.as_str().find("+sha3+") < 0, f.as_str());
    let mut a = tgt::baseline(1, 1);
    assert(!cf::apply("+sve", 1, 1, true, &mut a, &mut err), "no Apple core has SVE");
    assert_eq(err.as_str(), "target feature 'sve' exists on no macos machine");
    err.clear();
    let mut m = mac;
    assert(!cf::apply("-dotprod", 1, 1, true, &mut m, &mut err), "a macOS baseline feature");
    assert_eq(err.as_str(), "target feature 'dotprod' is part of every aarch64 build for macos");
    assert(
        cf::apply("+dotprod,-dotprod", 2, 1, true, &mut s, &mut err) && !cf::has(s, cf::F_DOTPROD),
        "optional on Linux",
    );
    // The host C compiler takes the flag.
    let p = cli::proj_new();
    p.mkfile("main.spc", "fn main() i32 {\n    return 0;\n}\n");
    if unsafe shim::sc_host_arch() == 1 {
        assert(p.compile_flags("--target-feature=+i8mm,+bf16", "main.spc").ok(), "the C flag builds");
    }
}

// The x86_64 rows: the platform baselines, the psABI levels (`--target-cpu`) and their implications,
// and the flags: `-march=` the largest level the set holds (`x86-64` at least, so the C compiler's own
// default never decides), then each other feature's flag.
@test
fn x86_levels_and_c_flags() {
    let lin = tgt::baseline(2, 0);
    assert(
        cf::count(lin) == 1 && cf::count(tgt::baseline(1, 0)) == 5 && cf::count(tgt::baseline(4, 0)) == 5 && cf::count(
            tgt::baseline(5, 0),
        ) == 7,
        "sse2; core2; core2; the Android ABI",
    );
    let cases: [[str; 3]; 12] = [
        ["", "2", " -march=x86-64"],
        ["", "1", " -march=x86-64 -msse3 -mssse3 -mcx16 -msahf"],
        ["", "5", " -march=x86-64 -msse3 -mssse3 -msse4.1 -msse4.2 -mpopcnt -mcx16"],
        ["x86-64-v3", "2", " -march=x86-64-v3"],
        ["x86-64-v2+", "2", " -march=x86-64-v2 -maes -mpclmul"],
        ["x86-64-v3+", "2", " -march=x86-64-v3 -maes -mpclmul"],
        [
            "x86-64-v4+",
            "2",
            " -march=x86-64-v4 -mavx512vbmi -mavx512vbmi2 -mavx512bitalg -mavx512vpopcntdq -mavx512vnni -mgfni -mvaes -mvpclmulqdq -maes -mpclmul -mavx512ifma",
        ],
        ["x86-64-v2,+avx2", "2", " -march=x86-64-v2 -mavx -mavx2"],
        ["x86-64-v4,+avx512vnni", "2", " -march=x86-64-v4 -mavx512vnni"],
        [
            "+avx512f",
            "2",
            " -march=x86-64 -msse3 -mssse3 -msse4.1 -msse4.2 -mpopcnt -mavx -mavx2 -mfma -mf16c -mavx512f",
        ],
        ["x86-64-v2", "1", " -march=x86-64-v2"],
        ["+avx2", "5", " -march=x86-64 -msse3 -mssse3 -msse4.1 -msse4.2 -mpopcnt -mcx16 -mavx -mavx2"],
    ];
    for c in cases {
        let t = (c[1].byte_at(0) - b'0') as i32;
        let mut s = tgt::baseline(t, 0);
        let mut err = String::new();
        assert(cf::apply(c[0], t, 0, true, &mut s, &mut err), c[0]);
        let mut f = String::new();
        cf::push_c_flags(cf::close(s), t, 0, &mut f);
        assert_eq(f.as_str(), c[2]);
    }
    let ten = cf::close(cf::with(lin, 47));
    assert(cf::has(ten, 35) && cf::has(ten, 41) && !cf::has(ten, 48), "avx10.1: x86-64-v4 and fp16, not avx10.2");
    let mut s = lin;
    let mut err = String::new();
    assert(!cf::apply("x86-64-v9", 2, 0, true, &mut s, &mut err), "an unknown level");
    assert_eq(
        err.as_str(),
        "unknown target CPU 'x86-64-v9'; valid values are: native, x86-64, x86-64-v2, x86-64-v2+, x86-64-v3, x86-64-v3+, x86-64-v4, x86-64-v4+",
    );
    let mut a = tgt::baseline(2, 1);
    assert(cf::apply("x86-64-v3", 2, 1, false, &mut a, &mut err) && cf::count(a) == 1, "a lenient list skips it");
    assert(cf::apply("aes", 2, 0, true, &mut s, &mut err) && cf::has(s, 45), "x86 aes");
    assert(cf::apply("aes", 2, 1, true, &mut a, &mut err) && cf::has(a, 9), "aarch64 aes");
    let p = cli::proj_new();
    p.mkfile("main.spc", "fn main() i32 {\n    return 0;\n}\n");
    if unsafe shim::sc_host_arch() == 0 {
        assert(p.compile_flags("--target-cpu=x86-64-v3", "main.spc").ok(), "the level's flag builds");
    }
}

// `target-features` in the build section and in a profile, which replaces it; the command line's
// list applies last; a bad name in either is an error before anything builds.
@test
fn manifest_and_command_line_features() {
    let (mo, _e) = mf::parse_check(
        "bin = \"app\"\nroot = \"main.spc\"\ntarget-features = [\"simd128\"]\n[profile.none]\ntarget-features = []\n[profile.relaxed]\ntarget-features = [\"+relaxed-simd\"]\n",
        "",
        false,
    );
    let mut m = mo.unwrap();
    m.arch = 2;
    assert(bsys::check_features(&m, ""), "valid lists");
    let simd = bsys::features_for(&m, "debug", "");
    assert(cf::has(simd, cf::F_SIMD128) && !cf::has(simd, cf::F_RELAXED_SIMD), "the build's list");
    assert(cf::is_empty(bsys::features_for(&m, "none", "")), "a profile's empty list replaces it");
    let rel = bsys::features_for(&m, "relaxed", "");
    assert(cf::has(rel, cf::F_SIMD128) && cf::has(rel, cf::F_RELAXED_SIMD), "a profile's own list, closed");
    assert(cf::is_empty(bsys::features_for(&m, "debug", "-simd128")), "the command line applies last");
    assert(!bsys::check_features(&m, "+neon"), "the command line's names are checked");
    let p = cli::proj_new();
    p.mkfile("main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let r = p.compile_flags("--target=wasm --target-feature=+simd128,+avx3", "main.spc");
    assert(
        !r.ok() && r.out_has(
            "unknown target feature 'avx3' for wasm32; the wasm32 features are: simd128, relaxed-simd, atomics",
        ),
        "the CLI error",
    );
    // A manifest list names features of every instruction set it builds for: another's apply to
    // another build; an unknown name is an error.
    m.arch = 0;
    assert(bsys::check_features(&m, ""), "a native build of a project with a wasm32 list");
    assert(bsys::features_for(&m, "relaxed", "").w[0] == tgt::baseline(m.target, 0).w[0], "the baseline alone");
    p.mkfile(
        "build.toml",
        "bin = \"app\"\nroot = \"main.spc\"\n[profile.web]\ntarget-features = [\"sse2\", \"bogus\"]\n",
    );
    let root = p.dir();
    let b = cli::superc_env_in(root, "SC_NONE", "", "build --target=wasm");
    assert(!b.ok() && b.out_has("unknown target feature 'bogus' for wasm32"), "the manifest's names are checked");
}

// `@target_feature` takes a list of `cpu::Feature`; a misspelled variant is an error at the argument,
// another type a type error, and every feature must belong to an instruction set the function's
// `@arch` gate allows.
@test
fn target_feature_arguments_are_checked() {
    h::expect_err_msg(
        "a misspelled feature",
        "@arch(x86_64 | aarch64)\n@target_feature([Feature::Neonn])\nfn f() {}\nfn main() i32 {\n    return 0;\n}\n",
        "no variant, method, or constant 'Neonn'",
    );
    h::expect_err_msg(
        "another enum",
        "@arch(x86_64 | aarch64)\n@target_feature([Op::Add])\nfn f() {}\nfn main() i32 {\n    return 0;\n}\n",
        "expected a nonempty list of 'cpu::Feature' values",
    );
    h::expect_err_msg(
        "no list",
        "@arch(x86_64 | aarch64)\n@target_feature(Feature::Sse2)\nfn f() {}\nfn main() i32 {\n    return 0;\n}\n",
        "expected a nonempty list of 'cpu::Feature' values",
    );
    h::expect_err_msg(
        "no gate",
        "@target_feature([Feature::Sse2])\nfn f() {}\nfn main() i32 {\n    return 0;\n}\n",
        "feature 'sse2' belongs to x86_64: the function needs '@arch(x86_64)'",
    );
    h::expect_err_msg(
        "another instruction set",
        "@arch(x86_64 | aarch64)\n@target_feature([Feature::Simd128])\nfn f() {}\nfn main() i32 {\n    return 0;\n}\n",
        "feature 'simd128' belongs to wasm32: the function needs '@arch(wasm32)'",
    );
    // An item the build filter removes reports its gate as one it keeps does.
    let gated = h::compile(
        "@arch(wasm32)\n@target_feature([cpu::Feature::Sse2])\nfn f() {}\nfn main() i32 {\n    return 0;\n}\n",
        h::STAGE_PARSE,
    );
    assert(gated.msg_has("feature 'sse2' belongs to x86_64: the function needs '@arch(x86_64)'"), "a gated-out item");
    h::expect_ok(
        "a trailing comma",
        "@arch(x86_64)\n@target_feature([Feature::Sse2],)\nfn f() {}\n@arch(aarch64)\n@target_feature([Feature::Neon],)\nfn f() {}\nfn main() i32 {\n    return 0;\n}\n",
    );
    let c = h::compile(
        "extern \"C\" {\n    @value((16, 16))\n    pub type reg_t;\n}\nfn main() i32 {\n    return 0;\n}\n",
        h::STAGE_PARSE,
    );
    assert(c.msg_has("attribute '@value' takes 2 arguments"), "a tuple is one argument");
    h::expect_err_msg(
        "two arguments",
        "@arch(x86_64)\n@target_feature([Feature::Sse2], 1)\nfn f() {}\nfn main() i32 {\n    return 0;\n}\n",
        "attribute '@target_feature' takes 1 argument",
    );
    h::expect_ok(
        "the baseline",
        "@arch(x86_64)\n@target_feature([Feature::Sse2])\nfn f() i32 {\n    return 1;\n}\n@arch(aarch64)\n@target_feature([Feature::Neon])\nfn f() i32 {\n    return 1;\n}\nfn main() i32 {\n    return f() - 1;\n}\n",
    );
}

// A call of a function that needs features the build lacks, or a pointer to one, is an error naming
// the flag; a function that needs them itself may call it; a build with the features compiles.
@test
fn target_feature_calls_need_the_build_features() {
    let src = "import std::cpu;\n@arch(wasm32)\n@target_feature([cpu::Feature::RelaxedSimd])\nfn relaxed_madd() i32 {\n    return 1;\n}\n@arch(wasm32)\n@target_feature([cpu::Feature::RelaxedSimd])\nfn inner() i32 {\n    return relaxed_madd();\n}\nfn main() i32 {\n    let f = inner;\n    return relaxed_madd() + f() - 2;\n}\n";
    let p = cli::proj_new();
    p.mkfile("main.spc", src);
    let r = p.compile_flags("--target=wasm --target-feature=+simd128", "main.spc");
    assert(!r.ok(), "the build lacks relaxed-simd");
    assert(
        r.out_has("`relaxed_madd` needs `+relaxed-simd` (`--target-feature=+relaxed-simd`)"),
        "the call names the flag",
    );
    assert(r.out_has("`inner` needs `+relaxed-simd`"), "a pointer to it too");
    assert(!r.out_has("main.spc:10:"), "a function that needs the feature calls it");
    // The value use and the direct call, not the call through the value.
    let o = unsafe str::from_cstr(r.out);
    let mut errs: usize = 0;
    let mut at: isize = o.find("needs `+relaxed-simd`");
    while at >= 0 {
        errs += 1;
        let rest = o.slice(at as usize + 1, o.len());
        let nx = rest.find("needs `+relaxed-simd`");
        at = if nx < 0 {
            -1
        } else {
            at + 1 + nx
        };
    }
    assert(errs == 2, "one error per use");
    assert(p.compile_flags("--target=wasm --target-feature=+relaxed-simd", "main.spc").ok(), "with the feature");
}

// `@value(size, align)` gives an opaque extern type a layout: it is Copy, sizeof and alignof read
// it, and as a field, an element, a static, a pointer target or a generic argument it is an error.
@test
fn register_types_have_a_layout_and_no_storage() {
    let decl = "extern \"C\" {\n    @value(32, 16)\n    pub type reg_t;\n    fn make() reg_t;\n}\n";
    let mut ok = String::from_str(decl);
    ok.push_str(
        "static_assert(sizeof(reg_t) == 32 && alignof(reg_t) == 16, \"layout\");\nfn pass(r: reg_t) reg_t {\n    let a = r;\n    let b = r;\n    return a;\n}\nfn main() i32 {\n    return 0;\n}\n",
    );
    h::expect_ok("a local, a parameter, a result, copied", &ok);
    let bad: [str; 6] = [
        "struct S {\n    r: reg_t,\n}\n",
        "fn f(a: [reg_t; 2]) {}\n",
        "fn f(a: []reg_t) {}\n",
        "extern \"C\" {\n    static mut R: reg_t;\n}\n",
        "fn f(p: *const reg_t) {}\n",
        "fn f(v: Vector<reg_t>) {}\n",
    ];
    for b in bad {
        let mut s = String::from_str(decl);
        s.push_str(b);
        s.push_str("fn main() i32 {\n    return 0;\n}\n");
        h::expect_err_msg(b, &s, "`reg_t` is a register type; store it through `Simd<T, N>`");
    }
    h::expect_err_msg(
        "an alignment that does not divide the size",
        "extern \"C\" {\n    @value(24, 16)\n    pub type reg_t;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "'@value' needs a nonzero size that is a multiple of the alignment",
    );
    h::expect_err_msg(
        "outside an extern block",
        "@value(16, 16)\ntype reg_t = i32;\nfn main() i32 {\n    return 0;\n}\n",
        "'@value' may only be applied to an opaque type ('type T;') in an 'extern \"C\"' block",
    );
}

// `@reads` and `@writes` name a raw pointer parameter (`*mut` for a write) and a byte count, a
// constant or an expression over the function's parameters; only in an extern block.
@test
fn memory_annotations_are_checked() {
    let cases: [[str; 2]; 5] = [
        ["    @reads(q, 16)\n    fn f(p: *const void);\n", "cannot find value 'q'"],
        ["    @reads(n, 16)\n    fn f(n: usize);\n", "parameter 'n' of '@reads' must be a raw pointer"],
        ["    @writes(p, 16)\n    fn f(p: *const void);\n", "parameter 'p' of '@writes' must be a '*mut' pointer"],
        [
            "    @reads(p, n)\n    fn f(p: *const void, n: i32);\n",
            "the byte count is a 'usize' constant or an expression over the function's other 'usize' parameters",
        ],
        ["    @reads(p)\n    fn f(p: *const void);\n", "attribute '@reads' takes 2 arguments"],
    ];
    for c in cases {
        let mut s = String::from_str("extern \"C\" {\n");
        s.push_str(c[0]);
        s.push_str("}\nfn main() i32 {\n    return 0;\n}\n");
        if c[1].starts_with("attribute") {
            let pr = h::compile(&s, h::STAGE_PARSE);
            assert(!pr.ok() && pr.msg_has(c[1]), c[1]);
        } else if c[1].starts_with("cannot") {
            h::expect_resolve_err_msg(c[1], &s, c[1]);
        } else {
            h::expect_err_msg(c[1], &s, c[1]);
        }
    }
    h::expect_ok(
        "constant and parameter counts",
        "extern \"C\" {\n    @reads(p, 16)\n    fn f(p: *const void);\n    @writes(d, n * 4 + 1)\n    fn g(d: *mut void, n: usize);\n    @lane_access\n    fn h(p: *mut void);\n}\nfn main() i32 {\n    return 0;\n}\n",
    );
    // A global named like the parameter is no parameter.
    h::expect_err_msg(
        "a global",
        "const q: usize = 1;\nextern \"C\" {\n    @reads(q, 16)\n    fn f(p: *const void);\n}\nfn main() i32 {\n    return 0;\n}\n",
        "'q' is not a parameter of this function",
    );
    let c = h::compile("@reads(p, 16)\nfn f(p: *const void) {}\nfn main() i32 {\n    return 0;\n}\n", h::STAGE_PARSE);
    assert(
        c.msg_has("'@reads' may only be applied to a function in an 'extern \"C\"' block or an '@intrinsic' function"),
        "outside an extern block",
    );
    // The annotations have no code effect: the C of a program that calls the function is the same
    // without them.
    let with = "extern \"C\" {\n    @reads(p, 4)\n    fn probe(p: *const void) i32;\n}\nfn main() i32 {\n    let x: i32 = 7;\n    return unsafe probe(&x as *const i32 as *const void);\n}\n";
    let without = "extern \"C\" {\n    fn probe(p: *const void) i32;\n}\nfn main() i32 {\n    let x: i32 = 7;\n    return unsafe probe(&x as *const i32 as *const void);\n}\n";
    let cw = h::compile_c_user(with);
    let co = h::compile_c_user(without);
    assert(cw.ok() && co.ok() && unsafe cstring::strcmp(cw.code, co.code) == 0, "the same C");
}

// `@simd_impl` is reserved for std; there it takes an operation and a feature list of the entry's
// instruction set, never relaxed SIMD, a signature of the operation's shape, and one entry per key.
@test
fn simd_impl_entries_are_checked() {
    h::expect_err_msg(
        "outside std",
        "@arch(x86_64)\n@simd_impl(Op::Add, [Feature::Sse2])\nfn add(a: f32x4, b: f32x4) f32x4 {\n    return a;\n}\n@arch(aarch64)\n@simd_impl(Op::Add, [Feature::Neon])\nfn add(a: f32x4, b: f32x4) f32x4 {\n    return a;\n}\nfn main() i32 {\n    return 0;\n}\n",
        "'@simd_impl' is reserved for the standard library",
    );
    let cases: [[str; 3]; 7] = [
        [
            "Add",
            "a: f32x4",
            "a '@simd_impl(simd::Op::Add, ..)' entry has the signature `fn(Simd<T, N>, Simd<T, N>) Simd<T, N>`",
        ],
        [
            "CmpLtLanes",
            "a: f32x4, b: f32x4",
            "`fn(Simd<T, N>, Simd<T, N>) Simd<U, N>, U the unsigned type of T's width`",
        ],
        [
            "ChooseLanes",
            "m: i32x4, a: f32x4, b: f32x4",
            "`fn(Simd<U, N>, Simd<T, N>, Simd<T, N>) Simd<T, N>, U the unsigned type of T's width`",
        ],
        ["LanesToMask", "m: u32x4", "`fn(Simd<U, N>) Mask<N>, U unsigned`"],
        ["Load", "p: *const i32", "`fn(*const T) Simd<T, N>, the N elements at the pointer`"],
        [
            "Compress",
            "m: mask4, a: f32x4",
            "a '@simd_impl(simd::Op::Compress, ..)' entry has the signature `fn(Mask<N>, Simd<T, N>, Simd<T, N>) Simd<T, N>`",
        ],
        ["Swizzle", "a: f32x4, b: Simd<u8, 8>", "'simd::Op::Swizzle' has no '@simd_impl' form"],
    ];
    for c in cases {
        let mut s = String::new();
        s.format_into(
            "@arch(x86_64)\n@simd_impl(Op::{}, [Feature::Sse2])\nfn e({}) f32x4 {{\n    return f32x4::splat(0.0);\n}}\n@arch(aarch64)\n@simd_impl(Op::{}, [Feature::Neon])\nfn e({}) f32x4 {{\n    return f32x4::splat(0.0);\n}}\nfn main() i32 {{\n    return 0;\n}}\n",
            c[0],
            c[1],
            c[0],
            c[1],
        );
        let r = h::compile_std(&s, -1, h::STAGE_TYPECHECK);
        assert(!r.ok() && r.msg_has(c[2]), c[2]);
    }
    let gated = "@arch(x86_64 | aarch64)\n@simd_impl(Op::Add, [Feature::Simd128])\nfn e(a: f32x4, b: f32x4) f32x4 {\n    return a;\n}\nfn main() i32 {\n    return 0;\n}\n";
    let r = h::compile_std(gated, -1, h::STAGE_TYPECHECK);
    assert(!r.ok() && r.msg_has("feature 'simd128' belongs to wasm32: the function needs '@arch(wasm32)'"), "the gate");
    let relaxed = "@arch(wasm32)\n@simd_impl(Op::Add, [Feature::RelaxedSimd])\nfn e(a: f32x4, b: f32x4) f32x4 {\n    return a;\n}\nfn main() i32 {\n    return 0;\n}\n";
    let rr = h::compile_std(relaxed, 2, h::STAGE_TYPECHECK);
    assert(!rr.ok() && rr.msg_has("a '@simd_impl' entry cannot need 'relaxed-simd'"), "no relaxed entry");
    // `Rem` has no entry in a backend file the build may load.
    let two = "@arch(x86_64)\n@simd_impl(Op::Rem, [Feature::Sse2])\nfn e1(a: f32x4, b: f32x4) f32x4 {\n    return a;\n}\n@arch(x86_64)\n@simd_impl(Op::Rem, [Feature::Sse2])\nfn e2(a: f32x4, b: f32x4) f32x4 {\n    return b;\n}\n@arch(aarch64)\n@simd_impl(Op::Rem, [Feature::Neon])\nfn e1(a: f32x4, b: f32x4) f32x4 {\n    return a;\n}\n@arch(aarch64)\n@simd_impl(Op::Rem, [Feature::Neon])\nfn e2(a: f32x4, b: f32x4) f32x4 {\n    return b;\n}\nfn main() i32 {\n    return 0;\n}\n";
    let d = h::compile_std(two, -1, h::STAGE_TYPECHECK);
    assert(
        !d.ok() && d.msg_has(
            "two '@simd_impl' entries for one operation, lane type, lane count and feature set: this one and 'e1'",
        ),
        "a duplicate key",
    );
}

// A build's features are part of its emit stamp: a changed set emits again, an unchanged one skips the
// emission and writes no object (a WASI sysroot in WASI_SDK_PATH).
@test
fn feature_sets_rebuild() {
    let sdk = stdlib::getenv("WASI_SDK_PATH");
    if sdk == null || unsafe *sdk == 0 as char || cli::on_windows() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\n");
    p.mkfile("main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let root = p.dir();
    let runs: [str; 4] = [
        "build --target=wasm",
        "build --target=wasm",
        "build --target=wasm --target-feature=+relaxed-simd",
        "build --target=wasm --target-feature=+relaxed-simd",
    ];
    for i in 0usize..4 {
        let r = cli::superc_env_in(root, "SC_BUILD_STATS", "-", unsafe runs[i]);
        assert(r.ok(), unsafe runs[i]);
        assert(r.out_has("\"skip_emit\":true") == (i % 2 == 1), "an unchanged set skips emission");
        // A changed set's objects differ only where the features reach them.
        assert(i == 2 || r.out_has("\"stale\":0,") == (i != 0), "an unchanged set writes no object");
    }
}

// A function the program's environment calls (`main`, `@export`, `@test`, `@bench`) needs its
// features in the build; a function that needs features calls another that needs only what they
// imply.
@test
fn outside_callers_and_implied_features() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "import std::cpu;\n@arch(wasm32)\n@target_feature([cpu::Feature::RelaxedSimd])\n@export(\"exported\")\npub fn exported() i32 {\n    return 1;\n}\n@arch(wasm32)\n@target_feature([cpu::Feature::RelaxedSimd])\nfn main() i32 {\n    return 0;\n}\n",
    );
    let r = p.compile_flags("--target=wasm", "main.spc");
    assert(!r.ok(), "the build lacks relaxed-simd");
    assert(
        r.out_has(
            "`main` needs `+relaxed-simd` (`--target-feature=+relaxed-simd`); it is called from outside the program",
        ),
        "main",
    );
    assert(
        r.out_has("a '@export' function cannot need CPU features: C code calls it without a check"),
        "an exported function",
    );
    let r2 = p.compile_flags("--target=wasm --target-feature=+relaxed-simd", "main.spc");
    assert(
        !r2.ok() && !r2.out_has("`main` needs") && r2.out_has(
            "a '@export' function cannot need CPU features: C code calls it without a check",
        ),
        "with the feature, the export alone fails",
    );
    p.mkfile(
        "main.spc",
        "import std::cpu;\n@arch(wasm32)\n@target_feature([cpu::Feature::Simd128])\nfn base() i32 {\n    return 1;\n}\n@arch(wasm32)\n@target_feature([cpu::Feature::RelaxedSimd])\nfn relaxed() i32 {\n    return base();\n}\nfn main() i32 {\n    return 0;\n}\n",
    );
    assert(p.compile_flags("--target=wasm", "main.spc").ok(), "relaxed-simd implies simd128");
}

// A method of a conformance is called through bounds, where no call names it: it takes no features.
// An `@arch` gate on an extend covers its methods.
@test
fn feature_methods_and_extend_gates() {
    h::expect_err_msg(
        "a conformance method",
        "interface Area { fn area(self: &Self) i32; }\nstruct S {\n    pub v: i32,\n}\n@arch(x86_64 | aarch64)\nextend S as Area {\n    @target_feature([Feature::Sse2])\n    fn area(self: &Self) i32 {\n        return self.v;\n    }\n}\nfn main() i32 {\n    return 0;\n}\n",
        "a method of a conformance ('extend T as I') cannot need CPU features",
    );
    h::expect_ok(
        "an extend's gate",
        "struct S {\n    pub v: i32,\n}\n@arch(x86_64)\nextend S {\n    @target_feature([Feature::Sse2])\n    pub fn get(self: &Self) i32 {\n        return self.v;\n    }\n}\n@arch(aarch64)\nextend S {\n    @target_feature([Feature::Neon])\n    pub fn get(self: &Self) i32 {\n        return self.v;\n    }\n}\nfn main() i32 {\n    let s = S { v: 0 };\n    return s.get();\n}\n",
    );
    h::expect_err_msg(
        "no compile-time value",
        "@arch(x86_64)\n@target_feature([Feature::Sse2])\nfn f() i32 {\n    return 1;\n}\n@arch(aarch64)\n@target_feature([Feature::Neon])\nfn f() i32 {\n    return 1;\n}\nconst X: i32 = f();\nfn main() i32 {\n    return X - 1;\n}\n",
        "`f` has no compile-time value",
    );
}

// More `@simd_impl` checks: a misspelled operation, a reduction's result, the lane class.
@test
fn simd_impl_operations_results_and_lanes() {
    let cases: [[str; 4]; 3] = [
        ["Addd", "a: f32x4, b: f32x4", "f32x4", "no variant, method, or constant 'Addd'"],
        [
            "ReduceAdd",
            "a: i32x4",
            "u8",
            "a '@simd_impl(simd::Op::ReduceAdd, ..)' entry has the signature `fn(Simd<T, N>) T`",
        ],
        ["Sqrt", "a: i32x4", "i32x4", "'simd::Op::Sqrt' does not apply to lanes of 'i32'"],
    ];
    for c in cases {
        let mut s = String::new();
        s.format_into(
            "@arch(x86_64)\n@simd_impl(Op::{}, [Feature::Sse2])\nfn e({}) {} {{\n    return a;\n}}\n@arch(aarch64)\n@simd_impl(Op::{}, [Feature::Neon])\nfn e({}) {} {{\n    return a;\n}}\nfn main() i32 {{\n    return 0;\n}}\n",
            c[0],
            c[1],
            c[2],
            c[0],
            c[1],
            c[2],
        );
        let r = h::compile_std(&s, -1, h::STAGE_TYPECHECK);
        if !r.msg_has(c[3]) {
            eprintln("{}: {}", c[3], str::from_cbuf(r.first));
        }
        assert(!r.ok() && r.msg_has(c[3]), c[3]);
    }
}

// The byte count of a memory annotation: literals, constants, arithmetic and the other `usize`
// parameters; `@lane_access` states no range.
@test
fn memory_annotation_counts() {
    let cases: [str; 3] = [
        "    @reads(p, k as usize)\n    fn f(p: *const void, k: i32);\n",
        "    @reads(p, n + side())\n    fn f(p: *const void, n: usize);\n",
        "    @writes(p, n + (p as usize))\n    fn f(p: *mut void, n: usize);\n",
    ];
    for c in cases {
        let mut s = String::from_str("fn side() usize {\n    return 1;\n}\nextern \"C\" {\n");
        s.push_str(c);
        s.push_str("}\nfn main() i32 {\n    return 0;\n}\n");
        h::expect_err_msg(
            c,
            &s,
            "the byte count is a 'usize' constant or an expression over the function's other 'usize' parameters",
        );
    }
    h::expect_err_msg(
        "a range with lane access",
        "extern \"C\" {\n    @lane_access\n    @reads(p, 4)\n    fn f(p: *const void);\n}\nfn main() i32 {\n    return 0;\n}\n",
        "'@lane_access' states no range: it takes no '@reads' or '@writes'",
    );
}

// Register types stay out of storage the checker infers too, including tuple results.
@test
fn register_types_in_inferred_storage() {
    let decl = "extern \"C\" {\n    @value(16, 16)\n    pub type reg_t;\n}\nfn id<T>(x: T) T {\n    return x;\n}\n";
    let bodies: [str; 7] = [
        "let a = [x, x];",
        "let t = (x, 1);",
        "let p = &x;",
        "let c = || x;",
        "let y = id(x);",
        "let z = id::<reg_t>(x);",
        "let o = Option::Some(x);",
    ];
    for b in bodies {
        let mut s = String::from_str(decl);
        s.format_into("pub fn f(x: reg_t) {{\n    {}\n}}\nfn main() i32 {{\n    return 0;\n}}\n", b);
        h::expect_err_msg(b, &s, "`reg_t` is a register type; store it through `Simd<T, N>`");
    }
    let mut e = String::from_str(decl);
    e.push_str("enum E {\n    A(reg_t),\n}\nfn main() i32 {\n    return 0;\n}\n");
    h::expect_err_msg("an enum payload", &e, "`reg_t` is a register type");
    // Several results are a tuple, which a register type cannot be an element of.
    h::expect_err_msg(
        "a tuple result",
        "extern \"C\" \"stdint.h\" {\n    @value(8, 8)\n    pub type int64_t;\n}\n@noinline\nfn two(a: int64_t) (int64_t, int64_t) {\n    return (a, a);\n}\nfn main() i32 {\n    return 0;\n}\n",
        "`int64_t` is a register type; store it through `Simd<T, N>`",
    );
}

@test
fn native_cpu_level_and_dispatch_guard() {
    let mut err = String::new();
    let mut s = cf::CpuFeatureSet { w: [0, 0] };
    // Native on wasm32 (not host arch) fails under strict mode and succeeds as a no-op under lenient mode.
    assert(!cf::level("native", 2, true, &mut s, &mut err), "strict cross native fails");
    assert(err.contains("requires the host instruction set"), err.as_str());
    err.truncate(0);
    assert(cf::level("native", 2, false, &mut s, &mut err), "lenient cross native skips");
    // Native is rejected by `--simd-dispatch`.
    assert(!cf::dispatch_ok("native", &mut err), "dispatch rejects native");
    assert(err.contains("not a fixed x86-64 dispatch level"), err.as_str());
    // Native on the host arch succeeds and enables at least the host baseline (SSE2 on x86_64 or NEON on aarch64).
    err.truncate(0);
    let mut hs = cf::CpuFeatureSet { w: [0, 0] };
    let host_is_x64 = cf::level("native", 0, true, &mut hs, &mut err);
    if host_is_x64 {
        assert(cf::has(hs, cf::F_SSE2), "x86_64 native has SSE2");
    } else {
        err.truncate(0);
        let mut ha = cf::CpuFeatureSet { w: [0, 0] };
        assert(cf::level("native", 1, true, &mut ha, &mut err), err.as_str());
        assert(cf::has(ha, cf::F_NEON), "aarch64 native has NEON");
    }
}
