// Per-function CPU features: a function's `@target_feature` set adds to the build's for its own calls,
// pointer coercions and vector code; a use beyond the caller's set needs `unsafe` (an error on wasm32,
// where features are per build); such a function is no closure-bound value and is not inlined into a
// caller that lacks its features. Function addresses cast to `usize` and back. `detect::dispatch`
// selects one function per process by the machine's features; the x86 query's decision on fixed
// register values.
import tests::harness as h;
import tests::cli_harness as cli;
import build_system::build as bsys;
import build_system::manifest as mf;
import driver_shim as shim;
import std::cpu;
import std::platform::fs;
import std::cpu::detect as detect;
import sc_cpu;
import driver::emit as demit;
import ir::core as core;
import lir::ir as lir_ir;
import lir::parse as lparse;
import lir::opt as lopt;
import lir::run as lrun;
import module::loader as loader;
import target::table as tgt;

const V3: str = "import std::cpu;\n@arch(x86_64)\n@target_feature(cpu::X86_64_V3)\nfn wide(a: i32) i32 {\n    return a + 1;\n}\n";

// `src` (after `V3`) built for x86-64 Linux with `flags`, C emitted only: the result.
fn x86(p: &cli::Proj, src: str, flags: str) cli::CliResult {
    p.mkfile("main.spc", format("{}{}", V3, src).as_str());
    return p.compile_flags(format("--arch=x86_64 --target=linux {}", flags).as_str(), "main.spc");
}

const NEED: str = "`wide` needs `+sse3,+ssse3,+sse4.1,+sse4.2,+popcnt,+cx16,+lahf-sahf,+avx,+avx2,+fma,+bmi1,+bmi2,+f16c,+lzcnt,+movbe`: use it in a function whose `@target_feature` enables it, or inside `unsafe` after a run-time check (`std::cpu::detect::has`)";

// A call or pointer coercion beyond the caller's features needs `unsafe`; inside a function whose set
// holds them, it needs nothing, and `unsafe` there is reported as unnecessary.
@test
fn uses_beyond_the_callers_features_need_unsafe() {
    let p = cli::proj_new();
    // A call, and a pointer coercion.
    let mut uses = cli::Batch::new(V3, "");
    uses.flags = String::from_str("--arch=x86_64 --target=linux");
    uses.add_at(
        "a call",
        "fn main(args: Vector<str>) i32 {\n    return wide(args.len() as i32) - 2;\n}\n",
        NEED,
        "8:12",
    );
    uses.add("a pointer coercion", "fn main() i32 {\n    let f: fn(i32) i32 = wide;\n    return f(0) - 1;\n}\n", NEED);
    p.expect_batch(uses);
    let ok = x86(
        &p,
        "@arch(x86_64)\n@target_feature(cpu::X86_64_V4)\nfn caller(a: i32) i32 {\n    let f: fn(i32) i32 = wide;\n    return wide(a) + f(a);\n}\nfn main(args: Vector<str>) i32 {\n    let f: fn(i32) i32 = unsafe wide;\n    return unsafe wide(0) + f(0) + unsafe caller(args.len() as i32) - 6;\n}\n",
        "",
    );
    assert(ok.ok(), "inside the features, and inside `unsafe`");
    let lint = p.run_raw(format("lint --arch=x86_64 --target=linux \"{}/main.spc\"", p.dir()).as_str());
    assert(lint.ok() && !lint.out_has("unnecessary 'unsafe'"), "each `unsafe` is needed");
    p.mkfile(
        "main.spc",
        format(
            "{}@arch(x86_64)\n@target_feature(cpu::X86_64_V3)\nfn caller(a: i32) i32 {{\n    return unsafe wide(a);\n}}\nfn main() i32 {{\n    return 0;\n}}\n",
            V3,
        ).as_str(),
    );
    let l2 = p.run_raw(format("lint --arch=x86_64 --target=linux \"{}/main.spc\"", p.dir()).as_str());
    assert(
        !l2.out_has("error:") && l2.out_has("unnecessary 'unsafe': nothing inside requires it"),
        "the function's own features",
    );
    // A build whose features hold the function's needs no `unsafe`.
    let b = x86(&p, "fn main() i32 {\n    return wide(0) - 1;\n}\n", "--target-cpu=x86-64-v3");
    assert(b.ok(), "the build's features");
    // macOS arm64's baseline holds SHA-256, Linux arm64's does not: code both build keeps its `unsafe`,
    // unless the caller's own features give it.
    let sha = "import std::cpu;\n@arch(aarch64)\n@target_feature([cpu::Feature::Sha2])\nfn h(a: i32) i32 {\n    return a + 1;\n}\n";
    p.mkfile("main.spc", format("{}fn main() i32 {{\n    return unsafe h(0) - 1;\n}}\n", sha).as_str());
    let mac = p.run_raw(format("lint --arch=aarch64 --target=macos \"{}/main.spc\"", p.dir()).as_str());
    assert(mac.ok() && !mac.out_has("unnecessary 'unsafe'"), "another platform of the instruction set needs it");
    p.mkfile(
        "main.spc",
        format(
            "{}@arch(aarch64)\n@target_feature([cpu::Feature::Sha2])\nfn g(a: i32) i32 {{\n    return unsafe h(a);\n}}\nfn main() i32 {{\n    return 0;\n}}\n",
            sha,
        ).as_str(),
    );
    let own = p.run_raw(format("lint --arch=aarch64 --target=macos \"{}/main.spc\"", p.dir()).as_str());
    assert(!own.out_has("error:") && own.out_has("unnecessary 'unsafe'"), "the caller's features give it");
}

// Such a function is no value of a closure bound: the bound's caller runs it without the check. A
// function-pointer parameter takes it.
@test
fn closure_bounds_reject_feature_functions() {
    let p = cli::proj_new();
    let mut b = cli::Batch::new(V3, "");
    b.flags = String::from_str("--arch=x86_64 --target=linux");
    b.add(
        "a closure bound",
        "fn apply<F: fn(i32) i32>(f: F, a: i32) i32 {\n    return f(a);\n}\nfn main() i32 {\n    return unsafe apply(wide, 0) - 1;\n}\n",
        "`wide` needs CPU features: it is no value of a closure bound (`F: fn(..)`); pass a function pointer `fn(..)` instead",
    );
    // By its type: through a local, or as an `unsafe` operand.
    let by_type = "fn apply<F: fn(i32) i32>(f: F, a: i32) i32 {\n    return f(a);\n}\n@arch(x86_64)\n@target_feature(cpu::X86_64_V3)\nfn inner(a: i32) i32 {\n    let g = wide;\n    return apply(g, a);\n}\nfn main() i32 {\n    return apply(unsafe wide, 0) + unsafe inner(0) - 2;\n}\n";
    b.add("through a local", by_type, "`g` needs CPU features");
    b.add("as an `unsafe` operand", by_type, "`unsafe wide` needs CPU features");
    b.add(
        "an export",
        "@arch(x86_64)\n@target_feature([cpu::Feature::Avx2])\n@export(\"k\")\npub fn k() {}\nfn main() i32 {\n    return 0;\n}\n",
        "a '@export' function cannot need CPU features",
    );
    p.expect_batch(b);
    let ok = x86(
        &p,
        "fn apply(f: fn(i32) i32, a: i32) i32 {\n    return f(a);\n}\nfn main() i32 {\n    return apply(unsafe wide, 0) - 1;\n}\n",
        "",
    );
    assert(ok.ok(), "a function pointer");
}

// The C of such a function carries its target attribute; the release inliner keeps its call in a
// baseline caller, and inlines a function without features.
@test
fn feature_functions_keep_their_calls() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        format(
            "{}fn narrow(a: i32) i32 {{\n    return a + 2;\n}}\nfn main(args: Vector<str>) i32 {{\n    return unsafe wide(args.len() as i32) + narrow(args.len() as i32) - 5;\n}}\n",
            V3,
        ).as_str(),
    );
    let root = p.dir();
    let rb = p.run_raw(
        format("build \"{}/main.spc\" --emit-c --profile=release --arch=x86_64 --target=linux", root).as_str(),
    );
    assert(rb.ok(), "release emit-c builds");
    let c = cli::read_text(format("{}/build/release/raw/main.c", p.dir()).as_str());
    assert(
        c.contains(
            "__attribute__((target(\"sse3,ssse3,sse4.1,sse4.2,popcnt,cx16,sahf,avx,avx2,fma,bmi,bmi2,f16c,lzcnt,movbe\"))) int32_t wide(",
        ),
        "the C target",
    );
    // The definition: the unit declares the function first.
    let m = c.rfind("int32_t __sc_user_main(");
    assert(m < c.len(), "main");
    let body = c.as_str().slice(m, c.len());
    assert(body.contains("wide(") && !body.contains("narrow("), "wide is called, narrow inlined");
    // An AArch64 function's set renders in clang's spelling and GCC's (an architecture base and the
    // extensions beyond it); an SME set has a third spelling, without the SME features, for GCC 13.
    p.mkfile(
        "main.spc",
        "import std::cpu;\n@arch(aarch64)\n@target_feature([cpu::Feature::I8mm])\nfn mm(a: i32) i32 {\n    return a;\n}\n@arch(aarch64)\n@target_feature([cpu::Feature::Sme2])\nfn sm(a: i32) i32 {\n    return a;\n}\nfn main() i32 {\n    return unsafe mm(0) + unsafe sm(0);\n}\n",
    );
    assert(p.compile_flags("--arch=aarch64 --target=linux", "main.spc").ok(), "aarch64");
    let a = cli::read_text(format("{}/build/debug/raw/main.c", p.dir()).as_str());
    assert(
        a.contains("SC_TGT_A64(\"+rdm+i8mm+crc+lse\", \"arch=armv8.2-a+i8mm\")))) int32_t mm("),
        "the aarch64 target",
    );
    assert(
        a.contains(
            "SC_TGT_A64_SME(\"+rdm+crc+lse+sme+sme2\", \"arch=armv8.2-a+sme+sme2\", \"arch=armv8.1-a\")))) int32_t sm(",
        ),
        "the aarch64 SME target",
    );
}

// A feature function's call of a function with vector code runs a copy of it compiled with the caller's
// features (`<name>__fs<features>`, in the module's instance file): 256-bit FMA there, the 128-bit
// original elsewhere. A function without vector code keeps its one copy.
@test
fn feature_functions_compile_their_vector_callees_with_their_features() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "import std::cpu;\nimport std::simd;\n\n@noinline\nfn kern(c: []mut f32, a: []f32) {\n    let mut i: usize = 0;\n    while i + 8 <= a.len() {\n        simd::store(c, i, simd::load::<f32, 8>(a, i).fma(simd::load::<f32, 8>(a, i), simd::load::<f32, 8>(c, i)));\n        i += 8;\n    }\n}\n\n// 128-bit lanes: the copy declares the original's vector type.\n@noinline\nfn kern4(c: []mut f32, a: []f32) {\n    simd::store(c, 0, simd::load::<f32, 4>(a, 0) + simd::load::<f32, 4>(c, 0));\n}\n\n@noinline\nfn plain(a: i32) i32 {\n    return a * 3;\n}\n\n@arch(x86_64)\n@target_feature([cpu::Feature::Fma])\nfn fast(c: []mut f32, a: []f32, x: i32) i32 {\n    kern(c, a);\n    kern4(c, a);\n    return plain(x);\n}\n\nfn main(args: Vector<str>) i32 {\n    let a: [f32; 8] = [1.0; 8];\n    let mut c: [f32; 8] = [0.0; 8];\n    kern(c, a);\n    kern4(c, a);\n    return unsafe fast(c, a, args.len() as i32) + plain(0) - 3;\n}\n",
    );
    let root = p.dir();
    let rb = p.run_raw(
        format("build \"{}/main.spc\" --emit-c --profile=debug --arch=x86_64 --target=linux --jobs=1", root).as_str(),
    );
    assert(rb.ok(), "debug emit-c builds");
    let c = cli::read_text(format("{}/build/debug/raw/main.c", root).as_str());
    let i = cli::read_text(format("{}/build/debug/raw/main__inst.c", root).as_str());
    // One emitter renders both files (`--jobs=1`): the copies' file includes the vector type the
    // original declared first.
    assert(i.contains("__sc_v4_f32 _") && i.contains("#include \"__sc_t/__sc_v4_f32.h\""), "the copies' type headers");
    let at = i.as_str().find(
        "__attribute__((noinline, target(\"sse3,ssse3,sse4.1,sse4.2,popcnt,avx,fma\"))) void main__kern__fs",
    );
    assert(at >= 0, "the copy carries the caller's target");
    assert(i.as_str().slice(at as usize, i.len()).contains("__sc_si_x86_64__fma_f32x8("), "the copy's vectors");
    assert(
        c.contains("main__kern__fs") && c.contains("__sc_si_x86_64__load_f32x4(") && !c.contains("f32x8"),
        "the original's vectors",
    );
    assert(!c.contains("plain__fs") && !i.contains("plain__fs"), "no copy without vector code");
}

// The run-time choice: an x86_64 function with vector code opens with a call of its copy at each
// `--simd-dispatch` level the CPU has (`__sc_simd_lvl()`, the forward header), the highest first; a
// function without vector code has none, a loop over a small vector helper gets a copy while a single
// call does not, and `off`, another instruction set, or a `debug` build without `--simd-dispatch` emit
// none at all.
@test
fn vector_functions_choose_their_copy_at_run_time() {
    let m = mf::builtins_only();
    assert(bsys::dispatch_for(&m, "release", "") == "", "release uses default dispatch");
    assert(bsys::dispatch_for(&m, "debug", "") == "off", "debug disables dispatch by default");
    assert(bsys::dispatch_for(&m, "test", "") == "off", "test disables dispatch by default");
    assert(bsys::dispatch_for(&m, "", "") == "off", "no profile disables dispatch by default");
    assert(bsys::dispatch_for(&m, "debug", "x86-64-v3") == "x86-64-v3", "explicit spec overrides debug");
    assert(bsys::dispatch_for(&m, "release", "off") == "off", "explicit off overrides release");
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "import std::simd;\n\n@noinline\nfn kern(c: []mut f32, a: []f32) {\n    let mut i: usize = 0;\n    while i + 8 <= a.len() {\n        simd::store(c, i, simd::load::<f32, 8>(a, i).fma(simd::load::<f32, 8>(a, i), simd::load::<f32, 8>(c, i)));\n        i += 8;\n    }\n}\n\n@noinline\nfn mul64(c: []mut i64, a: []i64) {\n    simd::store(c, 0, simd::load::<i64, 2>(a, 0).wrapping_mul(simd::load::<i64, 2>(c, 0)));\n}\n\n@noinline\nfn min32(c: []mut i32, a: []i32) {\n    simd::store(c, 0, simd::load::<i32, 4>(a, 0).min(simd::load::<i32, 4>(c, 0)));\n}\n\n@noinline\nfn sse2_only(c: []mut u8, a: []u8) {\n    simd::store(c, 0, simd::load::<u8, 16>(a, 0) & simd::load::<u8, 16>(c, 0));\n}\n\n@noinline\nfn all3(c: []mut f32, a: []f32, x: []mut i64, y: []i64, p: []mut i32, q: []i32) {\n    simd::store(x, 0, simd::load::<i64, 2>(y, 0).wrapping_mul(simd::load::<i64, 2>(x, 0)));\n    simd::store(c, 0, simd::load::<f32, 8>(a, 0).fma(simd::load::<f32, 8>(a, 0), simd::load::<f32, 8>(c, 0)));\n    simd::store(p, 0, simd::load::<i32, 4>(q, 0).min(simd::load::<i32, 4>(p, 0)));\n}\n\nfn step(c: []mut f32, a: []f32, i: usize) {\n    simd::store(c, i, simd::load::<f32, 8>(a, i).fma(simd::load::<f32, 8>(a, i), simd::load::<f32, 8>(c, i)));\n}\n\n@noinline\nfn outer(c: []mut f32, a: []f32) {\n    let mut i: usize = 0;\n    while i + 8 <= a.len() {\n        step(c, a, i);\n        i += 8;\n    }\n}\n\n@noinline\nfn once(c: []mut f32, a: []f32) {\n    step(c, a, 0);\n}\n\n@noinline\nfn plain(a: i32) i32 {\n    return a * 3;\n}\n\nfn main(args: Vector<str>) i32 {\n    let a: [f32; 8] = [1.0; 8];\n    let mut c: [f32; 8] = [0.0; 8];\n    let x: [i64; 2] = [3; 2];\n    let mut y: [i64; 2] = [5; 2];\n    let p: [i32; 4] = [3; 4];\n    let mut q: [i32; 4] = [5; 4];\n    let b0: [u8; 16] = [1; 16];\n    let mut b1: [u8; 16] = [3; 16];\n    kern(c, a);\n    mul64(y, x);\n    min32(q, p);\n    sse2_only(b1, b0);\n    all3(c, a, y, x, q, p);\n    outer(c, a);\n    once(c, a);\n    return plain(args.len() as i32) - 3;\n}\n",
    );
    let root = p.dir();
    let mut texts = Vector::<String>::new();
    let profs: [str; 5] = ["release", "debug", "debug", "debug", "debug"];
    let flags: [str; 5] = [
        "--profile=release --arch=x86_64 --target=linux",
        "--profile=debug --arch=x86_64 --target=linux --simd-dispatch=x86-64-v3,x86-64-v4",
        "--profile=debug --arch=x86_64 --target=linux",
        "--profile=debug --arch=aarch64 --target=linux",
        "--profile=debug --arch=x86_64 --target=linux --simd-dispatch=x86-64-v2+,x86-64-v3",
    ];
    for i in 0..5 {
        let _ = fs::remove_all(format("{}/build", root).as_str());
        let rb = p.run_raw(format("build \"{}/main.spc\" --emit-c {}", root, unsafe flags[i]).as_str());
        assert(rb.ok(), "dispatch build succeeds");
        let raw = format("{}/build/{}/raw", root, unsafe profs[i]);
        let mut t = cli::read_text(format("{}/main.c", raw).as_str());
        t.push_str(cli::read_text(format("{}/main__inst.c", raw).as_str()).as_str());
        t.push_str(cli::read_text(format("{}/__sc_fwd.h", raw).as_str()).as_str());
        if i == 0 {
            let si = cli::read_text(format("{}/__sc_t/__sc_si_x86_64__wrapping_mul_i64x2.h", raw).as_str());
            assert(si.contains("__sc_si_x86_64__wrapping_mul_i64x2("), "v4+ dispatch defines its simd_impl entry");
        }
        texts.push(t);
    }
    let v3 = "__attribute__((noinline, target(\"sse3,ssse3,sse4.1,sse4.2,popcnt,cx16,sahf,avx,avx2,fma,bmi,bmi2,f16c,lzcnt,movbe\"))) void main__kern__fs";
    let d = texts[0].as_str();
    assert(
        d.contains("unsigned __sl = __sc_simd_lvl();") && d.find("__sl >= 3") > 0 && d.find("__sl >= 3") < d.find(
            "__sl >= 2",
        ) && d.find("__sl >= 2") < d.find("__sl >= 1") && !d.contains(">= 4"),
        "default release dispatches v2, v3, v4+ highest first",
    );
    assert(d.contains(v3) && d.contains("__sc_simd_lvl_init(void)"), "the copy and the level");
    assert(d.contains("__sc_si_x86_64__wrapping_mul_i64x2("), "v4+ dispatch calls its simd_impl entry");
    assert(d.find("int32_t main__plain(") > 0 && !d.contains("main__plain__fs"), "no copy without vector code");
    assert(!d.contains("main__sse2_only__fs"), "baseline-only SSE2 ops skip all clones");
    assert(d.contains("main__min32__fs"), "SSE4.1 v2 op gets v2 copy");
    assert(d.contains("main__outer__fs"), "the loop's caller has a copy");
    assert(!d.contains("main__once__fs"), "a single call keeps the callee's check");
    let two = texts[1].as_str();
    assert(two.contains(v3), "debug explicit dispatch emits copy");
    assert(
        two.contains("unsigned __sl = __sc_simd_lvl();") && two.find("__sl >= 2") > 0 && two.find("__sl >= 2") < two.find(
            "__sl >= 1",
        ),
        "the highest first",
    );
    assert(texts[2].contains("main__kern(") && !texts[2].contains("__sc_simd_lvl"), "debug default: off");
    assert(texts[3].contains("main__kern(") && !texts[3].contains("__sc_simd_lvl"), "aarch64: no x86 dispatch");
    let non_nested = texts[4].as_str();
    assert(
        non_nested.contains("unsigned __sl = __sc_simd_lvl();") && non_nested.contains("__sl >= 2") && non_nested.contains(
            "__sl == 1",
        ),
        "non-nested level uses exact equality check",
    );
    let bad = p.run_raw(format("build \"{}/main.spc\" -o \"{}/app\" --simd-dispatch=x86-64-v9", root, root).as_str());
    assert(!bad.ok() && bad.out_has("simd dispatch: unknown target CPU 'x86-64-v9'"), "a bad level");
    p.mkfile("build.toml", "bin = \"app\"\nroot = \"main.spc\"\nsimd-dispatch = \"x86-64-v9\"\n");
    let man = cli::superc_in(root, "build");
    assert(!man.ok() && man.out_has("simd dispatch: unknown target CPU 'x86-64-v9'"), "a bad manifest level");
}

// A native x86_64 build makes the same choice: the function with vector code reads the level the
// registry's constructor sets (`__sc_simd_lv`) and, at a level the CPU has, calls its copy; `off` builds
// neither (the build's LIR, `SC_LIR_TEXT`).
@test
fn native_vector_functions_choose_their_copy_at_run_time() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "import std::simd;\n\n@noinline\nfn kern(c: []mut f32, a: []f32) {\n    let mut i: usize = 0;\n    while i + 8 <= a.len() {\n        simd::store(c, i, simd::load::<f32, 8>(a, i).fma(simd::load::<f32, 8>(a, i), simd::load::<f32, 8>(c, i)));\n        i += 8;\n    }\n}\n\nfn main(args: Vector<str>) i32 {\n    let a: [f32; 8] = [1.0; 8];\n    let mut c: [f32; 8] = [0.0; 8];\n    kern(c, a);\n    return args.len() as i32 - 1;\n}\n",
    );
    let root = p.dir();
    let flags: [str; 2] = [" --simd-dispatch=x86-64-v3", " --simd-dispatch=off"];
    for i in 0..2 {
        let _ = fs::remove_all(format("{}/build", root).as_str());
        let env = format("1 SC_LIR_OPT=0 SC_NO_TU_CACHE=1 SC_NO_EMIT_CACHE=1 SC_LIR_TEXT={}/pkg.lir", root);
        let cmd = format("build main.spc --profile=debug --arch=x86_64 --target=linux -o app{}", unsafe flags[i]);
        let _ = cli::superc_env_in(root, "SC_LIR", &env, &cmd);
        let text = cli::read_text(format("{}/pkg.lir", root).as_str());
        if i == 0 {
            assert(
                text.contains("aload.i8 v") && text.contains("@__sc_simd_lv") && text.contains("@main__kern__fs"),
                "the level and the copy",
            );
        } else {
            assert(
                text.contains("fn @main__kern") && !text.contains("__sc_simd_lv") && !text.contains("main__kern__fs"),
                "off",
            );
        }
    }
}

// A function's address casts to `usize`, and back inside `unsafe`; a generic cast to a type that is no
// function pointer fails for that instance.
fn function_addresses_cast_to_usize_and_back(b: &mut h::ExitBatch) {
    b.add(
        "a round trip",
        "fn add1(a: i32) i32 {\n    return a + 1;\n}\nfn main() i32 {\n    let f: fn(i32) i32 = add1;\n    let x = add1 as usize;\n    let y = f as usize;\n    let g = unsafe (x as fn(i32) i32);\n    return g(41) - 42 + pick(x == y && x != 0, 0, 1);\n}\nfn pick(c: bool, a: i32, b: i32) i32 {\n    if c {\n        return a;\n    }\n    return b;\n}\n",
        0,
    );
    // `FnPtr` through a `where` predicate.
    b.add(
        "a where predicate",
        "fn back<F>(u: usize) F where F: FnPtr {\n    return unsafe (u as F);\n}\nfn one() i32 {\n    return 1;\n}\nfn main() i32 {\n    let f = back::<fn() i32>(one as usize);\n    return f() - 1;\n}\n",
        0,
    );
}

@test
fn function_address_casts_are_checked() {
    h::expect_err_msg(
        "back without unsafe",
        "fn add1(a: i32) i32 {\n    return a + 1;\n}\nfn main() i32 {\n    let g = (add1 as usize) as fn(i32) i32;\n    return g(0) - 1;\n}\n",
        "casting an address to a function pointer",
    );
    // The build checks a cast in a generic body per instance, and the dispatch table's types.
    let mut errs = cli::Batch::new("", "");
    errs.add(
        "a closure bound is no function pointer",
        "import std::cpu;\nimport std::cpu::detect as detect;\nstatic mut D: detect::Dispatch = detect::Dispatch::new();\nfn main() i32 {\n    let k = 1;\n    let c = fn() i32 { return k; };\n    let f = unsafe detect::dispatch(&mut unsafe D, [(cpu::Feature::Neon, c)], c);\n    return f() - 1;\n}\n",
        "type 'fn() i32' does not satisfy bound 'FnPtr'",
    );
    errs.add(
        "a generic cast to a struct",
        "struct S {\n    pub v: usize,\n}\nfn to<T>(x: usize) T {\n    return unsafe (x as T);\n}\nfn main() i32 {\n    let s = to::<S>(0);\n    return s.v as i32;\n}\n",
        "invalid cast from 'usize' to 'S'",
    );
    h::expect_err_msg(
        "a number as a reference",
        "fn main() i32 {\n    let r = 16usize as &i32;\n    return 0;\n}\n",
        "a reference never comes from a number",
    );
    errs.add(
        "a generic cast of a number to a reference",
        "fn conv<T>(x: usize) T {\n    return x as T;\n}\nfn main() i32 {\n    let r = conv::<&i32>(16);\n    return 0;\n}\n",
        "invalid cast from 'usize' to '&i32'",
    );
    h::expect_err_msg(
        "a closure as an address",
        "fn main(args: Vector<str>) i32 {\n    let k = args.len();\n    let c = fn(x: usize) usize { return x + k; };\n    let u = c as usize;\n    return (u - u) as i32;\n}\n",
        "invalid cast from 'fn(usize) usize' to 'usize'",
    );
    h::expect_build_errs(errs);
}

// The exit-code cases of the provider functions above, one program per group (`h::ExitBatch`).
@test
fn exit_cases_00() {
    let mut b = h::ExitBatch::new();
    function_addresses_cast_to_usize_and_back(&mut b);
    b.run();
}

// A dispatch row whose feature does not imply its function's features is reported: the row would run
// the function on a machine without them.
@test
fn dispatch_rows_cover_their_functions() {
    let p = cli::proj_new();
    let r = x86(
        &p,
        "import std::cpu::detect as detect;\nstatic mut D: detect::Dispatch = detect::Dispatch::new();\nfn base(x: i32) i32 {\n    return x;\n}\n@arch(x86_64)\n@target_feature([cpu::Feature::Avx2])\nfn a2(a: i32) i32 {\n    return a;\n}\nfn main() i32 {\n    let f = unsafe detect::dispatch::<fn(i32) i32, 2>(&mut unsafe D, [(cpu::Feature::Avx2, wide), (cpu::Feature::Avx2, a2)], base);\n    return f(0) - 1;\n}\n",
        "",
    );
    assert(r.ok(), "a warning");
    assert(
        r.out_has("the row's feature `avx2` does not imply `+cx16,+lahf-sahf,+fma,+bmi1,+bmi2,+f16c,+lzcnt,+movbe`"),
        "the level's row",
    );
    let o = unsafe str::from_cstr(r.out);
    let first = o.find("does not imply");
    assert(
        first >= 0 && o.slice(first as usize + 1, o.len()).find("does not imply") < 0,
        "one row: the covered one passes",
    );
}

// `--target-cpu` names an x86-64 level of an x86_64 build; the last flag wins.
@test
fn target_cpu_is_a_level() {
    let p = cli::proj_new();
    p.mkfile("main.spc", "fn main() i32 {\n    return 0;\n}\n");
    let bad = p.compile_flags("--arch=x86_64 --target=linux --target-cpu=avx2", "main.spc");
    assert(!bad.ok() && bad.out_has("unknown target CPU 'avx2'"), "a feature is no level");
    let other = p.compile_flags("--arch=aarch64 --target=linux --target-cpu=x86-64-v3", "main.spc");
    assert(
        !other.ok() && other.out_has("target CPU 'x86-64-v3' is an x86_64 level; the build is for aarch64"),
        "another set",
    );
    let last = x86(&p, "fn main() i32 {\n    return wide(0) - 1;\n}\n", "--target-cpu=x86-64-v3 --target-cpu=x86-64");
    assert(!last.ok() && last.out_has("`wide` needs"), "the last flag, not their union");
}

const DISPATCH: str = M"(import std::cpu;
import std::cpu::detect as detect;
import std::parallel::thread as thread;
import sc_cpu;

static mut D: detect::Dispatch = detect::Dispatch::new();
static mut A: i32 = -1;

fn base(x: i32) i32 {
    return x;
}

@arch(x86_64)
@target_feature([cpu::Feature::Avx2])
fn hi(x: i32) i32 {
    return x + 2;
}

@arch(x86_64)
@target_feature([cpu::Feature::Sse3])
fn lo(x: i32) i32 {
    return x + 1;
}

@arch(x86_64)
const HI: cpu::Feature = cpu::Feature::Avx2;
@arch(x86_64)
const LO: cpu::Feature = cpu::Feature::Sse3;

@arch(aarch64)
@target_feature([cpu::Feature::I8mm])
fn hi(x: i32) i32 {
    return x + 2;
}

@arch(aarch64)
@target_feature([cpu::Feature::Dotprod])
fn lo(x: i32) i32 {
    return x + 1;
}

@arch(aarch64)
const HI: cpu::Feature = cpu::Feature::I8mm;
@arch(aarch64)
const LO: cpu::Feature = cpu::Feature::Dotprod;

fn chosen() fn(i32) i32 {
    return unsafe detect::dispatch::<fn(i32) i32, 2>(&mut unsafe D, [(HI, hi), (LO, lo)], base);
}

fn main() i32 {
    let t = thread::spawn(fn() {
        unsafe A = chosen()(0);
    });
    let a = chosen()(0);
    t.join();
    let want = if detect::has(HI) {
        2
    } else if detect::has(LO) {
        1
    } else {
        0
    };
    print("{}", a);
    // One detection, by the constructor; the same choice on each call and thread.
    return if a == want && unsafe A == a && chosen()(0) == a && sc_cpu::sc_cpu_query_count() == 1 {
        0
    } else {
        1
    };
}
)";

// `DISPATCH` built with `flags`: its project, and whether it built.
fn dispatch_build(flags: str) (cli::Proj, bool) {
    let p = cli::proj_new();
    p.mkfile("main.spc", DISPATCH);
    let root = p.dir();
    let b = p.run_raw(format("build \"{}/main.spc\" -o \"{}/app\" {}", root, root, flags).as_str());
    if !b.ok() {
        b.show();
    }
    let built = b.exit == 0;
    return (p, built);
}

// A run of the build `p` of `dispatch_build` (`built` when it built) with environment `env`: its
// output, "fail" when the build or the run fails.
fn dispatch_exec(p: &cli::Proj, built: bool, env: str) String {
    if !built {
        return String::from_str("fail");
    }
    let root = p.dir();
    let mut cmd = format("\"{}/app\"", root);
    let mut out = format("{}/.out", root);
    let mut err = format("{}/.err", root);
    let rc = cli::run_with(cmd.cstr(), null, out.cstr(), err.cstr(), env);
    let e = cli::read_text(&err);
    if rc != 0 {
        eprintln("[{}]: exit {}: {}", env, rc, e.as_str());
        return String::from_str("fail");
    }
    return cli::read_text(&out);
}

// Build `DISPATCH` with `flags` and run it once: its output, "fail" when it fails.
fn dispatch_run(flags: str) String {
    let (p, built) = dispatch_build(flags);
    return dispatch_exec(&p, built, "");
}

// The first table entry whose feature the machine has, else the fallback; one choice per process, also
// when two threads make the first call; the same in a release build.
@test
fn dispatch_chooses_once_in_table_order() {
    let a = unsafe shim::sc_host_arch();
    if cli::on_windows() || cli::on_wasm() || h::simd_lane() || a > 1 {
        return;
    }
    // One build: the masked features (`SC_CPU_OFF`) act on its runs.
    let (p, built) = dispatch_build("");
    let all = dispatch_exec(&p, built, "");
    assert(all.as_str() != "fail", "the machine's choice");
    // The masked features: the build's own baseline stays.
    // macOS x86_64 has `sse3` and macOS aarch64 has `dotprod`, so the `lo` row ("1") stays; Linux falls back to "0".
    let none = dispatch_exec(&p, built, "SC_CPU_OFF=0xFFFFFFFFFFFFFFFF");
    let mac = unsafe shim::sc_host_platform() == 1;
    assert(none.as_str() != "fail", "the run without features");
    assert(none.as_str() == pick(mac, "1", "0"), "the fallback");
    let hi = pick(a == 0, cpu::Feature::Avx2, cpu::Feature::I8mm) as u64;
    let off = dispatch_exec(&p, built, format("SC_CPU_OFF={}", 1u64 << hi).as_str());
    assert(off.as_str() != "fail", "the run without the first entry's feature");
    assert(off.as_str() != "2", "the next entry");
    if mac {
        assert(off.as_str() == "1", "the baseline lo entry stays");
    }
    assert(dispatch_run("--profile=release").as_str() == all.as_str(), "release");
}

// The steady state of a dispatching call inlines: one acquire load (aarch64 `ldar` or `ldapr`; on
// x86-64 a plain load) and the indirect call, with no fence; the first call is an outlined direct call.
@test
fn dispatch_needs_no_fence() {
    if !cli::has_cc() {
        return; // it reads the C compiler's assembly
    }
    // Each unit alone, as a large program builds: in one unit the C compiler sees the target and may
    // turn the indirect call into a compare and a branch.
    let _unit = cli::set_env("SC_UNITY_MAX", "0");
    let a = unsafe shim::sc_host_arch();
    if cli::on_wasm() || h::simd_lane() || a > 1 {
        return;
    }
    let src = "import std::cpu;\nimport std::cpu::detect as detect;\nstatic mut D: detect::Dispatch = detect::Dispatch::new();\nfn one(x: i32) i32 {\n    return x + 1;\n}\n@noinline\nfn run(x: i32) i32 {\n    return unsafe detect::dispatch::<fn(i32) i32, 1>(&mut unsafe D, [(cpu::Feature::Simd128, one)], one)(x);\n}\nfn main(args: Vector<str>) i32 {\n    return run(args.len() as i32) - 2;\n}\n";
    if a == 1 {
        h::expect_asm("aarch64", src, ["--profile=release"], "main__run", ["lda", "blr"], ["dmb"]);
    } else {
        h::expect_asm("x86-64", src, ["--profile=release"], "main__run", ["call"], ["mfence", "lock"]);
    }
}

const fn pick<T>(c: bool, a: T, b: T) T {
    if c {
        return a;
    }
    return b;
}

// The x86 query's decision: AVX needs OSXSAVE and the XCR0 SSE and AVX state bits; AVX-512 the opmask
// and ZMM state bits too, or the OS's own report (macOS); AVX10 its version; SHA512 (CPUID.(7,1):EAX bit
// 0) the AVX state; AMX-TILE and AMX-INT8 (CPUID.(7,0):EDX bits 24 and 25) the tile state (XCR0 bits 17
// and 18).
@test
fn x86_decision_needs_the_register_state() {
    let bit = fn(w: u64, f: cpu::Feature) bool {
        return (w >> f as u64 & 1) != 0;
    };
    let mut r: [u32; 8] = [0; 8];
    r[0] = 1 << 28 | 1 << 27 | 1 << 20; // avx, osxsave, sse4.2
    r[7] = 1; // sha512
    r[3] = 1 << 24 | 1 << 25; // amx-tile, amx-int8
    r[1] = 1 << 5 | 1 << 16 | 1 << 21; // avx2, avx512f, avx512ifma
    let w0 = unsafe sc_cpu::sc_cpu_x86_decide(&r[0], 0, 0);
    assert(
        bit(w0, cpu::Feature::Sse2) && bit(w0, cpu::Feature::Sse42) && !bit(w0, cpu::Feature::Avx) && !bit(
            w0,
            cpu::Feature::Sha512ni,
        ),
        "no state",
    );
    let w1 = unsafe sc_cpu::sc_cpu_x86_decide(&r[0], 6, 0);
    assert(
        bit(w1, cpu::Feature::Avx) && bit(w1, cpu::Feature::Avx2) && bit(w1, cpu::Feature::Sha512ni) && !bit(
            w1,
            cpu::Feature::Avx512f,
        ) && !bit(w1, cpu::Feature::Avx512ifma),
        "the AVX state",
    );
    let wz = unsafe sc_cpu::sc_cpu_x86_decide(&r[0], 0xE6, 0);
    assert(bit(wz, cpu::Feature::Avx512f) && bit(wz, cpu::Feature::Avx512ifma), "the ZMM state");
    assert(!bit(w1, cpu::Feature::AmxTile) && !bit(w1, cpu::Feature::AmxInt8), "no tile state");
    let wt = unsafe sc_cpu::sc_cpu_x86_decide(&r[0], 0x60006, 0);
    assert(bit(wt, cpu::Feature::AmxTile) && bit(wt, cpu::Feature::AmxInt8), "the tile state");
    assert(!bit(unsafe sc_cpu::sc_cpu_x86_decide(&r[0], 0x20006, 0), cpu::Feature::AmxInt8), "half the tile state");
    assert(bit(unsafe sc_cpu::sc_cpu_x86_decide(&r[0], 6, 1), cpu::Feature::Avx512f), "the OS's report");
    r[0] = 1 << 28 | 1 << 20;
    assert(!bit(unsafe sc_cpu::sc_cpu_x86_decide(&r[0], 0xE6, 1), cpu::Feature::Avx), "no OSXSAVE");
    r[0] = 1 << 28 | 1 << 27;
    r[4] = 1 << 19;
    r[6] = 1 << 18 | 2;
    let w2 = unsafe sc_cpu::sc_cpu_x86_decide(&r[0], 0xE6, 0);
    assert(bit(w2, cpu::Feature::Avx101) && bit(w2, cpu::Feature::Avx102), "AVX10.2");
    r[6] = 2;
    assert(!bit(unsafe sc_cpu::sc_cpu_x86_decide(&r[0], 0xE6, 0), cpu::Feature::Avx101), "no 512-bit form");
}

// On an x86-64 host: the detected set holds the baseline, an x86-64-v2 machine reports `cx16`, and
// `has_level` agrees with the level's members.
@test
fn x86_detection_reports_the_machine() {
    if unsafe shim::sc_host_arch() != 0 || h::simd_lane() {
        return;
    }
    let d = detect::detected();
    let v2 = d.has(cpu::Feature::Sse42) && d.has(cpu::Feature::Popcnt);
    let mut all = true;
    for f in cpu::X86_64_V3 {
        all = all && detect::has(f);
    }
    let mut all_v2p = true;
    for f in cpu::X86_64_V2_PLUS {
        all_v2p = all_v2p && detect::has(f);
    }
    let mut all_v3p = true;
    for f in cpu::X86_64_V3_PLUS {
        all_v3p = all_v3p && detect::has(f);
    }
    let mut all_v4p = true;
    for f in cpu::X86_64_V4_PLUS {
        all_v4p = all_v4p && detect::has(f);
    }
    assert(d.has(cpu::Feature::Sse2), "x86-64 baseline has SSE2");
    assert(!v2 || d.has(cpu::Feature::Cx16), "x86-64-v2 has CX16");
    assert(detect::has_level(cpu::Level::V3) == all, "has_level agrees with V3 features");
    assert(detect::has_level(cpu::Level::V2Plus) == all_v2p, "has_level agrees with V2+ features");
    assert(detect::has_level(cpu::Level::V3Plus) == all_v3p, "has_level agrees with V3+ features");
    assert(detect::has_level(cpu::Level::V4Plus) == all_v4p, "has_level agrees with V4+ features");
}

// LIR auto-vectorizer multiversioning (without `import std::simd`):
// - x86-64 emits `.__vl2` (AVX2) and `.__vl3` (AVX-512) for vectorizable loops, `.__vl2` for 8-float
//   SLP packs, skips redundant `.__vl1` on plain SSE2 float adds, and leaves pure scalar loops and
//   explicit `@target_feature` functions untouched. `--simd-dispatch=off` disables all tier cloning.
// - Linux ARM64 emits `.__vl2` (`dotprod`, `vdot`/`udot`) behind a zero-frame `__sc_simd_lv` jump stub
//   for widening byte dot products while emitting zero redundant clones for plain NEON float loops.
// - On native x86-64 and Linux ARM64 hosts, links and runs the release binary across all supported
//   `SC_SIMD_LEVEL` tiers plus default autodetection and verifies identical results.
@test
fn auto_vectorizer_multiversions_x64_and_arm64() {
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::cpu;

@noinline
fn add_f32(dst: []mut f32, a: []f32, b: []f32) {
    let n = dst.len().min(a.len()).min(b.len());
    for i in 0..n {
        dst[i] = a[i] + b[i];
    }
}

@noinline
fn dot_u8_wrap(a: []u8, b: []u8) u32 {
    let n = a.len().min(b.len());
    let mut s: u32 = 0;
    for i in 0..n {
        s = s.wrapping_add(a[i] as u32 * b[i] as u32);
    }
    return s;
}

@noinline
fn slp_add8(dst: &mut [f32; 8], a: &[f32; 8], b: &[f32; 8]) {
    dst[0] = a[0] + b[0];
    dst[1] = a[1] + b[1];
    dst[2] = a[2] + b[2];
    dst[3] = a[3] + b[3];
    dst[4] = a[4] + b[4];
    dst[5] = a[5] + b[5];
    dst[6] = a[6] + b[6];
    dst[7] = a[7] + b[7];
}

@noinline
fn scalar_fib(n: u64) u64 {
    let mut a: u64 = 0;
    let mut b: u64 = 1;
    for _ in 0..n {
        let t = a + b;
        a = b;
        b = t;
    }
    return a;
}

@arch(x86_64)
@target_feature(cpu::X86_64_V3)
@noinline
fn pinned_v3(dst: []mut f32, a: []f32, b: []f32) {
    let n = dst.len().min(a.len()).min(b.len());
    for i in 0..n {
        dst[i] = a[i] + b[i];
    }
}

fn main(args: Vector<str>) i32 {
    let mut dst: [f32; 37] = [0.0; 37];
    let mut a: [f32; 37] = [0.0; 37];
    let mut b: [f32; 37] = [0.0; 37];
    for i in 0..37usize {
        a[i] = (i as f32) + 1.0;
        b[i] = (37 - i) as f32;
    }
    add_f32(dst[0..37], a[0..37], b[0..37]);
    let mut sdst: [f32; 8] = [0.0; 8];
    let sa: [f32; 8] = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
    let sb: [f32; 8] = [8.0, 7.0, 6.0, 5.0, 4.0, 3.0, 2.0, 1.0];
    slp_add8(&mut sdst, &sa, &sb);
    let mut ua: [u8; 71] = [0; 71];
    let mut ub: [u8; 71] = [0; 71];
    for i in 0..71usize {
        ua[i] = ((i * 3 + 1) & 0xFF) as u8;
        ub[i] = ((i * 5 + 2) & 0xFF) as u8;
    }
    let d = dot_u8_wrap(ua[0..71], ub[0..71]);
    let mut ok = true;
    for i in 0..37usize {
        if dst[i] != 38.0 {
            ok = false;
        }
    }
    for i in 0..8usize {
        if sdst[i] != 9.0 {
            ok = false;
        }
    }
    // sum_{i=0}^{70} (3i+1)*(5i+2) mod 256 -> compute reference via scalar loop with non-const bound.
    let mut exp: u32 = 0;
    let m = 71usize + (args.len() - args.len());
    for i in 0..m {
        exp = exp.wrapping_add(((i * 3 + 1) & 0xFF) as u32 * ((i * 5 + 2) & 0xFF) as u32);
    }
    if d != exp || scalar_fib(10 + (args.len() - args.len()) as u64) != 55 {
        ok = false;
    }
    return if ok {
        0
    } else {
        1
    };
}
)",
    );
    let root = p.dir();
    let x64 = cli::superc_in(root, "inspect main.spc -O3 --target=linux --arch=x86_64 --opt-lir");
    assert(x64.ok(), "x86-64 inspect");
    assert(x64.out_has("@add_f32.__vl3") && x64.out_has("@add_f32.__vl2"), "x64 loop tiers v3 and v4");
    assert(!x64.out_has("@add_f32.__vl1"), "x64 loop skips redundant v2 clone");
    assert(x64.out_has("@slp_add8.__vl2") && !x64.out_has("@slp_add8.__vl3"), "x64 SLP emits v3 only");
    assert(!x64.out_has("@scalar_fib.__vl"), "scalar loop is not cloned");
    assert(!x64.out_has("@pinned_v3.__vl"), "pinned @target_feature is not cloned");

    let x64_off = cli::superc_in(
        root,
        "inspect main.spc -O3 --target=linux --arch=x86_64 --simd-dispatch=off --opt-lir --fn=add_f32",
    );
    assert(x64_off.ok() && !x64_off.out_has("__sc_simd_lv") && !x64_off.out_has("__vl"), "dispatch=off");

    let a64 = cli::superc_in(root, "inspect main.spc -O3 --target=linux --arch=aarch64 --opt-lir --asm");
    assert(a64.ok(), "linux aarch64 inspect");
    assert(
        a64.out_has("@dot_u8_wrap.__vl2") && a64.out_has("vdot.v4i32") && a64.out_has("udot "),
        "arm64 dotprod tier emits vdot/udot",
    );
    assert(
        !a64.out_has("@dot_u8_wrap.__vl1") && !a64.out_has("@dot_u8_wrap.__vl3") && !a64.out_has("@dot_u8_wrap.__vl4"),
        "arm64 dotprod skips non-beneficial tiers",
    );
    assert(!a64.out_has("@add_f32.__vl"), "arm64 plain NEON loop has zero redundant clones");

    // Native end-to-end execution across supported hardware tiers on x86-64 and Linux ARM64 hosts.
    let host_arch = unsafe shim::sc_host_arch();
    let host_os = unsafe shim::sc_host_platform();
    let can_run = host_arch == 0 && (host_os == 0 || host_os == 2) || host_arch == 1 && host_os == 0;
    if !can_run {
        return;
    }
    let rb = cli::superc_env_in(root, "SC_CG_VERIFY", "1", "release main.spc -o app --no-lint");
    assert(rb.ok(), "native release build");
    let app = format("{}/app", root);
    let def_run = cli::exe_env_in(&app, root, "SC_UNUSED_PROBE", "0", "");
    assert(def_run.ok(), "native auto-detected run");
    let max_lv: i32 = if host_arch == 0 {
        if detect::has_level(cpu::Level::V4Plus) {
            3
        } else if detect::has_level(cpu::Level::V3) {
            2
        } else if detect::has_level(cpu::Level::V2) {
            1
        } else {
            0
        }
    } else if detect::has(cpu::Feature::Dotprod) && detect::has(cpu::Feature::Fp16) && detect::has(cpu::Feature::Lse) && detect::has(
        cpu::Feature::Rcpc,
    ) {
        2
    } else if detect::has(cpu::Feature::Lse) && detect::has(cpu::Feature::Rcpc) {
        1
    } else {
        0
    };
    for lv in 0..max_lv + 1 {
        let r = cli::exe_env_in(&app, root, "SC_SIMD_LEVEL", format("{}", lv).as_str(), "");
        assert(r.ok(), "native forced tier run");
    }
}

@test
fn win_a64_simd_levels_emit_is_processor_feature_present() {
    let a64 = tgt::axis_index("aarch64", true);
    let win = tgt::axis_index("windows", false);
    let lin = tgt::axis_index("linux", false);
    let mut wp = loader::Package::new();
    wp.arch = a64;
    wp.build_target = win;
    wp.features = tgt::baseline(win, a64);
    wp.simd_levels_compute(win);
    assert(wp.simd_levels.len() == 2, "win_a64 populates two runtime tiers");
    assert(wp.simd_hwcap.len() == 0, "win_a64 keeps simd_hwcap empty when run_time_hwcap is all zeros");
    let zst = Vector::<u64>::new();
    let wlir = demit::native_registry_lir(&wp, &zst, "", false);
    assert(
        wlir.contains("sym @IsProcessorFeaturePresent fn global ext") && wlir.contains(
            "call.i32 @IsProcessorFeaturePresent(",
        ),
        "win_a64 emits IsProcessorFeaturePresent in native_registry",
    );
    assert(!wlir.contains("getauxval") && !wlir.contains("sc_cpu_words"), "win_a64 does not emit getauxval");

    let mut lp = loader::Package::new();
    lp.arch = a64;
    lp.build_target = lin;
    lp.features = tgt::baseline(lin, a64);
    lp.simd_levels_compute(lin);
    assert(lp.simd_levels.len() == 4 && lp.simd_hwcap.len() == 8, "linux_a64 populates simd_hwcap");
    let llir = demit::native_registry_lir(&lp, &zst, "", false);
    assert(
        llir.contains("sym @getauxval fn global ext") && !llir.contains("IsProcessorFeaturePresent"),
        "linux_a64 continues emitting getauxval",
    );
}

@test
fn vec_codegen_differs_covers_aligned_vector_ops() {
    let v4i32 = lir_ir::vec_type(lir_ir::T_I32, 4);
    let v4i64 = lir_ir::vec_type(lir_ir::T_I64, 4);
    let mut lo = lir_ir::Cpu::none();
    lo.vector = 16;
    let mut hi_dot = lo;
    hi_dot.dot_sum = true;
    let mut hi_pred = lo;
    hi_pred.vpred = true;
    let mut hi_sse = lo;
    hi_sse.sse41 = true;
    let mut hi_wide = lo;
    hi_wide.vector = 32;

    let mut b_sumw = lir_ir::Body::empty();
    b_sumw.insts.push(lir_ir::Inst { op: lir_ir::O_VSUMW, ty: v4i32, aux: 0, a: 0, b: 0, c: lir_ir::VNONE });
    assert(lrun::vec_codegen_differs(&b_sumw, lo, hi_dot), "O_VSUMW under vdot_diff");
    assert(!lrun::vec_codegen_differs(&b_sumw, lo, hi_pred), "O_VSUMW ignores unrelated vpred_diff");

    let masked_ops: [u8; 7] = [
        core::SIMD_LOAD_MASKED_PTR,
        core::SIMD_STORE_MASKED_PTR,
        core::SIMD_LOAD_MASKED,
        core::SIMD_STORE_MASKED,
        core::SIMD_COMPRESS,
        core::SIMD_COMPRESS_STORE,
        core::SIMD_EXPAND,
    ];
    for q in 0..7usize {
        let mut b_mask = lir_ir::Body::empty();
        let aux = (core::OP_SIMD + (unsafe masked_ops[q]) as u32) as u16;
        b_mask.insts.push(lir_ir::Inst { op: lir_ir::O_VOP, ty: v4i32, aux: aux, a: 0, b: 0, c: lir_ir::VNONE });
        assert(lrun::vec_codegen_differs(&b_mask, lo, hi_pred), "masked/compress/expand O_VOP under vpred_diff");
    }

    let sse_ops: [u8; 5] = [lir_ir::O_VEXTRACT, lir_ir::O_VINSERT, lir_ir::O_VUNZIP, lir_ir::O_VZIPLO, lir_ir::O_VZIPHI];
    for q in 0..5usize {
        let mut b_shuf = lir_ir::Body::empty();
        b_shuf.insts.push(lir_ir::Inst { op: unsafe sse_ops[q], ty: v4i32, aux: 0, a: 0, b: 0, c: lir_ir::VNONE });
        assert(lrun::vec_codegen_differs(&b_shuf, lo, hi_sse), "vector rearrange op under vsse_diff");
    }

    let vec_ops: [u8; 5] = [lir_ir::O_MUL, lir_ir::O_SEXT, lir_ir::O_ZEXT, lir_ir::O_TRUNC, lir_ir::O_SPLAT];
    for q in 0..5usize {
        let mut b_vec = lir_ir::Body::empty();
        b_vec.insts.push(lir_ir::Inst { op: unsafe vec_ops[q], ty: v4i32, aux: 0, a: 0, b: 0, c: lir_ir::VNONE });
        assert(lrun::vec_codegen_differs(&b_vec, lo, hi_sse), "vector-typed op under vsse_diff");
    }
    let mut b_scalar_mul = lir_ir::Body::empty();
    b_scalar_mul.insts.push(lir_ir::Inst { op: lir_ir::O_MUL, ty: lir_ir::T_I32, aux: 0, a: 0, b: 0, c: lir_ir::VNONE });
    assert(!lrun::vec_codegen_differs(&b_scalar_mul, lo, hi_sse), "scalar O_MUL does not trigger vsse_diff");

    let mut b_store_wide = lir_ir::Body::empty();
    b_store_wide.params.push(lir_ir::T_PTR);
    b_store_wide.params.push(v4i64);
    b_store_wide.insts.push(
        lir_ir::Inst {
            op: lir_ir::O_STORE,
            ty: lir_ir::T_NONE,
            aux: 0,
            a: lir_ir::VPARAM,
            b: lir_ir::VPARAM | 1,
            c: lir_ir::VNONE,
        },
    );
    assert(lrun::vec_codegen_differs(&b_store_wide, lo, hi_wide), "O_STORE of >lo.vector value differs");

    let mut b_store_narrow = lir_ir::Body::empty();
    b_store_narrow.params.push(lir_ir::T_PTR);
    b_store_narrow.params.push(v4i32);
    b_store_narrow.insts.push(
        lir_ir::Inst {
            op: lir_ir::O_STORE,
            ty: lir_ir::T_NONE,
            aux: 0,
            a: lir_ir::VPARAM,
            b: lir_ir::VPARAM | 1,
            c: lir_ir::VNONE,
        },
    );
    assert(!lrun::vec_codegen_differs(&b_store_narrow, lo, hi_wide), "O_STORE of <=lo.vector value matches");
}

@test
fn used_function_tier_clones_keep_cabi_and_prune_when_deduped() {
    // 1. Materializing a tier clone for an exported/`@used` function must preserve C-ABI (`used no_retain`)
    //    so raw tail-jump dispatch on Win64 keeps matching argument registers (`(%rcx)` / `(%rdx)`).
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "@used\n@noinline\n@export(\"used_add\")\nfn used_add(dst: []mut f32, a: []f32, b: []f32) {\n    let n = dst.len().min(a.len()).min(b.len());\n    for i in 0..n {\n        dst[i] = a[i] + b[i];\n    }\n}\nfn main() i32 {\n    return 0;\n}\n",
    );
    let ra = cli::superc_in(p.dir(), "inspect main.spc -O3 --target=windows --arch=x86_64 --asm --fn=used_add.__vl2");
    assert(
        ra.ok() && ra.out_has("8(%rcx)") && ra.out_has("8(%rdx)") && ra.out_has("8(%r8)"),
        "Win64 tier clone of exported fn reads slice params by pointer under Win64 C ABI",
    );

    // 2. Directly verify `dedup_dispatch` + `prune_own_internal` drops an unreferenced `used no_retain`
    //    synth clone while keeping the `@used` original alive.
    let src = "lir ptr 8\nsym @__sc_simd_lv data global ext\nsym @orig fn local used\nsym @orig.__vl1 fn local used no_retain\nfn @orig\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = symaddr @__sc_simd_lv\n  v2 = aload.i8 v1 relaxed\n  v3 = iconst.i8 1\n  v4 = icmp.uge v2, v3\n  br v4, b1, b2\nb1:\n  v5 = call.i32 @orig.__vl1(v0) : (i32) -> i32\n  ret v5\nb2:\n  v6 = iconst.i32 1\n  v7 = add.i32 v0, v6\n  ret v7\nfn @orig.__vl1\n  sig (i32) -> i32\nb0(v0: i32):\n  v1 = iconst.i32 1\n  v2 = add.i32 v0, v1\n  ret v2\n";
    let mut err = String::new();
    let mut pk = lparse::parse(src, &mut err).unwrap();
    let orig_s = pk.symbol("orig", lir_ir::SK_FUNC);
    let clone_s = pk.symbol("orig.__vl1", lir_ir::SK_FUNC);
    pk.syms.index_mut(orig_s as usize).own = true;
    pk.syms.index_mut(orig_s as usize).internal = true;
    pk.syms.index_mut(clone_s as usize).own = true;
    pk.syms.index_mut(clone_s as usize).internal = true;
    pk.syms.index_mut(clone_s as usize).synth = true;
    let mut finals = Vector::<Option<Box<lir_ir::Body>>>::new();
    for _ in 0..pk.bodies.len() {
        finals.push(Option::<Box<lir_ir::Body>>::None);
    }
    let mut opt = lopt::Opt::new();
    lopt::dedup_dispatch(&mut pk, &mut finals, pk.bodies.len() as u32, &mut opt);
    lopt::prune_own_internal(&mut pk, &finals, false);
    assert(pk.syms[orig_s as usize].def != lir_ir::NONE, "@used original survives pruning");
    assert(pk.syms[clone_s as usize].def == lir_ir::NONE, "deduplicated synth tier clone is pruned");
}
