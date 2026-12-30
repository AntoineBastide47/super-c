// LIR optimizer tests for SIMD vector and floating-point rewrites.
import tests::codegen::lir_opt_test::helpers as *;
import lir::ir as *;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;
import tests::harness as h;
import tests::cli_harness as cli;
import target::table as tgt;
import std::cpu;
import std::cpu::detect as detect;

// `copysign(1.0, x) < 0.0` (`f32::is_sign_negative` as `copysign_bits` expands it) is the test of `x`'s sign
// bit, `> 0.0` its negation, on any `x`: zeros, NaNs and infinities of either sign. A constant's bits read
// as a float, and the float negated, are constants.
@test
fn a_copysign_test_of_zero_is_a_sign_bit_test() {
    let src = M"(lir ptr 8
sym @neg fn global noinline
sym @pos fn global noinline
fn @neg
  sig (f32) -> i8
b0(v0: f32):
  v1 = fconst.f32 0x3f800000
  v2 = bitcast.i32 v1
  v3 = iconst.i32 2147483647
  v4 = and.i32 v2, v3
  v5 = bitcast.i32 v0
  v6 = iconst.i32 -2147483648
  v7 = and.i32 v5, v6
  v8 = or.i32 v4, v7
  v9 = bitcast.f32 v8
  v10 = fconst.f32 0x0
  v11 = fcmp.olt v9, v10
  ret v11
fn @pos
  sig (f32) -> i8
b0(v0: f32):
  v1 = iconst.i32 1073741824
  v2 = bitcast.i32 v0
  v3 = iconst.i32 -2147483648
  v4 = and.i32 v2, v3
  v5 = or.i32 v1, v4
  v6 = bitcast.f32 v5
  v7 = fconst.f32 0x80000000
  v8 = fneg.f32 v7
  v9 = fcmp.ogt v6, v8
  ret v9
)";
    let (b, a) = optimized(src);
    for f in ["neg", "pos"] {
        let t = text_of(&a, f);
        assert(!t.contains("fcmp") && !t.contains("bitcast.f32") && !t.contains("fneg"), t.as_str());
    }
    let xs: [u64; 8] = [0x80000000, 0, 0x7FC00000, 0xFFC00000, 0x7F800000, 0xFF800000, 0xBF800000, 0x00000001];
    for k in 0..8usize {
        let args: []u64 = [unsafe xs[k]];
        let neg = unsafe xs[k] >> 31;
        same_result(&b, &a, "neg", args, neg);
        same_result(&b, &a, "pos", args, 1 - neg);
    }
}

// A release build's vectorized loop interleaves the target's count of vector copies: its first vector
// loop's block loads 2 vectors per pass on wasm32 (each copy is module size), arm64 Linux, and x86-64
// Linux, and 4 on arm64 macOS (Apple cores). On wasm32, the same release build also splits 128-bit
// products into 64-bit words (`Package.pairs`), lowers range switches to compares, and keeps signed
// quotients by 4. The link may fail without the target's sysroot; the optimizer prints before it.
@test
fn vector_loops_interleave_the_targets_copies() {
    let src = "@noinline\nfn xt_vsum(s: []u32) u32 {\n    let mut t: u32 = 0;\n    for i in 0..s.len() {\n        t = t.wrapping_add(s[i]);\n    }\n    return t;\n}\n\n@noinline\nfn xt_mh(a: u64, b: u64) u64 {\n    return ((a as u128 * b as u128) >> 64) as u64;\n}\n\n@noinline\nfn xt_cls(c: u8) u8 {\n    return switch c {\n        97..=122 => 1,\n        65..=90 => 1,\n        48..=57 => 2,\n        32 | 9 | 10 => 3,\n        _ => 0,\n    };\n}\n\n@noinline\nfn xt_q4(x: i32) i32 {\n    return x / 4;\n}\n\nfn main(args: Vector<str>) i32 {\n    let n = args.len() as u64;\n    let v: [u32; 3] = [1, 2, n as u32];\n    return xt_vsum(v[0..3]) as i32 - 4 + (xt_mh(n, n) + xt_cls(n as u8) as u64) as i32 + xt_q4(n as i32);\n}\n";
    let cases: [(str, u32); 4] = [
        ("--target=wasm", 2),
        ("--target=linux --arch=aarch64", 2),
        ("--target=linux --arch=x86_64", 2),
        ("--target=macos --arch=aarch64", 4),
    ];
    for k in 0..4usize {
        let (flags, want) = unsafe cases[k];
        let p = cli::proj_new();
        p.mkfile("main.spc", src);
        let r = cli::superc_env_in(
            p.dir(),
            "SC_LIR_PRINT",
            "xt_",
            format("build --profile=release {} main.spc -o app", flags).as_str(),
        );
        // The root module's names take its prefix when the build has another program module.
        let f0 = printed(r.text(), "xt_vsum");
        let f = if f0.len() != 0 {
            f0
        } else {
            printed(r.text(), "main__xt_vsum")
        };
        let at = f.find("load.v4i32");
        if at < 0 {
            r.show();
        }
        assert(at >= 0, flags);
        let rest = f.slice(at as usize, f.len());
        let block = rest.slice(0, rest.find("br ") as usize);
        let mut n: u32 = 0;
        for l in block.lines() {
            n += l.contains("load.v4i32") as u32;
        }
        assert_eq(n, want);
        if k == 0 {
            let names: [str; 3] = ["xt_mh", "xt_cls", "xt_q4"];
            for j in 0..3usize {
                let w0 = printed(r.text(), unsafe names[j]);
                let wf = if w0.len() != 0 {
                    w0
                } else {
                    printed(r.text(), format("main__{}", unsafe names[j]).as_str())
                };
                let ok = if j == 0 {
                    wf.contains("mulhu.i64") && !wf.contains("i128")
                } else if j == 1 {
                    !wf.contains("switch") && wf.contains("icmp.ule")
                } else {
                    wf.contains("sdiv.i32")
                };
                if !ok {
                    r.show();
                }
                assert(ok, unsafe names[j]);
            }
        }
    }
}

// Loops of C float functions: `max` and `min` reductions, `mul_add`, `floor` and `abs` per element. Built in
// release, the reductions keep a lane per extreme (`vop.max`, `vop.min`) and take the lanes into one by
// halves (lane swaps, `vop.swizzle`), `mul_add` is a fused multiply-add
// per lane (`vop.fma`), `floor` and `abs` lanes too; their results match the debug build's calls bit for
// bit, through NaNs and zeros of both signs at every position and length.
const FLOAT_CALLS: str = M"(@noinline
fn fl_top(s: []f32, m0: f32) f32 {
    let mut m = m0;
    for i in 0..s.len() {
        m = m.max(s[i]);
    }
    return m;
}

@noinline
fn fl_low(s: []f64) f64 {
    let mut m: f64 = 1.0e300;
    for i in 0..s.len() {
        m = s[i].min(m);
    }
    return m;
}

@noinline
fn fl_fused(s: []mut f64, a: f64, b: f64) {
    for i in 0..s.len() {
        s[i] = s[i].mul_add(a, b);
    }
}

@noinline
fn fl_round(s: []mut f32) {
    for i in 0..s.len() {
        s[i] = (s[i] * 0.3).floor().abs();
    }
}

fn main() i32 {
    let odd: [f32; 4] = [f32::NAN, -0.0, 0.0, -3.5];
    let mut h: u64 = 0;
    for n in 0..41usize {
        for k in 0..4usize {
            let mut a = Vector::<f32>::new();
            let mut d = Vector::<f64>::new();
            for i in 0..n {
                let v = if (i * 7 + k) % 5 == 0 {
                    odd[(i + k) % 4]
                } else {
                    ((i * 13 + k * 5) % 17) as f32 - 8.0
                };
                a.push(v);
                d.push(v as f64 * 0.75);
            }
            h = h.wrapping_mul(31) ^ fl_top(&a, odd[k]).to_bits() as u64;
            h = h.wrapping_mul(31) ^ fl_low(&d).to_bits();
            fl_fused(&mut d, 1.0 / 3.0, -0.0);
            fl_round(&mut a);
            for i in 0..n {
                h = h.wrapping_mul(31) ^ d[i].to_bits();
                h = h.wrapping_mul(31) ^ a[i].to_bits() as u64;
            }
        }
    }
    println("{}", h);
    return 0;
}
)";

@test
fn float_function_loops_vectorize_with_the_calls_results() {
    let base = h::diff_build(FLOAT_CALLS, ["--profile=debug"]);
    assert(base.built, base.diag.as_str());
    let host_a64 = tgt::isa(tgt::host_isa()).name == "aarch64" && !h::simd_lane();
    let rel = if host_a64 {
        agrees("float function loops", &base, ["--profile=release", "SC_LIR_PRINT=fl_"])
    } else {
        agrees("float function loops", &base, ["--profile=release"])
    };
    if cli::on_wasm() {
        return;
    }
    // x86-64 runs its packed forms at each level: SSE2's (the roundings stay calls), SSE4.1's ROUNDPS, AVX2's
    // and FMA3's. Not on the vector lane, which builds every program for wasm32.
    let x86 = tgt::isa(tgt::host_isa()).name == "x86_64" && !h::simd_lane();
    if x86 && detect::has_level(cpu::Level::V2) {
        let _ = agrees("float function loops, x86-64-v2", &base, ["--profile=release", "--target-cpu=x86-64-v2"]);
    }
    if x86 && detect::has_level(cpu::Level::V3) {
        let _ = agrees("float function loops, x86-64-v3", &base, ["--profile=release", "--target-cpu=x86-64-v3"]);
    }
    // The lanes of arm64 and of each x86-64 level (a cross build prints its bodies before its link).
    let a = if host_a64 {
        rel
    } else {
        float_calls_printed("--target=macos --arch=aarch64")
    };
    // Each vector exit takes its lanes into one by lane swaps, then calls once.
    let top = String::from_str(printed(&a, "fl_top"));
    let ok = top.contains("lanes [2, 3, 0, 1]") && top.contains("lanes [1, 0, 3, 2]") && count_of(&top, "@fmaxf(") <= 3 && printed(
        &a,
        "fl_top",
    ).contains("vop.max.num") && printed(&a, "fl_low").contains("vop.min.num") && printed(&a, "fl_fused").contains(
        "vop.fma",
    ) && !printed(&a, "fl_fused").contains("call") && printed(&a, "fl_round").contains("vop.floor") && printed(
        &a,
        "fl_round",
    ).contains("vop.abs");
    let x1 = float_calls_printed("--target=linux --arch=x86_64 --target-cpu=x86-64");
    let x2 = float_calls_printed("--target=linux --arch=x86_64 --target-cpu=x86-64-v2");
    let x3 = float_calls_printed("--target=linux --arch=x86_64 --target-cpu=x86-64-v3");
    let ox = printed(&x1, "fl_top").contains("vop.max.num") && printed(&x1, "fl_low").contains("vop.min.num") && !printed(
        &x1,
        "fl_round",
    ).contains("vop.floor") && printed(&x2, "fl_round").contains("vop.floor") && printed(&x2, "fl_round").contains(
        "vop.abs",
    ) && !printed(&x2, "fl_fused").contains("vop.fma") && printed(&x3, "fl_fused").contains("vop.fma");
    if !ok || !ox {
        eprintln("{}\n{}\n{}\n{}", a.as_str(), x1.as_str(), x2.as_str(), x3.as_str());
    }
    assert(ok, "arm64: the reductions keep lanes; the fused multiply-adds, floors and absolute values are lanes");
    assert(ox, "x86-64: the same, the floors with SSE4.1 and the fused multiply-adds with FMA3 alone");
}

// Assert that FLOAT_CALLS built with `opts` gives the output of its build `base`, returning its diagnostics.
fn agrees(label: str, base: &h::DiffBuild, opts: []str) String {
    let b = h::diff_build(FLOAT_CALLS, opts);
    let d = if b.built {
        h::same_runs(base, &b, [""])
    } else {
        format("the program does not build:\n{}", b.diag.as_str())
    };
    if d.len() != 0 {
        eprintln("{}: {}", label, d.as_str());
    }
    assert(d.len() == 0, label);
    return String::from_str(&b.diag);
}

// What the release build of FLOAT_CALLS in a fresh project prints of its bodies `fl_*` (`SC_LIR_PRINT`),
// with target flags `flags`.
fn float_calls_printed(flags: str) String {
    let p = cli::proj_new();
    p.mkfile("main.spc", FLOAT_CALLS);
    let args = format("build -O2 {} main.spc -o app", flags);
    let r = cli::superc_env_in(p.dir(), "SC_LIR_PRINT", "fl_", &args);
    return String::from_str(r.text());
}

// The evaluator's binary16 conversions (`htof`, `ftoh`) agree with `std::float`'s limb code: every
// encoding widened, and each finite one's value, its midpoints to its neighbours and the floats next to
// those rounded, a NaN as a NaN.
@test
fn the_evaluator_converts_binary16_as_std_does() {
    for h in 0u32..65536 {
        let x = f16::from_raw(UInt::<16>::from_u64(h));
        let w = leval::half_to_f32_bits(h);
        if x.is_nan() {
            assert((w & 0x7FFFFFFF) > 0x7F800000, "a NaN widens to a NaN");
            continue;
        }
        assert_eq(w, f32_bits(x.to_f32()));
        if (h & 0x7C00) == 0x7C00 {
            continue;
        }
        let lo = x.to_f32();
        let hi = if (h & 0x7FFF) == 0x7BFF {
            65536.0f32
        } else {
            f16::from_raw(UInt::<16>::from_u64(h as u64 + 1)).to_f32()
        };
        let mid = (lo + hi) / 2.0;
        let probes: []f32 = [
            lo,
            mid,
            f32_from_bits(f32_bits(mid) - 1),
            f32_from_bits(f32_bits(mid) + 1),
            (lo + mid) / 2.0,
        ];
        for k in 0..probes.len() {
            let v = probes[k];
            assert_eq(leval::f32_bits_to_half(f32_bits(v)) as u64, f16::from_f32(v).to_raw().to_u64());
        }
    }
}

// A branch whose two sides each return a value computed by a few speculable instructions returns the
// select of the two (`max`, `abs`, and a nested `clamp`); a side with a call stays a branch (`call`).
// A float division by a power of 2 whose reciprocal is normal is a product by that reciprocal (`x / 2.0`
// is `x * 0.5`, `x / 4.0f` is `x * 0.25f`, `x / 2^-1022` is `x * 2^1022`); by 3, whose reciprocal is
// inexact, or by 2^1023, whose reciprocal is subnormal, it stays a division.
@test
fn float_divisions_by_powers_of_two_are_products() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @half fn global
sym @quarter fn global
sym @tiny fn global
sym @third fn global
sym @huge fn global
fn @half
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x4000000000000000
  v2 = fdiv.f64 v0, v1
  ret v2
fn @quarter
  sig (f32) -> f32
b0(v0: f32):
  v1 = fconst.f32 0x40800000
  v2 = fdiv.f32 v0, v1
  ret v2
fn @tiny
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x0010000000000000
  v2 = fdiv.f64 v0, v1
  ret v2
fn @third
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x4008000000000000
  v2 = fdiv.f64 v0, v1
  ret v2
fn @huge
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x7fe0000000000000
  v2 = fdiv.f64 v0, v1
  ret v2
)",
    );
    let h = text_of(&a, "half");
    assert(h.contains("fmul.f64") && h.contains("0x3fe0000000000000") && !h.contains("fdiv"), h.as_str());
    let q = text_of(&a, "quarter");
    assert(q.contains("fmul.f32") && q.contains("0x3e800000"), q.as_str());
    let y = text_of(&a, "tiny");
    assert(y.contains("fmul.f64") && y.contains("0x7fd0000000000000"), y.as_str());
    let d = text_of(&a, "third");
    assert(d.contains("fdiv.f64"), d.as_str());
    let g = text_of(&a, "huge");
    assert(g.contains("fdiv.f64"), g.as_str());
    let _ = b;
}

// The float rewrites `-ffast-math` allows: `x * 1` and `x + 0` go, a division by a constant becomes a
// product by its reciprocal, two constants of an addition chain fold, and a product added becomes one
// fused multiply-add, but for a loop's accumulator, and so does a product less a constant or a constant
// less a product by a constant; none happens without its flag (but the product by the reciprocal of 4,
// which is exact). The values are exact, so the results agree.
@test
fn fast_math_rewrites_float_arithmetic_only_when_allowed() {
    let src = M"(lir ptr 8
sym @f fn global
sym @h fn global
sym @g fn global
sym @acc fn global
sym @sub fn global
fn @f
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x3ff0000000000000
  v2 = fconst.f64 0x0
  v3 = fconst.f64 0x4010000000000000
  v4 = fmul.f64 v0, v1
  v5 = fadd.f64 v4, v2
  v6 = fdiv.f64 v5, v3
  ret v6
fn @h
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x3ff0000000000000
  v2 = fadd.f64 v0, v1
  v3 = fadd.f64 v2, v1
  ret v3
fn @g
  sig (f64, f64, f64) -> f64
b0(v0: f64, v1: f64, v2: f64):
  v3 = fmul.f64 v0, v1
  v4 = fadd.f64 v3, v2
  ret v4
fn @acc
  sig (f64, i64) -> f64
b0(v0: f64, v1: i64):
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = fconst.f64 0x0
  jmp b1(v2, v4)
b1(v5: i64, v6: f64):
  v7 = icmp.ult v5, v1
  br v7, b2, b3
b2:
  v8 = sitofp.f64 v5
  v9 = fmul.f64 v8, v0
  v10 = fadd.f64 v9, v6
  v11 = add.i64 v5, v3
  jmp b1(v11, v10)
b3:
  ret v6
fn @sub
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = fconst.f64 0x3fe8000000000000
  v3 = fconst.f64 0x4000000000000000
  v4 = fmul.f64 v0, v1
  v5 = fsub.f64 v4, v2
  v6 = fmul.f64 v3, v0
  v7 = fsub.f64 v1, v6
  v8 = fadd.f64 v5, v7
  ret v8
)";
    let all = FM_ASSOC | FM_RECIP | FM_FINITE | FM_NSZ | FM_CONTRACT;
    let (b, a) = optimized_fm(src, all, true);
    let f = text_of(&a, "f");
    assert(
        !f.contains("fdiv") && !f.contains("fadd") && f.contains("fmul.f64 v0, v1") && f.contains("0x3fd0000000000000"),
        f.as_str(),
    );
    let h = text_of(&a, "h");
    assert(h.contains("0x4000000000000000") && count_of(&h, "fadd") == 1, h.as_str());
    let g = text_of(&a, "g");
    assert(g.contains("fma.f64") && !g.contains("fadd"), g.as_str());
    let acc = text_of(&a, "acc");
    assert(!acc.contains("fma") && acc.contains("fmul") && acc.contains("fadd"), acc.as_str());
    // 2 * (0 + 1 + 2) = 6.
    let two3: []u64 = [0x4000000000000000, 3];
    same_result(&b, &a, "acc", two3, 0x4018000000000000);
    let sb = text_of(&a, "sub");
    assert(!sb.contains("fsub") && sb.contains("0xbfe8000000000000") && sb.contains("0xc000000000000000"), sb.as_str());
    // (2 * 3 - 0.75) + (3 - 2 * 2) = 4.25.
    let two_three: []u64 = [0x4000000000000000, 0x4008000000000000];
    same_result(&b, &a, "sub", two_three, 0x4011000000000000);
    let eight: []u64 = [0x4020000000000000];
    // 8 / 4 = 2; 8 + 1 + 1 = 10.
    same_result(&b, &a, "f", eight, 0x4000000000000000);
    same_result(&b, &a, "h", eight, 0x4024000000000000);
    // 2 * 3 + 4 = 10.
    let abc: []u64 = [0x4000000000000000, 0x4008000000000000, 0x4010000000000000];
    same_result(&b, &a, "g", abc, 0x4024000000000000);
    let (_, plain) = optimized_fm(src, 0, true);
    assert(text_of(&plain, "f").contains("fadd") && text_of(&plain, "g").contains("fadd"), "no flag, no rewrite");
    let (_, nofma) = optimized_fm(src, all, false);
    assert(!text_of(&nofma, "g").contains("fma"), "no fused multiply-add on the processor");
}

// Lane operations of two constant vectors (a splat of a constant, a wide constant) are a wide constant,
// lane by lane and wrapping: a product, a difference, a sum, an `and`, an `or`.
@test
fn lane_operations_of_constants_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @lanes fn global noinline
fn @lanes
  sig () -> i64
  slot s0 size 16 align 4
b0:
  v0 = iconst.i32 -3
  v1 = splat.v4i32 v0
  v2 = wconst.v4i32 0x200000001, 0x7fffffff80000000
  v3 = mul.v4i32 v1, v2
  v4 = sub.v4i32 v3, v2
  v5 = add.v4i32 v4, v1
  v6 = and.v4i32 v5, v2
  v7 = or.v4i32 v6, v4
  v8 = slotaddr s0
  store v7, v8 align 4
  v9 = load.i64 v8 align 3
  v10 = load.i64 v8+8 align 3
  v11 = xor.i64 v9, v10
  ret v11
)",
    );
    let l = text_of(&a, "lanes");
    assert(!l.contains(".v4i32 v"), l.as_str());
    let none: []u64 = [];
    same_result(&b, &a, "lanes", none, 0xFFFFFFFD7FFFFFFD);
}

// Four stores to consecutive addresses of sums of loads from consecutive addresses become one vector
// store of one vector sum of two vector loads (`lir::slp`).
@test
fn consecutive_stores_of_sums_become_vectors() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr) -> i32
b0(v0: ptr, v1: ptr):
  v2 = load.i32 v1 align 2
  v3 = load.i32 v1+4 align 2
  v4 = load.i32 v1+8 align 2
  v5 = load.i32 v1+12 align 2
  v6 = load.i32 v1+16 align 2
  v7 = load.i32 v1+20 align 2
  v8 = load.i32 v1+24 align 2
  v9 = load.i32 v1+28 align 2
  v10 = add.i32 v2, v6
  v11 = add.i32 v3, v7
  v12 = add.i32 v4, v8
  v13 = add.i32 v5, v9
  store v10, v0 align 2
  store v11, v0+4 align 2
  store v12, v0+8 align 2
  store v13, v0+12 align 2
  v14 = load.i32 v0+8 align 2
  ret v14
fn @top
  sig (i32) -> i32
  slot s0 size 32 align 4
  slot s1 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i32 1
  v4 = add.i32 v0, v3
  store v0, v1+8 align 2
  store v4, v1+24 align 2
  v5 = call.i32 @f(v2, v1) : (ptr, ptr) -> i32
  ret v5
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.v4i32") == 1 && count_of(&t, "load.v4i32") == 2 && count_of(&t, "store ") == 1, t.as_str());
    let x: []u64 = [20];
    same_result(&b, &a, "top", x, 41);
}

// A slot stored as vectors and read as the pairs across their halves (8 bytes in) is promoted: a pair
// is one vector's lane 1 and the next one's lane 0 (`lir::promote`), one `shuffle` once packed.
@test
fn a_vector_load_across_two_vector_fields_is_promoted() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr) -> i64
  slot s0 size 48 align 4
b0(v0: ptr, v1: ptr):
  v2 = load.v2i64 v1 align 3
  v3 = load.v2i64 v1+16 align 3
  v4 = slotaddr s0
  v5 = add.v2i64 v2, v3
  v6 = sub.v2i64 v3, v2
  v7 = xor.v2i64 v3, v2
  store v5, v4 align 3
  store v6, v4+16 align 3
  store v7, v4+32 align 3
  v8 = load.v2i64 v4+8 align 3
  v9 = load.v2i64 v4+24 align 3
  v10 = xor.v2i64 v8, v2
  v11 = add.v2i64 v9, v3
  store v10, v0 align 3
  store v11, v0+16 align 3
  v12 = load.i64 v0+8 align 3
  ret v12
fn @top
  sig (i64) -> i64
  slot s0 size 32 align 4
  slot s1 size 32 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 5
  v4 = mul.i64 v0, v3
  v5 = add.i64 v0, v3
  v6 = sub.i64 v4, v0
  store v0, v1 align 3
  store v4, v1+8 align 3
  store v5, v1+16 align 3
  store v6, v1+24 align 3
  v7 = call.i64 @f(v2, v1) : (ptr, ptr) -> i64
  v8 = load.i64 v2 align 3
  v9 = xor.i64 v7, v8
  ret v9
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(!t.contains("slot") && !t.contains("vinsert") && t.contains("vop.shuffle"), t.as_str());
    let x: []u64 = [20];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("top"), x);
    same_result(&b, &a, "top", x, r.value);
}

// Scalars inserted into every lane of a vector pack (`lir::slp`'s insert seeds): sums of two vectors'
// lanes, lane by lane, are their vector sum; lanes taken across two vectors are their `shuffle`; secret
// marks on each lane are one on the vector. No insert is left.
@test
fn inserts_of_lane_operations_become_vector_operations() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v2i64 v1 align 3
  v3 = load.v2i64 v1+16 align 3
  v4 = add.v2i64 v2, v3
  v5 = xor.v2i64 v2, v3
  v6 = vextract.0.i64 v4
  v7 = vextract.1.i64 v4
  v8 = vextract.0.i64 v5
  v9 = vextract.1.i64 v5
  v10 = add.i64 v6, v8
  v11 = add.i64 v7, v9
  v12 = wconst.v2i64 0x0, 0x0
  v13 = vinsert.0.v2i64 v12, v10
  v14 = vinsert.1.v2i64 v13, v11
  store v14, v0 align 3
  v15 = vinsert.0.v2i64 v12, v7
  v16 = vinsert.1.v2i64 v15, v8
  store v16, v0+16 align 3
  v17 = secret.i64 v6
  v18 = secret.i64 v7
  v19 = vinsert.0.v2i64 v12, v17
  v20 = vinsert.1.v2i64 v19, v18
  v21 = xor.v2i64 v20, v5
  store v21, v0+32 align 3
  v22 = load.i64 v0+40 align 3
  ret v22
fn @top
  sig (i64) -> i64
  slot s0 size 32 align 4
  slot s1 size 48 align 4
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 3
  v4 = mul.i64 v0, v3
  v5 = add.i64 v0, v3
  v6 = sub.i64 v4, v0
  store v0, v1 align 3
  store v4, v1+8 align 3
  store v5, v1+16 align 3
  store v6, v1+24 align 3
  v7 = call.i64 @f(v2, v1) : (ptr, ptr) -> i64
  v8 = load.i64 v2 align 3
  v9 = load.i64 v2+16 align 3
  v10 = load.i64 v2+24 align 3
  v11 = xor.i64 v7, v8
  v12 = add.i64 v11, v9
  v13 = sub.i64 v12, v10
  ret v13
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(
        !t.contains("vinsert") && count_of(&t, "add.v2i64") == 2 && t.contains("vop.shuffle") && t.contains(
            "secret.v2i64",
        ),
        t.as_str(),
    );
    let x: []u64 = [20];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("top"), x);
    same_result(&b, &a, "top", x, r.value);
}

// A loop's carried scalars inserted into a vector each round, and passed back as that round's result's
// lanes, are one vector parameter (`lir::slp`: the inserts' pack is the block's parameters, the back edge's
// arguments the result's lanes, the entry's a gather).
@test
fn carried_lanes_of_a_vector_become_a_vector_parameter() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @g fn global
fn @g
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  jmp b1(v0, v1, v3)
b1(v5: i64, v6: i64, v7: i64):
  v8 = wconst.v2i64 0x0, 0x0
  v9 = vinsert.0.v2i64 v8, v5
  v10 = vinsert.1.v2i64 v9, v6
  v11 = add.v2i64 v10, v10
  v12 = xor.v2i64 v11, v10
  v13 = vextract.0.i64 v12
  v14 = vextract.1.i64 v12
  v15 = add.i64 v7, v4
  v16 = icmp.ult v15, v2
  br v16, b1(v13, v14, v15), b2
b2:
  v17 = xor.i64 v13, v14
  ret v17
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "g");
    // The entry's arguments gather into the vector (splat + insert there), the loop's lanes none.
    assert(
        count_of(&t, "vinsert") == 1 && t.contains("splat.v2i64") && t.contains(": v2i64, ") && !t.contains(
            "b1(v8: i64",
        ),
        t.as_str(),
    );
    let x: []u64 = [3, 5, 9];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("g"), x);
    same_result(&b, &a, "g", x, r.value);
}

// The field-wise sum `o.x = a.x + b.x; o.y = a.y + b.y; ..` loads each lane between the stores: an
// exclusive referent's stores and read-only referents' loads touch different bytes (`Slp::apart`), so
// they pack as one vector store of a sum of two vector loads. Without the references' classes `o` may be
// `a` moved by a lane, and the stores and loads keep their order: `top2` passes such pointers.
@test
fn field_wise_sums_pack_across_the_loads_between_their_stores() {
    let body = M"(b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i32 v1 align 2
  v4 = load.i32 v2 align 2
  v5 = add.i32 v3, v4
  store v5, v0 align 2
  v6 = load.i32 v1+4 align 2
  v7 = load.i32 v2+4 align 2
  v8 = add.i32 v6, v7
  store v8, v0+4 align 2
  v9 = load.i32 v1+8 align 2
  v10 = load.i32 v2+8 align 2
  v11 = add.i32 v9, v10
  store v11, v0+8 align 2
  v12 = load.i32 v1+12 align 2
  v13 = load.i32 v2+12 align 2
  v14 = add.i32 v12, v13
  store v14, v0+12 align 2
  ret
)";
    let tops = M"(fn @top
  sig (i32) -> i32
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i32 3
  v5 = add.i32 v0, v4
  store v0, v2 align 2
  store v5, v2+4 align 2
  store v0, v2+8 align 2
  store v5, v2+12 align 2
  store v5, v3 align 2
  store v5, v3+4 align 2
  store v0, v3+8 align 2
  store v0, v3+12 align 2
  call @f(v1, v2, v3) : (ptr, ptr, ptr) -> void
  v6 = load.i32 v1+4 align 2
  v7 = load.i32 v1+8 align 2
  v8 = add.i32 v6, v7
  ret v8
fn @top2
  sig (i32) -> i32
  slot s0 size 32 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = ptradd v1+4
  store v0, v1 align 2
  store v0, v1+4 align 2
  store v0, v1+8 align 2
  store v0, v1+12 align 2
  store v0, v1+16 align 2
  call @f(v2, v1, v1) : (ptr, ptr, ptr) -> void
  v3 = load.i32 v1+16 align 2
  ret v3
)";
    let head = "lir ptr 8\nsym @f fn global noinline\nsym @top fn global\nsym @top2 fn global\nfn @f\n  sig (ptr, ptr, ptr) -> void\n";
    let refs = format("{}  ref p0 16 noalias\n  ref p1 16 readonly\n  ref p2 16 readonly\n{}{}", head, body, tops);
    let (b, a) = optimized_with(&refs, 0, false, 4);
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.v4i32") == 1 && count_of(&t, "load.v4i32") == 2 && count_of(&t, "store ") == 1, t.as_str());
    let x: []u64 = [20];
    same_result(&b, &a, "top", x, 86);
    // Each lane doubles the lane before it, which the store before wrote: 20 << 4.
    let plain = format("{}{}{}", head, body, tops);
    let (b2, a2) = optimized_with(&plain, 0, false, 4);
    let t2 = text_of(&a2, "f");
    assert(!t2.contains("v4i32"), t2.as_str());
    same_result(&b2, &a2, "top2", x, 320);
}

// Stores written from the highest address down pack as one group (`Slp::store_seeds` takes a group's
// stores in any order), and lanes that are a vector's in reverse order take that vector with its lanes
// moved (`PK_PERM`, a `swizzle` the backends do in registers): one vector store of a sum of a reversed
// vector load and a vector load.
@test
fn stores_in_any_order_and_reversed_lanes_pack() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr, ptr) -> void
  ref p0 16 noalias
  ref p1 16 readonly
  ref p2 16 readonly
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.i32 v1 align 2
  v4 = load.i32 v2+12 align 2
  v5 = add.i32 v3, v4
  store v5, v0+12 align 2
  v6 = load.i32 v1+4 align 2
  v7 = load.i32 v2+8 align 2
  v8 = add.i32 v6, v7
  store v8, v0+8 align 2
  v9 = load.i32 v1+8 align 2
  v10 = load.i32 v2+4 align 2
  v11 = add.i32 v9, v10
  store v11, v0+4 align 2
  v12 = load.i32 v1+12 align 2
  v13 = load.i32 v2 align 2
  v14 = add.i32 v12, v13
  store v14, v0 align 2
  ret
fn @top
  sig (i32) -> i32
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i32 1
  v5 = iconst.i32 10
  v6 = iconst.i32 0
  v7 = iconst.i32 20
  v8 = iconst.i32 30
  v9 = add.i32 v0, v4
  v10 = add.i32 v9, v4
  v11 = add.i32 v10, v4
  store v0, v2 align 2
  store v9, v2+4 align 2
  store v10, v2+8 align 2
  store v11, v2+12 align 2
  store v6, v3 align 2
  store v5, v3+4 align 2
  store v7, v3+8 align 2
  store v8, v3+12 align 2
  call @f(v1, v2, v3) : (ptr, ptr, ptr) -> void
  v12 = load.i32 v1+4 align 2
  v13 = load.i32 v1+12 align 2
  v14 = load.i32 v1 align 2
  v15 = mul.i32 v14, v5
  v16 = add.i32 v12, v13
  v17 = add.i32 v16, v15
  ret v17
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.v4i32") == 1 && count_of(&t, "swizzle") == 1 && count_of(&t, "store ") == 1, t.as_str());
    // o = [x + 3, x + 12, x + 21, x + 30]: (x + 12) + (x + 30) + 10 * (x + 3).
    let x: []u64 = [5];
    same_result(&b, &a, "top", x, 132);
}

// A load of a stored lane's bytes between a group's stores reads that lane's new value and the next
// lane's old one: the stores do not move past it to the group's last (`Slp::group_last`), and stay
// scalar.
@test
fn a_load_between_a_groups_stores_keeps_them_in_place() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @g fn global noinline
sym @top fn global
fn @g
  sig (ptr, ptr) -> i64
  ref p0 16 noalias
  ref p1 16 readonly
b0(v0: ptr, v1: ptr):
  v2 = iconst.i32 1
  v3 = iconst.i32 2
  v4 = iconst.i32 3
  v5 = iconst.i32 4
  v6 = load.i32 v1+12 align 2
  v7 = add.i32 v6, v5
  store v7, v0+12 align 2
  v8 = load.i32 v1 align 2
  v9 = add.i32 v8, v2
  store v9, v0 align 2
  v10 = load.i64 v0 align 2
  v11 = load.i32 v1+8 align 2
  v12 = add.i32 v11, v4
  store v12, v0+8 align 2
  v13 = load.i32 v1+4 align 2
  v14 = add.i32 v13, v3
  store v14, v0+4 align 2
  ret v10
fn @top
  sig (i32) -> i64
  slot s0 size 16 align 4
  slot s1 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i32 0
  store v3, v1 align 2
  store v3, v1+4 align 2
  store v0, v2 align 2
  store v0, v2+4 align 2
  store v0, v2+8 align 2
  store v0, v2+12 align 2
  v4 = call.i64 @g(v1, v2) : (ptr, ptr) -> i64
  ret v4
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "g");
    assert(count_of(&t, "store ") == 4 && !t.contains("v4i32"), t.as_str());
    // The load reads lane 0 as x + 1 and lane 1 as 0.
    let x: []u64 = [6];
    same_result(&b, &a, "top", x, 7);
}

// A sum of terms past a multiple of the lanes packs the multiple: six loads, a vector of four reduced, the
// two others added to it (`Slp::red_seeds`, `rrest`); the same sum.
@test
fn a_sum_past_a_multiple_of_the_lanes_packs_the_multiple() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr) -> i32
  ref p0 24 readonly
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = load.i32 v0+4 align 2
  v3 = load.i32 v0+8 align 2
  v4 = load.i32 v0+12 align 2
  v5 = load.i32 v0+16 align 2
  v6 = load.i32 v0+20 align 2
  v7 = add.i32 v1, v2
  v8 = add.i32 v7, v3
  v9 = add.i32 v8, v4
  v10 = add.i32 v9, v5
  v11 = add.i32 v10, v6
  ret v11
fn @top
  sig (i32) -> i32
  slot s0 size 24 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = iconst.i32 10
  v3 = iconst.i32 200
  store v0, v1 align 2
  store v2, v1+4 align 2
  store v3, v1+8 align 2
  store v0, v1+12 align 2
  store v2, v1+16 align 2
  store v3, v1+20 align 2
  v4 = call.i32 @f(v1) : (ptr) -> i32
  ret v4
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(
        count_of(&t, "load.v4i32") == 1 && count_of(&t, "reduce_add") == 1 && count_of(&t, "= add.i32") == 2,
        t.as_str(),
    );
    // x = 3: 2 * (3 + 10 + 200).
    let x: []u64 = [3];
    same_result(&b, &a, "top", x, 426);
}

// Lanes another pack holds rotated, or its low half's lanes twice each, are that pack's vector moved in
// registers (`perm_lane`): a `shuffle` of the vector with itself from lane 1 (arm64 EXT, x86-64 PALIGNR:
// `lv::lane_slide`), an interleave of the vector with itself.
@test
fn rotated_and_doubled_lanes_move_in_registers() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr, ptr, ptr) -> void
  ref p0 16 noalias
  ref p1 16 noalias
  ref p2 16 readonly
  ref p3 16 readonly
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.i32 v2 align 2
  v5 = load.i32 v2+4 align 2
  v6 = load.i32 v2+8 align 2
  v7 = load.i32 v2+12 align 2
  v8 = load.i32 v3 align 2
  v9 = load.i32 v3+4 align 2
  v10 = load.i32 v3+8 align 2
  v11 = load.i32 v3+12 align 2
  v12 = add.i32 v4, v8
  v13 = add.i32 v5, v9
  v14 = add.i32 v6, v10
  v15 = add.i32 v7, v11
  store v12, v1 align 2
  store v13, v1+4 align 2
  store v14, v1+8 align 2
  store v15, v1+12 align 2
  v16 = xor.i32 v5, v12
  v17 = xor.i32 v6, v12
  v18 = xor.i32 v7, v13
  v19 = xor.i32 v4, v13
  store v16, v0 align 2
  store v17, v0+4 align 2
  store v18, v0+8 align 2
  store v19, v0+12 align 2
  ret
fn @top
  sig (i32) -> i32
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
  slot s3 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = slotaddr s3
  v5 = iconst.i32 1
  v6 = iconst.i32 6
  v7 = iconst.i32 40
  store v0, v3 align 2
  store v5, v3+4 align 2
  store v6, v3+8 align 2
  store v7, v3+12 align 2
  store v7, v4 align 2
  store v6, v4+4 align 2
  store v5, v4+8 align 2
  store v0, v4+12 align 2
  call @f(v1, v2, v3, v4) : (ptr, ptr, ptr, ptr) -> void
  v8 = load.i32 v1 align 2
  v9 = load.i32 v1+4 align 2
  v10 = load.i32 v1+8 align 2
  v11 = load.i32 v1+12 align 2
  v12 = add.i32 v8, v9
  v13 = add.i32 v12, v10
  v14 = add.i32 v13, v11
  ret v14
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(
        count_of(&t, "shuffle.v4i32") == 1 && count_of(&t, "vziplo") == 1 && count_of(&t, "xor.v4i32") == 1 && count_of(
            &t,
            "xor.i32",
        ) == 0,
        t.as_str(),
    );
    // x = 2: t = [42, 7, 7, 42]; o = [1 ^ 42, 6 ^ 42, 40 ^ 7, 2 ^ 7] = [43, 44, 47, 5].
    let x: []u64 = [2];
    same_result(&b, &a, "top", x, 139);
}

// Four values stored and summed with weights: the sum's packs hold them, and the store group, which the
// sum's reads alone kept scalar before it, then stores their vector (`Slp::plan` tries the stores again
// after the sums): one vector `xor`, one vector store, no scalar `xor`.
@test
fn values_a_sum_packs_are_stored_from_its_vector() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr, ptr) -> i32
  ref p0 16 noalias
  ref p1 16 readonly
  ref p2 16 readonly
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = iconst.i32 3
  v4 = iconst.i32 5
  v5 = iconst.i32 7
  v6 = iconst.i32 11
  v7 = load.i32 v1 align 2
  v8 = load.i32 v2 align 2
  v9 = xor.i32 v7, v8
  v10 = load.i32 v1+4 align 2
  v11 = load.i32 v2+4 align 2
  v12 = xor.i32 v10, v11
  v13 = load.i32 v1+8 align 2
  v14 = load.i32 v2+8 align 2
  v15 = xor.i32 v13, v14
  v16 = load.i32 v1+12 align 2
  v17 = load.i32 v2+12 align 2
  v18 = xor.i32 v16, v17
  store v9, v0 align 2
  store v12, v0+4 align 2
  store v15, v0+8 align 2
  store v18, v0+12 align 2
  v19 = mul.i32 v9, v3
  v20 = mul.i32 v12, v4
  v21 = add.i32 v19, v20
  v22 = mul.i32 v15, v5
  v23 = add.i32 v21, v22
  v24 = mul.i32 v18, v6
  v25 = add.i32 v23, v24
  ret v25
fn @top
  sig (i32) -> i32
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = iconst.i32 1
  v5 = iconst.i32 6
  store v0, v2 align 2
  store v4, v2+4 align 2
  store v0, v2+8 align 2
  store v4, v2+12 align 2
  store v5, v3 align 2
  store v5, v3+4 align 2
  store v4, v3+8 align 2
  store v0, v3+12 align 2
  v6 = call.i32 @f(v1, v2, v3) : (ptr, ptr, ptr) -> i32
  v7 = load.i32 v1+12 align 2
  v8 = add.i32 v6, v7
  ret v8
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "xor.v4i32") == 1 && count_of(&t, "xor.i32") == 0 && count_of(&t, "store ") == 1, t.as_str());
    // x = 2: lanes [4, 7, 3, 3]; 12 + 35 + 21 + 33 = 101, then lane 3.
    let x: []u64 = [2];
    same_result(&b, &a, "top", x, 104);
}

// Each seed's packs count by themselves (`Slp::pays`): four stores of products of parameters gather all
// their lanes, which costs more than they save, and stay scalar; the four stores of sums of loads beside
// them still pack. A lane another instruction reads too keeps its scalar and saves nothing.
@test
fn a_seed_that_gathers_does_not_keep_another_from_packing() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32) -> i32
  ref p0 32 noalias
  ref p1 32 readonly
b0(v0: ptr, v1: ptr, v2: i32, v3: i32, v4: i32, v5: i32, v6: i32, v7: i32, v8: i32, v9: i32):
  v10 = load.i32 v1 align 2
  v11 = load.i32 v1+4 align 2
  v12 = load.i32 v1+8 align 2
  v13 = load.i32 v1+12 align 2
  v14 = load.i32 v1+16 align 2
  v15 = load.i32 v1+20 align 2
  v16 = load.i32 v1+24 align 2
  v17 = load.i32 v1+28 align 2
  v18 = add.i32 v10, v14
  v19 = add.i32 v11, v15
  v20 = add.i32 v12, v16
  v21 = add.i32 v13, v17
  store v18, v0 align 2
  store v19, v0+4 align 2
  store v20, v0+8 align 2
  store v21, v0+12 align 2
  v22 = mul.i32 v2, v6
  v23 = mul.i32 v3, v7
  v24 = mul.i32 v4, v8
  v25 = mul.i32 v5, v9
  store v22, v0+16 align 2
  store v23, v0+20 align 2
  store v24, v0+24 align 2
  store v25, v0+28 align 2
  ret v22
fn @top
  sig (i32) -> i32
  slot s0 size 32 align 4
  slot s1 size 32 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i32 2
  store v0, v2 align 2
  store v0, v2+4 align 2
  store v0, v2+8 align 2
  store v0, v2+12 align 2
  store v3, v2+16 align 2
  store v3, v2+20 align 2
  store v3, v2+24 align 2
  store v3, v2+28 align 2
  v4 = call.i32 @f(v1, v2, v0, v0, v0, v0, v3, v3, v3, v3) : (ptr, ptr, i32, i32, i32, i32, i32, i32, i32, i32) -> i32
  v5 = load.i32 v1+4 align 2
  v6 = load.i32 v1+28 align 2
  v7 = add.i32 v5, v6
  v8 = add.i32 v7, v4
  ret v8
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.v4i32") == 1 && count_of(&t, "mul.i32") == 4 && count_of(&t, "store ") == 5, t.as_str());
    let x: []u64 = [10];
    same_result(&b, &a, "top", x, 52);
}

// A loop's carried values whose start values are loads from consecutive addresses stay one vector across
// the back edge; the stores after the loop become one.
@test
fn a_loops_carried_values_pack_into_a_vector() {
    let (b, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global noinline
sym @top fn global
fn @f
  sig (ptr, ptr, i32) -> void
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = load.i32 v0 align 2
  v4 = load.i32 v0+4 align 2
  v5 = load.i32 v0+8 align 2
  v6 = load.i32 v0+12 align 2
  v7 = load.i32 v1 align 2
  v8 = load.i32 v1+4 align 2
  v9 = load.i32 v1+8 align 2
  v10 = load.i32 v1+12 align 2
  v11 = iconst.i32 0
  v12 = iconst.i32 1
  jmp b1(v3, v4, v5, v6, v11)
b1(v13: i32, v14: i32, v15: i32, v16: i32, v17: i32):
  v18 = add.i32 v13, v7
  v19 = add.i32 v14, v8
  v20 = add.i32 v15, v9
  v21 = add.i32 v16, v10
  v22 = add.i32 v17, v12
  v23 = icmp.slt v22, v2
  br v23, b1(v18, v19, v20, v21, v22), b2
b2:
  store v18, v0 align 2
  store v19, v0+4 align 2
  store v20, v0+8 align 2
  store v21, v0+12 align 2
  ret
fn @top
  sig (i32) -> i32
  slot s0 size 16 align 4
  slot s1 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i32 3
  store v0, v1+4 align 2
  store v0, v2+4 align 2
  call @f(v1, v2, v3) : (ptr, ptr, i32) -> void
  v4 = load.i32 v1+4 align 2
  ret v4
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(count_of(&t, "add.v4i32") == 1 && count_of(&t, ": v4i32") == 1 && count_of(&t, "store ") == 1, t.as_str());
    let x: []u64 = [10];
    same_result(&b, &a, "top", x, 40);
}

// Two sums of unrelated values stored side by side stay scalar: gathering their operands costs more than
// the one addition and store the vectors save.
@test
fn a_pack_that_gathers_its_operands_stays_scalar() {
    let (_, a) = optimized_with(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, i64, i64, i64, i64) -> void
b0(v0: ptr, v1: i64, v2: i64, v3: i64, v4: i64):
  v5 = add.i64 v1, v2
  v6 = add.i64 v3, v4
  store v5, v0 align 3
  store v6, v0+8 align 3
  ret
)",
        0,
        false,
        4,
    );
    let t = text_of(&a, "f");
    assert(!t.contains("v2i64") && count_of(&t, "store ") == 2, t.as_str());
}

// Cheap arithmetic can run on both sides of a select. Division, square root and long multiply chains
// stay conditional, both at returns and at a join.
@test
fn costly_float_arms_keep_their_branch() {
    let arms: []str = [
        "  v3 = fadd.f64 v1, v2\n",
        "  v3 = fdiv.f64 v1, v2\n",
        "  v3 = fsqrt.f64 v1\n",
        "  v3 = fmul.f64 v1, v2\n  v4 = fmul.f64 v3, v2\n  v5 = fmul.f64 v4, v2\n",
    ];
    for join in 0..2 {
        for i in 0..arms.len() {
            let mut src = String::from_str(
                "lir ptr 8\nsym @f fn global\nfn @f\n  sig (i8, f64, f64) -> f64\nb0(v0: i8, v1: f64, v2: f64):\n  br v0, b1, b2\nb1:\n",
            );
            src.push_str(arms[i]);
            let result = if i == 3 {
                5
            } else {
                3
            };
            if join == 0 {
                src.format_into("  ret v{}\nb2:\n  ret v2\n", result);
            } else {
                src.format_into(
                    "  jmp b3(v{})\nb2:\n  jmp b3(v2)\nb3(v{}: f64):\n  ret v{}\n",
                    result,
                    result + 1,
                    result + 1,
                );
            }
            let (_, after) = optimized(&src);
            let text = text_of(&after, "f");
            assert_eq(text.contains("br "), i != 0);
            assert_eq(text.contains("select.f64"), i == 0);
        }
    }
}

// Inserts of one scalar into every lane of a vector, in any order, are its splat; inserts that leave a lane
// of the vector inserted into are not.
@test
fn inserts_of_one_scalar_into_every_lane_are_a_splat() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @every fn global
sym @three fn global
fn @every
  sig (i32) -> i32
b0(v0: i32):
  v1 = wconst.v4i32 0x700000007, 0x700000007
  v2 = vinsert.2.v4i32 v1, v0
  v3 = vinsert.0.v4i32 v2, v0
  v4 = vinsert.3.v4i32 v3, v0
  v5 = vinsert.1.v4i32 v4, v0
  v6 = vop.reduce_add.i32 (v5)
  ret v6
fn @three
  sig (i32) -> i32
b0(v0: i32):
  v1 = wconst.v4i32 0x700000007, 0x700000007
  v2 = vinsert.0.v4i32 v1, v0
  v3 = vinsert.1.v4i32 v2, v0
  v4 = vinsert.2.v4i32 v3, v0
  v5 = vop.reduce_add.i32 (v4)
  ret v5
)",
    );
    let e = text_of(&a, "every");
    assert(e.contains("splat.v4i32 v0") && !e.contains("vinsert"), e.as_str());
    let t = text_of(&a, "three");
    assert(!t.contains("splat"), t.as_str());
    let x: [u64; 1] = [5];
    same_result(&b, &a, "every", x[0..1], 20);
    same_result(&b, &a, "three", x[0..1], 22);
}

// A vector of 8-byte lanes over a slot read and written as 4-byte words (x86-64's `__m128i` over a `[u32;
// 4]`) becomes a vector of 4-byte lanes: the slot promotes, its words read as lanes and written as inserts.
@test
fn a_vector_slot_of_narrower_words_promotes() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @words fn global
fn @words
  sig (i64, i32) -> i32
  slot s0 size 16 align 3
b0(v0: i64, v1: i32):
  v2 = slotaddr s0
  v3 = splat.v2i64 v0
  v4 = iconst.i64 8070450533590106112
  v5 = vinsert.1.v2i64 v3, v4
  store v5, v2 align 3
  store v1, v2+4 align 2
  v6 = load.v2i64 v2 align 3
  v7 = add.v2i64 v6, v5
  store v7, v2 align 3
  v8 = load.i32 v2 align 2
  v9 = load.i32 v2+4 align 2
  v10 = load.i32 v2+12 align 2
  v11 = add.i32 v8, v9
  v12 = xor.i32 v11, v10
  ret v12
)",
    );
    let c = text_of(&a, "words");
    assert(!c.contains("slot"), c.as_str());
    let args: [u64; 2] = [0x0000000380000001, 9];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("words"), args[0..2]);
    same_result(&b, &a, "words", args[0..2], r.value);
}

// The parts of a wider vector a slot holds (`lir::wide`'s parts of a whole vector) stay loads of the slot:
// no lane by lane build of each part.
@test
fn a_part_of_a_wider_vector_field_stays_a_load() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @parts fn global
fn @parts
  sig (i32, i32) -> i32
  slot s0 size 32 align 4
b0(v0: i32, v1: i32):
  v2 = slotaddr s0
  v3 = splat.v8i32 v0
  v4 = vinsert.6.v8i32 v3, v1
  store v4, v2 align 4
  v5 = load.v4i32 v2 align 4
  v6 = load.v4i32 v2+16 align 4
  v7 = add.v4i32 v5, v6
  v8 = vextract.2.i32 v7
  ret v8
)",
    );
    let c = text_of(&a, "parts");
    assert(!c.contains("vinsert.0.v4i32"), c.as_str());
    let args: [u64; 2] = [7, 9];
    let mut e = leval::Eval::new(&b);
    let r = e.run(b.find_symbol("parts"), args[0..2]);
    assert(r.value == 16, "parts: lane 2 of the sum is 7 + 9");
    same_result(&b, &a, "parts", args[0..2], r.value);
}

// Inserts of every lane of one vector (a sum: lanes of a load read as loads), each into its own lane, are
// that vector, also through the secret marks the constant-time check reads (the vector takes one mark);
// inserts that move a lane are not.
@test
fn inserts_of_a_vectors_own_lanes_are_the_vector() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @plain fn global
sym @marked fn global
sym @moved fn global
fn @plain
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = add.v4i32 v1, v1
  v3 = vextract.0.i32 v2
  v4 = vextract.1.i32 v2
  v5 = vextract.2.i32 v2
  v6 = vextract.3.i32 v2
  v7 = wconst.v4i32 0x0, 0x0
  v8 = vinsert.0.v4i32 v7, v3
  v9 = vinsert.1.v4i32 v8, v4
  v10 = vinsert.2.v4i32 v9, v5
  v11 = vinsert.3.v4i32 v10, v6
  v12 = vop.reduce_add.i32 (v11)
  ret v12
fn @marked
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = add.v4i32 v1, v1
  v3 = vextract.0.i32 v2
  v4 = vextract.1.i32 v2
  v5 = vextract.2.i32 v2
  v6 = vextract.3.i32 v2
  v7 = secret.i32 v3
  v8 = secret.i32 v4
  v9 = secret.i32 v5
  v10 = secret.i32 v6
  v11 = wconst.v4i32 0x0, 0x0
  v12 = vinsert.0.v4i32 v11, v7
  v13 = vinsert.1.v4i32 v12, v8
  v14 = vinsert.2.v4i32 v13, v9
  v15 = vinsert.3.v4i32 v14, v10
  v16 = vop.reduce_add.i32 (v15)
  ret v16
fn @moved
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v4i32 v0 align 2
  v2 = add.v4i32 v1, v1
  v3 = vextract.0.i32 v2
  v4 = vextract.1.i32 v2
  v5 = vextract.2.i32 v2
  v6 = vextract.3.i32 v2
  v7 = wconst.v4i32 0x0, 0x0
  v8 = vinsert.0.v4i32 v7, v4
  v9 = vinsert.1.v4i32 v8, v3
  v10 = vinsert.2.v4i32 v9, v5
  v11 = vinsert.3.v4i32 v10, v6
  v12 = vop.reduce_add.i32 (v11)
  ret v12
)",
    );
    let p = text_of(&a, "plain");
    assert(!p.contains("vinsert") && !p.contains("vextract"), p.as_str());
    let m = text_of(&a, "marked");
    assert(!m.contains("vinsert") && m.contains("secret.v4i32"), m.as_str());
    let v = text_of(&a, "moved");
    assert(v.contains("vinsert"), v.as_str());
    let _ = b;
}

// A sum of four adjacent loads packs into a vector and its lane sum (`reduce_add`) where a halving step of
// the lane sum costs nothing past the addition it replaces (`Package.vec_reduce` 0), not where it costs 4
// (wasm32's shuffle through a local). The result stays.
@test
fn lane_sums_pack_where_they_are_cheap() {
    let text = M"(lir ptr 8
sym @sum4 fn global noinline
sym @drive fn global
sym @arr data global
fn @sum4
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  v2 = load.i32 v0+4 align 2
  v3 = load.i32 v0+8 align 2
  v4 = load.i32 v0+12 align 2
  v5 = add.i32 v1, v2
  v6 = add.i32 v5, v3
  v7 = add.i32 v6, v4
  ret v7
fn @drive
  sig () -> i32
b0:
  v0 = symaddr @arr
  v1 = call.i32 @sum4(v0) : (ptr) -> i32
  ret v1
data @arr size 16 align 2 bytes 07000000fdffffffa0860100ffffff7f
)";
    let mut err = String::new();
    let b = lparse::parse(text, &mut err).unwrap();
    let none = Vector::<bool>::new();
    let steps: [u8; 2] = [0, 4];
    for k in 0..2usize {
        let mut a = lparse::parse(text, &mut err).unwrap();
        a.vec_reduce = steps[k];
        lrun::optimize(
            &mut a,
            &none,
            lopt::Config {
                inline: il::SPEED,
                loops: lu::Budgets {
                    peel: 0,
                    partial: 0,
                    version: 0,
                    version_checks: u32::MAX,
                    unswitch: 0,
                    rotate: 0,
                    vector: 4,
                    interleave: 4,
                    fin: 0,
                },
            },
        );
        let t = text_of(&a, "sum4");
        assert(t.contains("reduce_add") == (k == 0), t.as_str());
        let none_args: []u64 = [];
        same_result(&b, &a, "drive", none_args, 2147583651);
    }
}

// The element-wise sum of two aggregates of four `f32`s into a third: where the calling convention passes
// such an aggregate one element per register (`Package.hfa_regs`, AAPCS64), its loads and the result's
// stores stay scalars, which the native backend takes from and returns in those registers; elsewhere they
// pack into vectors (`lir::slp`).
@test
fn float_aggregates_in_registers_do_not_pack() {
    let text = M"(lir ptr 8
sym @add4 fn global noinline
sym @drive fn global
fn @add4
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (l0, l0) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.f32 v0 align 2
  v4 = load.f32 v0+4 align 2
  v5 = load.f32 v0+8 align 2
  v6 = load.f32 v0+12 align 2
  v7 = load.f32 v1 align 2
  v8 = load.f32 v1+4 align 2
  v9 = load.f32 v1+8 align 2
  v10 = load.f32 v1+12 align 2
  v11 = fadd.f32 v3, v7
  v12 = fadd.f32 v4, v8
  v13 = fadd.f32 v5, v9
  v14 = fadd.f32 v6, v10
  store v11, v2 align 2
  store v12, v2+4 align 2
  store v13, v2+8 align 2
  store v14, v2+12 align 2
  ret
fn @drive
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (i32) -> i32
  slot s0 size 16 align 2
  slot s1 size 16 align 2
  slot s2 size 16 align 2
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = sitofp.f32 v0
  v5 = fconst.f32 0x3fc00000
  store v4, v1 align 2
  store v5, v1+4 align 2
  store v4, v1+8 align 2
  store v5, v1+12 align 2
  store v5, v2 align 2
  store v5, v2+4 align 2
  store v4, v2+8 align 2
  store v4, v2+12 align 2
  call @add4(v1, v2, v3) : (l0, l0) -> l0
  v6 = load.f32 v3+8 align 2
  v7 = fptosi.i32 v6
  ret v7
)";
    let mut err = String::new();
    let b = lparse::parse(text, &mut err).unwrap();
    let none = Vector::<bool>::new();
    let packs: []bool = [false, true];
    for k in 0..2usize {
        let mut a = lparse::parse(text, &mut err).unwrap();
        a.hfa_regs = packs[k];
        lrun::optimize(
            &mut a,
            &none,
            lopt::Config {
                inline: il::SPEED,
                loops: lu::Budgets {
                    peel: 0,
                    partial: 0,
                    version: 0,
                    version_checks: u32::MAX,
                    unswitch: 0,
                    rotate: 0,
                    vector: 4,
                    interleave: 4,
                    fin: 0,
                },
            },
        );
        let t = text_of(&a, "add4");
        assert(t.contains("v4f32") != packs[k], t.as_str());
        let x: []u64 = [7];
        same_result(&b, &a, "drive", x, 14);
    }
}

// Stores of a value and of that value plus 1 to 7 at consecutive places pack as vector sums of the value
// in every lane and the constants (the value's lane adds 0), on a target of 16-byte vectors; on a target
// that pairs scalar stores (`Package.apairs`) the scalar stores stay, which take as few instructions.
@test
fn a_value_and_its_neighbours_pack_with_an_identity_lane() {
    let text = M"(lir ptr 8
sym @mk fn global
fn @mk
  sig (i64, ptr) -> void
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  v5 = iconst.i64 4
  v6 = iconst.i64 5
  v7 = iconst.i64 6
  v8 = iconst.i64 7
  v9 = add.i64 v0, v2
  v10 = add.i64 v0, v3
  v11 = add.i64 v0, v4
  v12 = add.i64 v0, v5
  v13 = add.i64 v0, v6
  v14 = add.i64 v0, v7
  v15 = add.i64 v0, v8
  store v0, v1 align 3
  store v9, v1+8 align 3
  store v10, v1+16 align 3
  store v11, v1+24 align 3
  store v12, v1+32 align 3
  store v13, v1+40 align 3
  store v14, v1+48 align 3
  store v15, v1+56 align 3
  ret
)";
    let (b, a) = optimized_target(text, 16, false);
    let m = text_of(&a, "mk");
    assert(count_of(&m, "add.v2i64") == 4 && count_of(&m, "store") == 4, m.as_str());
    let mut err = String::new();
    let mut p = lparse::parse(text, &mut err).unwrap();
    p.cpu.vector = 16;
    p.apairs = true;
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut p,
        &none,
        lopt::Config {
            inline: il::SPEED,
            loops: lu::Budgets {
                peel: 0,
                partial: 0,
                version: 0,
                version_checks: u32::MAX,
                unswitch: 0,
                rotate: 0,
                vector: 2,
                interleave: 2,
                fin: 0,
            },
        },
    );
    let q = text_of(&p, "mk");
    assert(!q.contains("v2i64"), q.as_str());
    let _ = b;
}

// SLP vectorizes adjacent `-fblock-counts` i64 counter increments (`TBAA_COUNT = 15`) into `v2i64`;
// the LIR verifier must accept `TBAA_COUNT` on integer vectors whose lane type is `i64`.
@test
fn verify_vectorized_tbaa_count_load_store() {
    let lir = M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr) -> void
b0(v0: ptr):
  v1 = wconst.v2i64 0x1, 0x1
  v2 = load.v2i64 v0 align 3 tbaa 15
  v3 = add.v2i64 v2, v1
  store v3, v0 align 3 tbaa 15
  ret
)";
    let mut err = String::new();
    let pk = lparse::parse(lir, &mut err).unwrap();
    verified(&pk);
}

@test
fn float_strict_ieee754_fcmp_sqrt_conv_and_fma_fold() {
    let (b, a) = optimized(
        M"(lir ptr 8
sym @fident fn global
sym @fcmp_fold fn global
sym @fconv fn global
fn @fident
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x0
  v2 = fadd.f64 v0, v1
  v3 = fneg.f64 v2
  v4 = fneg.f64 v3
  v5 = fsub.f64 v4, v1
  v6 = fconst.f64 0x3ff0000000000000
  v7 = fdiv.f64 v5, v6
  ret v7
fn @fcmp_fold
  sig (f64, f64) -> i8
b0(v0: f64, v1: f64):
  v2 = fconst.f64 0x7ff0000000000000
  v3 = fcmp.ogt v0, v2
  v4 = fcmp.olt v0, v0
  v5 = fneg.f64 v0
  v6 = fneg.f64 v1
  v7 = fcmp.olt v5, v6
  v8 = or.i8 v3, v4
  v9 = or.i8 v8, v7
  ret v9
fn @fconv
  sig () -> i32
b0:
  v0 = fconst.f64 0x4022000000000000
  v1 = fsqrt.f64 v0
  v2 = fptosi.i32 v1
  ret v2
)",
    );
    let ti = text_of(&a, "fident");
    assert(!ti.contains("fneg") && !ti.contains("fsub") && !ti.contains("fdiv"), ti.as_str());
    let tc = text_of(&a, "fcmp_fold");
    assert(!tc.contains("fneg") && tc.contains("fcmp.olt v1, v0"), tc.as_str());
    let tf = text_of(&a, "fconv");
    assert(!tf.contains("fsqrt") && !tf.contains("fptosi") && tf.contains("iconst.i32 3"), tf.as_str());
    let empty: [u64; 0] = [];
    same_result(&b, &a, "fconv", empty, 3);
    let xs: [u64; 2] = [0x4000000000000000, 0x3FF0000000000000];
    same_result(&b, &a, "fcmp_fold", xs, 1);
    let nans: [u64; 2] = [0x7FF8000000000000, 0x3FF0000000000000];
    same_result(&b, &a, "fcmp_fold", nans, 0);
}

@test
fn wide_vector_quarter_trunc_and_reduce_minmax() {
    let src = M"(lir ptr 8
sym @qtrunc fn global
sym @rmin fn global
fn @qtrunc
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v16i32 v0 align 4
  v3 = trunc.v16i8 v2
  store v3, v1 align 4
  ret
fn @rmin
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v8i32 v0 align 4
  v2 = vop.reduce_min.s.i32(v1)
  ret v2
)";
    let mut err = String::new();
    let q = lparse::parse(src, &mut err);
    assert(q.is_some(), err.as_str());
    let mut pk = q.unwrap();
    pk.cpu.vector = 16;
    let sealed = Vector::<bool>::new();
    lrun::optimize(
        &mut pk,
        &sealed,
        lopt::Config {
            inline: il::SPEED,
            loops: lu::Budgets {
                peel: 0,
                partial: 0,
                version: 0,
                version_checks: u32::MAX,
                unswitch: 0,
                rotate: 0,
                vector: 0,
                interleave: 0,
                fin: 0,
            },
            jobs: 1,
        },
    );
    let tq = text_of(&pk, "qtrunc");
    assert(!tq.contains("slot ") && tq.contains("vunzip"), tq.as_str());
    let tm = text_of(&pk, "rmin");
    assert(!tm.contains("slot ") && tm.contains("vop.min.s.v4i32"), tm.as_str());
}

// Gap 6: `O_VSEL` mask rules generalize `choose(m, 1, 0)` to two constants (`(-2, -1)`, `(2, 1)`,
// `(k, 0)`, `(-1, k)`) and `choose(m, x + k, x)`.
@test
fn vsel_mask_simplifications() {
    let lir = M"(lir ptr 8
sym @masks fn global
fn @masks
  sig (v4i32, v4i32, v4i32) -> v4i32
b0(v0: v4i32, v1: v4i32, v2: v4i32):
  v3 = vcmp.eq.v4i32 v0, v1
  v4 = iconst.i32 -2
  v5 = iconst.i32 -1
  v6 = iconst.i32 2
  v7 = iconst.i32 1
  v8 = iconst.i32 0
  v9 = iconst.i32 5
  v10 = splat.v4i32 v4
  v11 = splat.v4i32 v5
  v12 = splat.v4i32 v6
  v13 = splat.v4i32 v7
  v14 = splat.v4i32 v8
  v15 = splat.v4i32 v9
  v16 = vsel.v4i32 v3, v10, v11
  v17 = vsel.v4i32 v3, v12, v13
  v18 = vsel.v4i32 v3, v15, v14
  v19 = vsel.v4i32 v3, v11, v15
  v20 = add.v4i32 v2, v13
  v21 = vsel.v4i32 v3, v20, v2
  v22 = add.v4i32 v2, v15
  v23 = vsel.v4i32 v3, v22, v2
  v24 = add.v4i32 v16, v17
  v25 = add.v4i32 v24, v18
  v26 = add.v4i32 v25, v19
  v27 = add.v4i32 v26, v21
  v28 = add.v4i32 v27, v23
  ret v28
)";
    let after = optimized_only(lir);
    verified(&after);
    let tf = text_of(&after, "masks");
    assert(!tf.contains("vsel."), tf.as_str());
}

// Vector min/max identity folds (`vmin.u(x, UMAX)`, `vmax.u(x, 0)`, `vmin.s(x, SMAX)`, `vmax.s(x, SMIN)`),
// `saturating_add(x, 0) -> x`, and DCE of unused `saturating_add`.
@test
fn gap10_vector_min_max_identity_and_dead_sat_add() {
    let lir = M"(lir ptr 8
sym @vec_id fn global
fn @vec_id
  sig (i32) -> i32
b0(v0: i32):
  v1 = splat.v4i32 v0
  v2 = wconst.v4i32 0xffffffffffffffff, 0xffffffffffffffff
  v3 = wconst.v4i32 0x0000000000000000, 0x0000000000000000
  v4 = wconst.v4i32 0x7fffffff7fffffff, 0x7fffffff7fffffff
  v5 = wconst.v4i32 0x8000000080000000, 0x8000000080000000
  v6 = vop.min.v4i32 (v1, v2)
  v7 = vop.max.v4i32 (v6, v3)
  v8 = vop.min.s.v4i32 (v7, v4)
  v9 = vop.max.s.v4i32 (v8, v5)
  v10 = vop.saturating_add.v4i32 (v9, v3)
  v11 = vop.saturating_add.v4i32 (v9, v2)
  v12 = vextract.0.i32 v10
  ret v12
)";
    let (before, after) = optimized(lir);
    verified(&after);
    let tf = text_of(&after, "vec_id");
    assert(count_of(&tf, "vop.min") == 0, tf.as_str());
    assert(count_of(&tf, "vop.max") == 0, tf.as_str());
    assert(count_of(&tf, "saturating_add") == 0, tf.as_str());
    for x in [0u64, 1, 42, 0x7fffffff, 0x80000000, 0xffffffff] {
        let a: []u64 = [x];
        same_result(&before, &after, "vec_id", a, x);
    }
}

// Vector `exact_reciprocal`, vector `fast_math` (identities, reciprocal division, reassociation, vector
// `SIMD_FMA` contraction), and general non-constant `O_FSUB` FMA contraction (`a*b - c`, `c - a*b`,
// existing `fneg` unwrapping, and multi-use `fmul` preservation).
@test
fn fast_math_and_exact_reciprocal_handle_vectors_and_general_fsub_fma() {
    let src = M"(lir ptr 8
sym @v_exact_div fn global
sym @v_fmath fn global
sym @fsub_scalar fn global
sym @fsub_multi fn global
sym @fsub_vec fn global
sym @drive fn global
fn @v_exact_div
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = load.v4f32 v0 align 2
  v3 = fconst.f32 0x40000000
  v4 = splat.v4f32 v3
  v5 = fdiv.v4f32 v2, v4
  store v5, v1 align 2
  ret
fn @v_fmath
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v4f32 v0 align 2
  v5 = load.v4f32 v1 align 2
  v6 = load.v4f32 v2 align 2
  v7 = fconst.f32 0x00000000
  v8 = splat.v4f32 v7
  v9 = fconst.f32 0x3f800000
  v10 = splat.v4f32 v9
  v11 = fconst.f32 0x40400000
  v12 = splat.v4f32 v11
  v13 = fadd.v4f32 v4, v8
  v14 = fmul.v4f32 v13, v10
  v15 = fdiv.v4f32 v14, v12
  v16 = fmul.v4f32 v15, v5
  v17 = fadd.v4f32 v16, v6
  store v17, v3 align 2
  ret
fn @fsub_scalar
  sig (f64, f64, f64) -> f64
b0(v0: f64, v1: f64, v2: f64):
  v3 = fmul.f64 v0, v1
  v4 = fsub.f64 v3, v2
  v5 = fmul.f64 v4, v1
  v6 = fsub.f64 v0, v5
  v7 = fneg.f64 v2
  v8 = fmul.f64 v6, v0
  v9 = fsub.f64 v8, v7
  ret v9
fn @fsub_multi
  sig (f64, f64, f64) -> f64
b0(v0: f64, v1: f64, v2: f64):
  v3 = fmul.f64 v0, v1
  v4 = fsub.f64 v3, v2
  v5 = fadd.f64 v4, v3
  ret v5
fn @fsub_vec
  sig (ptr, ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr):
  v4 = load.v4f32 v0 align 2
  v5 = load.v4f32 v1 align 2
  v6 = load.v4f32 v2 align 2
  v7 = fmul.v4f32 v4, v5
  v8 = fsub.v4f32 v7, v6
  v9 = fmul.v4f32 v8, v5
  v10 = fsub.v4f32 v4, v9
  store v10, v3 align 2
  ret
fn @drive
  sig (f64, f64, f64) -> i64
  slot s0 size 16 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
  slot s3 size 16 align 4
b0(v0: f64, v1: f64, v2: f64):
  v3 = slotaddr s0
  v4 = slotaddr s1
  v5 = slotaddr s2
  v6 = slotaddr s3
  v7 = fptrunc.f32 v0
  v8 = fptrunc.f32 v1
  v9 = fptrunc.f32 v2
  v10 = splat.v4f32 v7
  v11 = splat.v4f32 v8
  v12 = splat.v4f32 v9
  store v10, v3 align 2
  store v11, v4 align 2
  store v12, v5 align 2
  call @v_exact_div(v3, v6) : (ptr, ptr) -> void
  v13 = load.i32 v6 align 2
  call @fsub_vec(v3, v4, v5, v6) : (ptr, ptr, ptr, ptr) -> void
  v14 = load.i32 v6 align 2
  v15 = call.f64 @fsub_scalar(v0, v1, v2) : (f64, f64, f64) -> f64
  v16 = call.f64 @fsub_multi(v0, v1, v2) : (f64, f64, f64) -> f64
  v17 = fadd.f64 v15, v16
  v18 = bitcast.i64 v17
  v19 = zext.i64 v13
  v20 = zext.i64 v14
  v21 = xor.i64 v18, v19
  v22 = xor.i64 v21, v20
  ret v22
)";
    let (_, exact_a) = optimized_fm(src, 0, false);
    let te = text_of(&exact_a, "v_exact_div");
    assert(te.contains("fmul.v4f32") && !te.contains("fdiv.v4f32"), te.as_str());
    let all = FM_ASSOC | FM_RECIP | FM_FINITE | FM_NSZ | FM_CONTRACT;
    let (before, after) = optimized_fm(src, all, true);
    let tv = text_of(&after, "v_fmath");
    assert(tv.contains("vop.fma.v4f32") && !tv.contains("fdiv.v4f32") && !tv.contains("fadd.v4f32"), tv.as_str());
    let ts = text_of(&after, "fsub_scalar");
    assert(count_of(&ts, "fma.f64") == 3 && !ts.contains("fsub.f64") && count_of(&ts, "fneg.f64") == 2, ts.as_str());
    let tm = text_of(&after, "fsub_multi");
    assert(tm.contains("fmul.f64") && tm.contains("fsub.f64"), tm.as_str());
    let tfv = text_of(&after, "fsub_vec");
    assert(count_of(&tfv, "vop.fma.v4f32") == 2 && !tfv.contains("fsub.v4f32"), tfv.as_str());
    // Exact binary fractions: FMA and separate mul/sub produce bit-identical results.
    let args: [u64; 3] = [0x4004000000000000u64, 0x3ff8000000000000u64, 0x3fe0000000000000u64];
    let mut ev = leval::Eval::new(&before);
    let want = ev.run(before.find_symbol("drive"), args[0..3]).value;
    same_result(&before, &after, "drive", args[0..3], want);
}

// Under `Package.hfa_regs = true` (AAPCS64): (1) promoting a 4-`f32` HFA call result and return slot
// keeps four `f32` scalars instead of packing two `i64` words; (2) SLP seeds from the four scalar stores
// into the HFA return pointer (`froots`) for deep memory-loaded trees (`mat4 * vec4`), vectorizing the
// column arithmetic into `v4f32` while leaving the four scalar return stores intact for register return.
@test
fn hfa_f32_promote_and_slp_froots() {
    let src = M"(lir ptr 8
sym @mat4_vec4 fn global noinline
sym @wrap_hfa fn global noinline
sym @drive fn global
fn @mat4_vec4
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (ptr, ptr) -> l0
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.f32 v1 align 2
  v4 = load.f32 v1+4 align 2
  v5 = load.f32 v1+8 align 2
  v6 = load.f32 v1+12 align 2
  v7 = load.f32 v0 align 2
  v8 = load.f32 v0+4 align 2
  v9 = load.f32 v0+8 align 2
  v10 = load.f32 v0+12 align 2
  v11 = load.f32 v0+16 align 2
  v12 = load.f32 v0+20 align 2
  v13 = load.f32 v0+24 align 2
  v14 = load.f32 v0+28 align 2
  v15 = load.f32 v0+32 align 2
  v16 = load.f32 v0+36 align 2
  v17 = load.f32 v0+40 align 2
  v18 = load.f32 v0+44 align 2
  v19 = load.f32 v0+48 align 2
  v20 = load.f32 v0+52 align 2
  v21 = load.f32 v0+56 align 2
  v22 = load.f32 v0+60 align 2
  v23 = fmul.f32 v7, v3
  v24 = fmul.f32 v8, v3
  v25 = fmul.f32 v9, v3
  v26 = fmul.f32 v10, v3
  v27 = fmul.f32 v11, v4
  v28 = fmul.f32 v12, v4
  v29 = fmul.f32 v13, v4
  v30 = fmul.f32 v14, v4
  v31 = fadd.f32 v23, v27
  v32 = fadd.f32 v24, v28
  v33 = fadd.f32 v25, v29
  v34 = fadd.f32 v26, v30
  v35 = fmul.f32 v15, v5
  v36 = fmul.f32 v16, v5
  v37 = fmul.f32 v17, v5
  v38 = fmul.f32 v18, v5
  v39 = fadd.f32 v31, v35
  v40 = fadd.f32 v32, v36
  v41 = fadd.f32 v33, v37
  v42 = fadd.f32 v34, v38
  v43 = fmul.f32 v19, v6
  v44 = fmul.f32 v20, v6
  v45 = fmul.f32 v21, v6
  v46 = fmul.f32 v22, v6
  v47 = fadd.f32 v39, v43
  v48 = fadd.f32 v40, v44
  v49 = fadd.f32 v41, v45
  v50 = fadd.f32 v42, v46
  store v47, v2 align 2
  store v48, v2+4 align 2
  store v49, v2+8 align 2
  store v50, v2+12 align 2
  ret
fn @wrap_hfa
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (ptr, ptr) -> l0
  slot s0 size 16 align 2
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = slotaddr s0
  call @mat4_vec4(v0, v1, v3) : (ptr, ptr) -> l0
  v4 = load.f32 v3 align 2
  v5 = load.f32 v3+4 align 2
  v6 = load.f32 v3+8 align 2
  v7 = load.f32 v3+12 align 2
  v8 = fconst.f32 0x3f800000
  v9 = fadd.f32 v4, v8
  v10 = fadd.f32 v5, v8
  v11 = fadd.f32 v6, v8
  v12 = fadd.f32 v7, v8
  store v9, v2 align 2
  store v10, v2+4 align 2
  store v11, v2+8 align 2
  store v12, v2+12 align 2
  ret
fn @drive
  layout l0 size 16 align 2 [0 f32, 4 f32, 8 f32, 12 f32]
  sig (i32) -> i32
  slot s0 size 64 align 4
  slot s1 size 16 align 4
  slot s2 size 16 align 4
b0(v0: i32):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = slotaddr s2
  v4 = sitofp.f32 v0
  v5 = fconst.f32 0x3f800000
  v6 = fconst.f32 0x40000000
  v7 = fconst.f32 0x0
  store v5, v1 align 2
  store v7, v1+4 align 2
  store v7, v1+8 align 2
  store v7, v1+12 align 2
  store v7, v1+16 align 2
  store v6, v1+20 align 2
  store v7, v1+24 align 2
  store v7, v1+28 align 2
  store v7, v1+32 align 2
  store v7, v1+36 align 2
  store v5, v1+40 align 2
  store v7, v1+44 align 2
  store v7, v1+48 align 2
  store v7, v1+52 align 2
  store v7, v1+56 align 2
  store v6, v1+60 align 2
  store v4, v2 align 2
  store v5, v2+4 align 2
  store v6, v2+8 align 2
  store v4, v2+12 align 2
  call @wrap_hfa(v1, v2, v3) : (ptr, ptr) -> l0
  v8 = load.f32 v3 align 2
  v9 = load.f32 v3+4 align 2
  v10 = load.f32 v3+8 align 2
  v11 = load.f32 v3+12 align 2
  v12 = fadd.f32 v8, v9
  v13 = fadd.f32 v10, v11
  v14 = fadd.f32 v12, v13
  v15 = fptosi.i32 v14
  ret v15
)";
    let mut err = String::new();
    let before = lparse::parse(src, &mut err).unwrap();
    let mut after = lparse::parse(src, &mut err).unwrap();
    after.hfa_regs = true;
    let none = Vector::<bool>::new();
    lrun::optimize(
        &mut after,
        &none,
        lopt::Config {
            inline: il::SPEED,
            loops: lu::Budgets {
                peel: 0,
                partial: 0,
                version: 0,
                version_checks: u32::MAX,
                unswitch: 0,
                rotate: 0,
                vector: 4,
                interleave: 4,
                fin: 0,
            },
        },
    );
    verified(&after);
    let tm = text_of(&after, "mat4_vec4");
    assert(tm.contains("load.v4f32") && tm.contains("fmul.v4f32") && tm.contains("vextract.0.f32"), tm.as_str());
    let tw = text_of(&after, "wrap_hfa");
    assert(!tw.contains("load.i64") && !tw.contains("bitcast"), tw.as_str());
    let x: []u64 = [3];
    // m*v = [3, 2, 2, 6]; wrap_hfa adds 1 to each -> [4, 3, 3, 7] -> sum = 17.
    same_result(&before, &after, "drive", x, 17);
}

@test
fn simd_float_const_fold_and_quiet_extract() {
    // Float vector construction (`vinsert`), `splat` of `fconst`, float vector `fmul`/`fadd`/`fneg`/
    // `vcmp`/`vsel`, and ordered reduction with `-0.0` fold away completely at compile time; on
    // runtime vectors, `quiet()` looks through `vextract` so `-0.0 + extract(a * b, 0)` drops `-0.0`.
    let src = M"(lir ptr 8
sym @const_dot fn global
sym @rt_dot fn global
sym @drive fn global
fn @const_dot
  sig () -> i32
b0:
  v0 = wconst.v4f32 0x0, 0x0
  v1 = fconst.f32 0x3f800000
  v2 = fconst.f32 0x40000000
  v3 = fconst.f32 0x40400000
  v4 = fconst.f32 0x40800000
  v5 = vinsert.0.v4f32 v0, v1
  v6 = vinsert.1.v4f32 v5, v2
  v7 = vinsert.2.v4f32 v6, v3
  v8 = vinsert.3.v4f32 v7, v4
  v9 = fconst.f32 0x41200000
  v10 = splat.v4f32 v9
  v11 = fmul.v4f32 v8, v10
  v12 = vcmp.ogt.v4i32 v11, v8
  v13 = fneg.v4f32 v11
  v14 = vsel.v4f32 v12, v11, v13
  v15 = fconst.f32 0x80000000
  v16 = vextract.0.f32 v14
  v17 = fadd.f32 v15, v16
  v18 = vextract.1.f32 v14
  v19 = fadd.f32 v17, v18
  v20 = vextract.2.f32 v14
  v21 = fadd.f32 v19, v20
  v22 = vextract.3.f32 v14
  v23 = fadd.f32 v21, v22
  v24 = fptosi.i32 v23
  v25 = iconst.i32 100
  v26 = sub.i32 v24, v25
  ret v26
fn @rt_dot
  sig (v4f32, v4f32) -> f32
b0(v0: v4f32, v1: v4f32):
  v2 = fmul.v4f32 v0, v1
  v3 = fconst.f32 0x80000000
  v4 = vextract.0.f32 v2
  v5 = fadd.f32 v3, v4
  v6 = vextract.1.f32 v2
  v7 = fadd.f32 v5, v6
  ret v7
fn @drive
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i32 @const_dot() : () -> i32
  v2 = sext.i64 v1
  ret v2
)";
    let (before, after) = optimized(src);
    let tc = text_of(&after, "const_dot");
    assert(
        !tc.contains("vinsert") && !tc.contains("fmul") && !tc.contains("vsel") && !tc.contains("fptosi"),
        tc.as_str(),
    );
    let tr = text_of(&after, "rt_dot");
    assert(!tr.contains("0x80000000"), tr.as_str());
    let x: []u64 = [0];
    same_result(&before, &after, "drive", x, 0);
}
